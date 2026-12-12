module

public import Certificate.BicliqueExclusion
public import Certificate.CliqueAttachment
public import Certificate.ClosedReach
public import Certificate.ExchangeNeighborhood
public import Certificate.OddComponentSplit

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open SimpleGraph

variable {F : FiniteGraph} {k s : ℕ}

private theorem Minimal.color_edge_deletion (hm : Minimal k s F)
    {x y : F.Vertex} (hxy : F.graph.Adj x y) :
    let H : FiniteGraph := ⟨F.Vertex, F.vertices, F.graph.deleteEdges {s(x, y)}⟩
    H.Equitable k := by
  classical
  let H : FiniteGraph := ⟨F.Vertex, F.vertices, F.graph.deleteEdges {s(x, y)}⟩
  let : DecidableRel H.graph.Adj := fun _ _ => Classical.propDecidable _
  have hle : H.graph ≤ F.graph := deleteEdges_le _
  let f : H.graph.Copy F.graph := ⟨.ofLE hle, fun _ _ h => h⟩
  have hd : maximumDegree H.graph ≤ k := by
    unfold maximumDegree
    apply H.graph.maxDegree_le_of_forall_degree_le
    intro v
    apply (H.graph.degree_le_of_le hle).trans
    have he : neighbors F Finset.univ v = F.graph.neighborFinset v := by
      ext w
      simp [neighbors]
    have h := hm.admissible.degree_bound v
    rwa [he, F.graph.card_neighborFinset_eq_degree] at h
  have hk : 0 < k := by have := hm.palette_ge; omega
  obtain ⟨J, hJ, ⟨e⟩⟩ := FiniteGraph.admissible_of_exclusions (H := H) hk hd
    (fun ⟨g⟩ => hm.admissible.no_complete_copy ⟨f.comp g⟩)
    (fun ho ⟨g⟩ => hm.admissible.no_odd_complete_bipartite_copy ho ⟨f.comp g⟩)
  have ho : J.order = k * s := (Fintype.card_congr e.toEquiv.symm).trans hm.order_eq
  have he : J.edges = H.edges := by
    unfold FiniteGraph.edges
    exact e.symm.card_edgeFinset_eq
  have hlt : H.graph < F.graph := hle.lt_of_ne (fun h => by
    have : H.graph.Adj x y := h ▸ hxy
    exact (deleteEdges_adj.mp this).2 (Set.mem_singleton _))
  apply FiniteGraph.equitable_of_iso e
  by_contra hn
  apply hm.edges_min J.edges _ ⟨J, hJ, ho, rfl, hn⟩
  rw [he]
  unfold FiniteGraph.edges
  exact Finset.card_lt_card (edgeFinset_strict_mono hlt)

/-- Deleting an edge and leaving one endpoint uncolored gives an almost
equitable coloring of a minimum counterexample. -/
theorem Minimal.almost_exists (hm : Minimal k s F) : Nonempty (Almost F k s) := by
  classical
  have hE : ∃ x y : F.Vertex, F.graph.Adj x y := by
    by_contra! hn
    let e : F.Vertex ≃ Fin k × Fin s := Fintype.equivOfCardEq (by
      simpa [FiniteGraph.order] using hm.order_eq)
    let c := SimpleGraph.Coloring.mk (G := F.graph) (fun v => (e v).1)
      (fun ha => (hn _ _ ha).elim)
    have hcard (i : Fin k) : colorClassSize c i = s := by
      change Fintype.card (c.colorClass i) = s
      rw [← Fintype.card_fin s]
      apply Fintype.card_congr
      exact {
        toFun := fun v => (e v.val).2
        invFun := fun j => ⟨e.symm (i, j), by
          change (e (e.symm (i, j))).1 = i
          simp⟩
        left_inv := fun v => Subtype.ext (e.injective (by
          rw [Equiv.apply_symm_apply]
          exact Prod.ext v.property.symm rfl))
        right_inv := fun j => by simp }
    apply hm.bad
    exact ⟨c, fun i j => by rw [hcard i, hcard j]; omega⟩
  obtain ⟨x, y, hxy⟩ := hE
  obtain ⟨f, hf⟩ := hm.color_edge_deletion hxy
  have hfull (c : Fin k) : (fiber f c).card = s :=
    equal_classes_of_divisible f hf hm.order_eq c
  let g (v : F.Vertex) : Option (Fin k) := if v = x then none else some (f v)
  refine ⟨⟨g, x, f x, by intro v; by_cases h : v = x <;> simp [g,h], ?_, ?_⟩⟩
  · intro v w c ha hv hw
    have hvx : v ≠ x := by intro h; simp [g,h] at hv
    have hwx : w ≠ x := by intro h; simp [g,h] at hw
    have hnot : s(v, w) ∉ ({s(x, y)} : Set (Sym2 F.Vertex)) := by
      simp [hvx, hwx]
    exact f.valid (deleteEdges_adj.mpr ⟨ha, hnot⟩) (by simpa [g,hvx,hwx] using hv.trans hw.symm)
  · intro c
    have he : fiber g (some c) = (fiber f c).erase x := by
      ext v
      by_cases hv : v = x <;> simp [fiber,g,hv]
    rw [he]
    by_cases hc : c = f x
    · subst c
      rw [ite_eq_left rfl, Finset.card_erase_of_mem (by simp [fiber]), hfull]
    · rw [ite_eq_right hc, Finset.erase_eq_of_notMem, hfull]
      simpa [fiber, eq_comm] using hc

theorem Almost.extremal_exists (h : Nonempty (Almost F k s)) :
    ∃ φ : Almost F k s, φ.Extremal := by
  have hb : ∃ n, ∃ φ : Almost F k s, φ.b = n := by
    obtain ⟨φ⟩ := h
    exact ⟨φ.b, φ, rfl⟩
  obtain ⟨φ, hφ⟩ := Nat.find_spec hb
  have hA : ∃ n, ∃ ψ : Almost F k s, ψ.b = Nat.find hb ∧ (F.induced ψ.A).edges = n :=
    ⟨_, φ, hφ, rfl⟩
  obtain ⟨ψ, hψ, hψA⟩ := Nat.find_spec hA
  have hB : ∃ n, ∃ θ : Almost F k s, θ.b = Nat.find hb ∧
      (F.induced θ.A).edges = Nat.find hA ∧ (F.induced θ.B).edges = n :=
    ⟨_, ψ, hψ, hψA, rfl⟩
  obtain ⟨θ, hθ, hθA, hθB⟩ := Nat.find_spec hB
  refine ⟨θ, ?_, ?_, ?_⟩
  · intro χ
    have h := Nat.find_min' hb ⟨χ, rfl⟩
    have hχ := χ.a_add_b
    have hsum := θ.a_add_b
    omega
  · intro χ hχ
    have hbχ : χ.b = Nat.find hb := by
      have := χ.a_add_b
      have := θ.a_add_b
      omega
    exact hθA.trans_le (Nat.find_min' hA ⟨χ, hbχ, rfl⟩)
  · intro χ hχ hχA
    have hbχ : χ.b = Nat.find hb := by
      have := χ.a_add_b
      have := θ.a_add_b
      omega
    exact hθB.trans_le (Nat.find_min' hB ⟨χ, hbχ, hχA.symm.trans hθA, rfl⟩)

/-- If the vacancy sees all `k` classes, its degree bound forces exactly one
neighbor in each class. -/
theorem Almost.unique_neighbors_if_sees_all (φ : Almost F k s) (hm : Minimal k s F)
    (h : ∀ d, ∃ v ∈ φ.cls d, F.graph.Adj φ.uncolored v) :
    ∀ d, ∀ u ∈ φ.cls d, F.graph.Adj φ.uncolored u →
      ∀ v ∈ φ.cls d, F.graph.Adj φ.uncolored v → v = u := by
  classical
  choose w hw hh using h
  let N := neighbors F Finset.univ φ.uncolored
  let g (d : Fin k) : N := ⟨w d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh d⟩⟩
  have hw' (d : Fin k) : φ.color (w d) = some d := by simpa [Almost.cls,fiber] using hw d
  have hi : Function.Injective g := by
    intro d e h
    have he : w d = w e := congrArg Subtype.val h
    exact Option.some.inj ((hw' d).symm.trans (he.symm ▸ hw' e))
  have hcard : Fintype.card (Fin k) = Fintype.card N := by
    have h := Fintype.card_le_of_injective g hi
    rw [Fintype.card_fin,Fintype.card_coe] at h ⊢
    exact le_antisymm h (hm.admissible.degree_bound φ.uncolored)
  have hsur := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,hcard⟩).2
  have hun (d : Fin k) (v : F.Vertex) (hv : v ∈ φ.cls d) (ha : F.graph.Adj φ.uncolored v) :
      v = w d := by
    obtain ⟨e,he⟩ := hsur ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
    have he' : w e = v := congrArg Subtype.val he
    have hv' : φ.color v = some d := by simpa [Almost.cls,fiber] using hv
    have hed : e = d := Option.some.inj ((hw' e).symm.trans (he'.symm ▸ hv'))
    exact he'.symm.trans (congrArg w hed)
  exact fun d u hu ha v hv hb => (hun d v hv hb).trans (hun d u hu ha).symm

private theorem Almost.find_missed_class (hm : Minimal k s F) :
    ∃ (φ : Almost F k s) (d : Fin k), ∀ v ∈ φ.cls d, ¬ F.graph.Adj φ.uncolored v := by
  classical
  obtain ⟨f⟩ := F.colorable_of_degree hm.palette_ge hm.admissible.degree_bound
    hm.admissible.no_complete_copy
  let good (φ : Almost F k s) : Finset F.Vertex :=
    Finset.univ.filter (fun v => φ.color v = some (f v))
  let scores := (Finset.range (F.order+1)).filter (fun n =>
    ∃ φ : Almost F k s, (good φ).card = n)
  have hmem (φ : Almost F k s) : (good φ).card ∈ scores := by
    have h := Finset.card_le_univ (good φ)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h),φ,rfl⟩
  obtain ⟨φ₀⟩ := hm.almost_exists
  obtain ⟨n,hn,hmax⟩ := scores.exists_max_image id ⟨_,hmem φ₀⟩
  obtain ⟨φ,hnφ⟩ := (Finset.mem_filter.mp hn).2
  use φ
  by_contra! h
  let d := f φ.uncolored
  obtain ⟨w, hw, hadj⟩ := h d
  have hwc : φ.color w = some d := by simpa [Almost.cls, fiber] using hw
  have hunique := φ.unique_neighbors_if_sees_all hm h d w hw hadj
  let ψ := φ.exchange w d hw hunique
  have hnew : φ.uncolored ∈ good ψ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change φ.color (Equiv.swap w φ.uncolored φ.uncolored) = some d
    rw [Equiv.swap_apply_right]
    exact hwc
  have hnot : φ.uncolored ∉ good φ := by
    simp [good,(φ.uncolored_iff _).mpr rfl]
  have hnot' : w ∉ good φ := by
    intro hwg
    have he := Option.some.inj (hwc.symm.trans (Finset.mem_filter.mp hwg).2)
    exact f.valid hadj he
  have hlt : good φ ⊂ good ψ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,fun h => hnot (h.symm ▸ hnew)⟩
    intro v hv
    have hvw : v ≠ w := fun h => hnot' (h ▸ hv)
    have hvu : v ≠ φ.uncolored := fun h => hnot (h ▸ hv)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change φ.color (Equiv.swap w φ.uncolored v) = some (f v)
    rw [Equiv.swap_apply_of_ne_of_ne hvw hvu]
    exact (Finset.mem_filter.mp hv).2
  have h := Finset.card_lt_card hlt
  have h' := hmax _ (hmem ψ)
  change (good ψ).card ≤ n at h'
  omega

/-- Proposition 15. The vacancy is filled by moving it toward an agreed
proper coloring until it misses a class. -/
theorem Minimal.nearly_equitable (hm : Minimal k s F) :
    ∃ f : F.graph.Coloring (Fin k), F.IsNearlyEquitable f s := by
  classical
  obtain ⟨φ,d,hd⟩ := Almost.find_missed_class hm
  have hs : 0 < s := by
    have hn : 0 < F.order := Fintype.card_pos_iff.mpr ⟨φ.uncolored⟩
    by_contra! h
    have hz : s = 0 := by omega
    simp [hm.order_eq,hz] at hn
  have hds : d ≠ φ.small := fun h => hm.bad (φ.complete hs (h ▸ hd))
  let g (v : F.Vertex) : Fin k := if v = φ.uncolored then d else φ.totalColor v
  let f : F.graph.Coloring (Fin k) := SimpleGraph.Coloring.mk g (by
    intro v w ha he
    have hcol (x : F.Vertex) (hx : x ≠ φ.uncolored) :
        φ.color x = some (g x) := by simpa [g,hx] using φ.color_eq_some_total hx
    by_cases hv : v = φ.uncolored
    · subst v
      have hwd : φ.color w = some d := (hcol w ha.ne.symm).trans
        (congrArg some (he.symm.trans (ite_eq_left rfl)))
      exact hd w (by simpa [Almost.cls,fiber] using hwd) ha
    by_cases hw : w = φ.uncolored
    · subst w
      have hvd : φ.color v = some d := (hcol v hv).trans (congrArg some (he.trans (ite_eq_left rfl)))
      exact hd v (by simpa [Almost.cls,fiber] using hvd) ha.symm
    exact φ.proper v w _ ha (hcol v hv) ((hcol w hw).trans (congrArg some he.symm)))
  refine ⟨f,φ.small,d,hds.symm,?_⟩
  intro i
  have hcol : fiber f i = if i = d then insert φ.uncolored (φ.cls i) else φ.cls i := by
    change fiber g i = _
    ext v
    by_cases hv : v = φ.uncolored
    · subst v
      have hn := (φ.uncolored_iff _).mpr rfl
      by_cases hi : i = d <;> simp [g,Almost.cls,fiber,hn,hi,eq_comm]
    · by_cases hi : i = d <;>
        simp [g,Almost.cls,fiber,hv,hi,φ.color_eq_some_total hv]
  simp only [colorClassSize,← Nat.card_eq_fintype_card,← fiber_card]
  rw [hcol]
  have hN : φ.uncolored ∉ φ.cls i := by simp [Almost.cls,fiber,(φ.uncolored_iff _).mpr rfl]
  have hsize := φ.sizes i
  change (φ.cls i).card = _ at hsize
  by_cases hid : i = d
  · subst i
    rw [ite_eq_left rfl,Finset.card_insert_of_notMem hN,ite_eq_right hds]
    simp [hds] at hsize
    simp [hsize]
  · rw [ite_eq_right hid, ite_eq_right hid]
    by_cases his : i = φ.small <;> simp [his] at hsize ⊢ <;> omega

/-- Assigning a missed class to the vacancy gives a proper coloring of the
residual graph with its `b` labels. -/
theorem Almost.residual_colorable_of_miss (φ : Almost F k s) (hm : Minimal k s F) (d : Fin k)
    (hd : ∀ v ∈ φ.cls d, ¬ F.graph.Adj φ.uncolored v) :
    (F.induced φ.B).graph.Colorable φ.b := by
  classical
  have hnot : d ∉ φ.accessible := fun h => by
    obtain ⟨v,hv,ha⟩ := φ.uncolored_sees hm d h
    exact hd v hv ha
  let I := Finset.univ \ φ.accessible
  have hI : Fintype.card I = φ.b := by
    rw [Fintype.card_coe,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [Almost.b,Almost.a]
  let e : I ≃ Fin φ.b := Fintype.equivOfCardEq (hI.trans (Fintype.card_fin _).symm)
  let g (v : F.Vertex) := (φ.color v).getD d
  have hgv (v : F.Vertex) (hv : v ≠ φ.uncolored) : φ.color v = some (g v) := by
    cases h : φ.color v with
    | none => exact (hv ((φ.uncolored_iff v).mp h)).elim
    | some i => simp [g,h]
  have hgd : g φ.uncolored = d := by simp [g,(φ.uncolored_iff _).mpr rfl]
  have hcol (v : φ.B) : g v.val ∈ I := by
    by_cases hv : v.val = φ.uncolored
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => hnot (by simpa [hv,hgd] using h)⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h =>
        (Finset.mem_sdiff.mp v.property).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,h,hgv _ hv⟩)⟩
  refine ⟨SimpleGraph.Coloring.mk (fun v : φ.B => e ⟨g v.val,hcol v⟩) ?_⟩
  intro v w ha he
  have ha' : F.graph.Adj v.val w.val := ha
  have he' : g v.val = g w.val := congrArg Subtype.val (e.injective he)
  by_cases hv : v.val = φ.uncolored
  · have hw : w.val ≠ φ.uncolored := fun h => ha'.ne (hv.trans h.symm)
    have hwc := (hgv w.val hw).trans (congrArg some (he'.symm.trans ((congrArg g hv).trans hgd)))
    exact hd w.val (by simpa [Almost.cls,fiber] using hwc) (hv ▸ ha')
  by_cases hw : w.val = φ.uncolored
  · have hvc := (hgv v.val hv).trans (congrArg some (he'.trans ((congrArg g hw).trans hgd)))
    exact hd v.val (by simpa [Almost.cls,fiber] using hvc) (hw ▸ ha'.symm)
  exact φ.proper _ _ _ ha' (hgv v.val hv) ((hgv w.val hw).trans (congrArg some he'.symm))

/-- Choose an almost coloring whose vacancy misses a class and use that
class to color the residual side. -/
theorem Minimal.almost_with_colorable_residual (hm : Minimal k s F) :
    ∃ φ : Almost F k s, (F.induced φ.B).graph.Colorable φ.b := by
  obtain ⟨φ, d, hd⟩ := Almost.find_missed_class hm
  exact ⟨φ, φ.residual_colorable_of_miss hm d hd⟩

/-- The labels outside the accessible set already balance the residual
graph after the vacancy is deleted. -/
theorem Almost.equitable_at_vacancy (φ : Almost F k s) :
    (F.induced (φ.B.erase φ.uncolored)).Equitable φ.b := by
  classical
  let J := φ.B.erase φ.uncolored
  let P := Finset.univ \ φ.accessible
  have hP : Fintype.card P = φ.b := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [Almost.b, Almost.a]
  let e : P ≃ Fin φ.b := Fintype.equivOfCardEq (hP.trans (Fintype.card_fin _).symm)
  have hc (v : J) : φ.totalColor v.val ∈ P := by
    obtain ⟨hv, hB⟩ := Finset.mem_erase.mp v.property
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
      (Finset.mem_sdiff.mp hB).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h, φ.color_eq_some_total hv⟩)⟩
  let g (v : J) : Fin φ.b := e ⟨φ.totalColor v.val,hc v⟩
  let c : (F.induced J).graph.Coloring (Fin φ.b) := SimpleGraph.Coloring.mk g (by
    intro v w ha h
    have he := congrArg Subtype.val (e.injective h)
    exact φ.proper _ _ (φ.totalColor v.val) ha
      (φ.color_eq_some_total (Finset.mem_erase.mp v.property).1)
      ((φ.color_eq_some_total (Finset.mem_erase.mp w.property).1).trans (congrArg some he.symm)))
  have hcard (i : Fin φ.b) : colorClassSize c i = s := by
    let j := e.symm i
    have hj : j.val ∉ φ.accessible := (Finset.mem_sdiff.mp j.property).2
    have hj' : j.val ≠ φ.small := fun he => hj (he.symm ▸ φ.small_accessible)
    have hsub : φ.cls j.val ⊆ J := by
      intro v hv
      have he : φ.color v = some j.val := by simpa [Almost.cls, fiber] using hv
      apply Finset.mem_erase.mpr
      constructor
      · intro h
        rw [h, (φ.uncolored_iff _).mpr rfl] at he
        cases he
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        rintro ha
        obtain ⟨d,hd,hv⟩ := (Finset.mem_filter.mp ha).2
        exact hj ((Option.some.inj (hv.symm.trans he)) ▸ hd)
    have hg (v : J) : c v = i ↔ v.val ∈ φ.cls j.val := by
      change e ⟨φ.totalColor v.val,hc v⟩ = i ↔ _
      rw [← e.apply_symm_apply i, e.injective.eq_iff, Subtype.ext_iff]
      have he := φ.color_eq_some_total (Finset.mem_erase.mp v.property).1
      simp [Almost.cls, fiber, he, j]
    let q := (Equiv.subtypeEquivRight hg).trans (Equiv.subtypeSubtypeEquivSubtype (fun hx => hsub hx))
    simp only [colorClassSize]
    rw [← Nat.card_eq_fintype_card]
    change Nat.card {v : J // c v = i} = s
    rw [Nat.card_congr q, Nat.card_eq_fintype_card, Fintype.card_coe]
    simpa [Almost.cls, hj'] using φ.sizes j.val
  exact ⟨c,fun i j => by rw [hcard i,hcard j]; omega⟩

private theorem Almost.no_saturated_upper_clique (φ : Almost F k s)
    (hm : Minimal k s F) (hext : φ.Extremal) (ha : 3 ≤ φ.a) (hb : φ.b ≤ 1) :
    (neighbors F φ.B φ.uncolored).card < φ.b := by
  classical
  by_contra! hn
  have hu := φ.uncolored_mem_B
  have hd : (neighbors F φ.B φ.uncolored).card = φ.b :=
    le_antisymm (φ.residual_degree hm _ hu) hn
  have hN := φ.saturated_accessible_card hm _ hu hd
  have hcl := (State.accessible_neighbor_component_of_good hm φ hext ha _ hu hN
    φ.equitable_at_vacancy).1
  let Q := insert φ.uncolored (neighbors F φ.A φ.uncolored)
  have hQ : Clique F Q := clique_insert_of_adjacent hcl (fun _ hw => (Finset.mem_filter.mp hw).2)
  have hsize : Q.card = φ.a + 1 := by
    have hn : φ.uncolored ∉ neighbors F φ.A φ.uncolored :=
      fun h => F.graph.irrefl (Finset.mem_filter.mp h).2
    dsimp only [Q]
    rw [Finset.card_insert_of_notMem hn,hN]
  have hab := φ.a_add_b
  rcases Nat.eq_zero_or_pos φ.b with hb₀ | hb₁
  · exact hm.admissible.no_complete_copy (copy_of_clique (by omega : Q.card = k+1) hQ)
  · exact hm.no_clique_of_palette_size (by omega) Q (by omega) hQ

theorem Almost.residual_pos_of_extremal (φ : Almost F k s) (hm : Minimal k s F)
    (hext : φ.Extremal) (ha : 3 ≤ φ.a) : 0 < φ.b := by
  by_contra! h
  have := φ.no_saturated_upper_clique hm hext ha (h.trans (by decide))
  omega

theorem Almost.residual_pos_of_minimal (φ : Almost F k s) (hm : Minimal k s F) : 0 < φ.b := by
  by_contra! hn
  obtain ⟨ψ,hψ⟩ := Almost.extremal_exists (Nonempty.intro φ)
  have h := hψ.1 φ
  have hφ := φ.a_add_b
  have hsum := ψ.a_add_b
  have hk := hm.palette_ge
  have := ψ.residual_pos_of_extremal hm hψ (by omega)
  omega

theorem Almost.good_partition_one_of_independent (φ : Almost F k s) (hb : φ.b = 1)
    (hI : Independent F φ.B) : φ.GoodPartition := by
  intro U _ hout
  rw [hb]
  apply Independent.equitable_one
  intro v hv w hw ha
  have in_residual {x y : F.Vertex} (hx : x ∈ U) (hy : y ∈ U) (hxy : F.graph.Adj x y) : x ∈ φ.B := by
    by_contra hn
    have hlo : 0 < (neighbors F U x).card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩⟩
    have hdeg := hout x hx hn
    omega
  exact hI v (in_residual hv hw ha) w (in_residual hw hv ha.symm) ha

/-- At residual palette one the saturated-neighborhood argument makes the
whole residual side independent. -/
theorem Almost.good_partition_one (φ : Almost F k s) (hm : Minimal k s F)
    (hext : φ.Extremal) (ha : 3 ≤ φ.a) (hb : φ.b = 1) : φ.GoodPartition := by
  classical
  have hN := φ.no_saturated_upper_clique hm hext ha hb.le
  have hnone : neighbors F φ.B φ.uncolored = ∅ := Finset.card_eq_zero.mp (by omega)
  have heq := φ.equitable_at_vacancy
  rw [hb] at heq
  obtain ⟨g,_⟩ := heq
  have hI : Independent F φ.B := by
    intro v hv w hw h
    by_cases hv' : v = φ.uncolored
    · have h := Finset.mem_filter.mpr ⟨hw,hv' ▸ h⟩
      exact Finset.notMem_empty w (hnone ▸ h)
    by_cases hw' : w = φ.uncolored
    · have h := Finset.mem_filter.mpr ⟨hv,hw' ▸ h.symm⟩
      exact Finset.notMem_empty v (hnone ▸ h)
    exact g.valid (show (F.induced (φ.B.erase φ.uncolored)).graph.Adj
      ⟨v,Finset.mem_erase.mpr ⟨hv',hv⟩⟩ ⟨w,Finset.mem_erase.mpr ⟨hw',hw⟩⟩ from h)
      (Subsingleton.elim _ _)
  exact φ.good_partition_one_of_independent hb hI

end
end ChenLihWu.Certificate
