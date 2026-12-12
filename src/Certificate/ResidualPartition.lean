module

public import Certificate.ExtremalStart
public import Certificate.RigidRemainder

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open SimpleGraph
open scoped BigOperators

variable {F H J : FiniteGraph} {k s p : ℕ}

private def FiniteGraph.restrict_regular_copy {X Y : Finset F.Vertex}
    (hd : ∀ v ∈ X, v ∉ Y → (neighbors F X v).card < p)
    (hr : J.graph.IsRegularOfDegree p) (f : J.graph.Copy (F.induced X).graph) :
    J.graph.Copy (F.induced Y).graph := by
  classical
  have hm (v : J.Vertex) : (f v).val ∈ Y := by
    by_contra hn
    have h := f.degree_le v
    erw [hr v, F.induced_degree X (f v)] at h
    exact (not_lt_of_ge h) (hd _ (f v).property hn)
  refine ⟨⟨fun v => ⟨(f v).val,hm v⟩, fun {_ _} h => f.toHom.map_adj h⟩,?_⟩
  intro v w h
  apply f.injective
  apply Subtype.ext
  exact congrArg (fun x : Y => x.val) h

private theorem clique_regular (p : ℕ) : (FiniteGraph.clique (p+1)).graph.IsRegularOfDegree p := by
  classical
  intro v
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  have h (w : Fin (p+1)) : Nat.card ((completeGraph (Fin (p+1))).neighborSet w) = p := by
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, complete_graph_degree]
    simp
  exact h v

/-- The small color is accessible, so the residual side uses strictly fewer colors. -/
theorem Almost.b_lt_k (φ : Almost F k s) : φ.b < k := by
  have ha : 0 < φ.a := Finset.card_pos.mpr ⟨_,φ.small_accessible⟩
  have := φ.a_add_b
  omega

theorem FiniteGraph.induced_colorable_of_degree {X : Finset F.Vertex} (hp : 3 ≤ p)
    (hd : ∀ v ∈ X, (neighbors F X v).card ≤ p)
    (hK : ¬ completeGraph (Fin (p+1)) ⊑ (F.induced X).graph) :
    (F.induced X).graph.Colorable p :=
  (F.induced X).colorable_of_degree hp ((F.induced X).neighbors_card_le (F.induced_maxDegree hd)) hK

/-- The component exclusions in Lemma 3.6 are inherited when each vertex
outside the residual side has slack in the degree bound. -/
theorem Almost.good_partition_of_exclusions (φ : Almost F k s) (hm : Minimal k s F)
    (hp : 3 ≤ φ.b)
    (hK : ¬ completeGraph (Fin (φ.b+1)) ⊑ (F.induced φ.B).graph)
    (hQ : Odd φ.b → ¬ completeBipartiteGraph (Fin φ.b) (Fin φ.b) ⊑ (F.induced φ.B).graph) :
    φ.GoodPartition := by
  classical
  intro X hd hstrict
  let H := F.induced X
  have hK' : ¬ completeGraph (Fin (φ.b+1)) ⊑ H.graph := fun ⟨f⟩ =>
    hK ⟨FiniteGraph.restrict_regular_copy hstrict (J := .clique (φ.b+1)) (clique_regular φ.b) f⟩
  apply FiniteGraph.smaller_palette_conjecture hm hp φ.b_lt_k H (F.induced_maxDegree hd)
    (F.induced_colorable_of_degree hp hd hK')
  intro ho C h
  obtain ⟨e⟩ := h
  let J : FiniteGraph := ⟨Fin φ.b ⊕ Fin φ.b,inferInstance,
    completeBipartiteGraph (Fin φ.b) (Fin φ.b)⟩
  let i := (SimpleGraph.Copy.induce H.graph C.supp).comp e.symm.toCopy
  exact hQ ho ⟨FiniteGraph.restrict_regular_copy hstrict (J := J)
    (completeBipartite_regular φ.b) i⟩

theorem FiniteGraph.order_dvd_of_not_equitable (H : FiniteGraph) (hp : 3 ≤ p)
    (hlower : PaletteConjecture p) (hd : maximumDegree H.graph ≤ p)
    (hf : H.graph.Colorable p) (hn : ¬ H.Equitable p) : p ∣ H.order := by
  classical
  obtain ⟨_,C,t,⟨e⟩,⟨f,hf⟩,_⟩ := H.uniform_complement_of_exception hp hlower hd hf hn
  let R := H.outsideComponent C
  have hR : R.card = p * t := by
    have h := sum_fiber_card f
    change ∑ i : Fin p, (fiber f i).card = Fintype.card R at h
    have hf' (i : Fin p) : (fiber f i).card = t := by
      simpa only [FiniteGraph.colorClassSize_eq_fiber] using hf i
    simpa [hf', Fintype.card_coe] using h.symm
  have hC : Fintype.card C.supp = p + p := by
    have he : Fintype.card C.supp = Fintype.card (Fin p ⊕ Fin p) :=
      Fintype.card_congr e.toEquiv
    exact he.trans (by simp)
  have h : R.card + Fintype.card C.supp = H.order := by
    have hpart := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (s := (Finset.univ : Finset H.Vertex).filter (fun v => v ∈ C.supp)))
    have he : Finset.univ \ Finset.univ.filter (fun v => v ∈ C.supp) = R := by
      ext v
      simp [R,FiniteGraph.outsideComponent]
    have hcard : (Finset.univ.filter (fun v => v ∈ C.supp)).card = Fintype.card C.supp :=
      (Fintype.card_subtype _).symm
    simpa only [he,hcard, Finset.card_univ, FiniteGraph.order] using hpart
  refine ⟨t+2,?_⟩
  rw [← h,hR,hC,Nat.mul_add]
  omega

theorem FiniteGraph.sum_colorClassSize (f : F.graph.Coloring (Fin p)) :
    ∑ i, colorClassSize f i = F.order := by
  classical
  simpa only [FiniteGraph.colorClassSize_eq_fiber, FiniteGraph.order] using sum_fiber_card f

/-- Equitable classes at order `p*t+r` have a common size `t`, apart from
the `r` larger classes. -/
theorem equitable_profile {f : F.graph.Coloring (Fin p)} (hf : IsEquitableColoring f)
    {t r : ℕ} (hr : r < p) (hV : F.order = p*t+r) :
    ∃ L : Finset (Fin p), L.card = r ∧ ∀ i, colorClassSize f i = t + if i ∈ L then 1 else 0 := by
  classical
  let sz := colorClassSize f
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin p)) sz
    ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  let m := sz a
  let L := Finset.univ.filter (fun i => m < sz i)
  have hmem (i : Fin p) : i ∈ L ↔ m < sz i := by simp [L]
  have hL (i : Fin p) : sz i = m + if i ∈ L then 1 else 0 := by
    have hlo := ha i (Finset.mem_univ _)
    have hhi := (hf i a).1
    change sz i ≤ m + 1 at hhi
    change m ≤ sz i at hlo
    by_cases hi : m < sz i
    · rw [ite_eq_left ((hmem i).mpr hi)]
      omega
    · rw [ite_eq_right (fun h => hi ((hmem i).mp h))]
      omega
  have hLc : L.card < p := by
    have h := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ L,fun h => (lt_irrefl m) ((hmem a).mp (h.symm ▸ Finset.mem_univ a))⟩)
    simpa using h
  have hsum : ∑ i, sz i = p*m + L.card := by
    simp_rw [hL,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,← Finset.sum_filter]
    rw [show Finset.univ.filter (fun i => i ∈ L) = L by ext i; simp]
    simp
  have heq : p*m + L.card = p*t+r := hsum.symm.trans ((F.sum_colorClassSize f).trans hV)
  have hm : m = t := by
    have h (u v : ℕ) (huv : u < v) : p*u + p ≤ p*v := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ huv
    by_contra hb
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · have := h m t hlt
      omega
    · have := h t m hgt
      omega
  exact ⟨L,by rw [hm] at heq; omega,fun i => (hL i).trans (by rw [hm])⟩

/-- Join the colorings of two disjoint induced sides of a partition. -/
theorem color_union {X Y : Finset F.Vertex} (hdis : Disjoint X Y)
    (hn : ∀ x ∈ X, ∀ y ∈ Y, ¬ F.graph.Adj x y)
    (f : (F.induced X).graph.Coloring (Fin p)) (g : (F.induced Y).graph.Coloring (Fin p)) :
    ∃ h : (F.induced (X ∪ Y)).graph.Coloring (Fin p), ∀ i,
      colorClassSize h i = colorClassSize f i + colorClassSize g i :=
  FiniteGraph.coloring_of_sum
    (F.inducedUnionIso (Finset.coe_union X Y) (Finset.disjoint_coe.mpr hdis) hn) f g

theorem colorClassSize_relabel (f : H.graph.Coloring (Fin p)) (e : Equiv.Perm (Fin p))
    (i : Fin p) :
    colorClassSize (H.graph.recolorOfEquiv e f) i = colorClassSize f (e.symm i) := by
  simp only [colorClassSize,← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine Equiv.subtypeEquivProp (funext (fun v => propext ?_))
  change e (f v) = i ↔ f v = e.symm i
  exact ⟨fun h => (e.symm_apply_apply _).symm.trans (congrArg e.symm h),
    fun h => (congrArg e h).trans (e.apply_symm_apply _)⟩

theorem card_of_induced_biclique {Q : Finset F.Vertex}
    (h : IsCompleteBipartiteGraph p (F.induced Q).graph) : Q.card = p * 2 := by
  obtain ⟨e⟩ := h
  have hc : Fintype.card Q = Fintype.card (Fin p ⊕ Fin p) := Fintype.card_congr e.toEquiv
  simpa [Nat.mul_two] using hc

/-- Removing a residual biclique takes two vertices per color from the residual side. -/
theorem Almost.biclique_complement_card (φ : Almost F k s) {Q : Finset F.Vertex}
    (hp : 1 < φ.b) (hQ : Q ⊆ φ.B) (hcard : Q.card = φ.b * 2) :
    2 ≤ s ∧ (φ.B \ Q).card = φ.b * (s-2) + 1 := by
  have hs : 2 ≤ s := by
    have h := Finset.card_le_card hQ
    rw [hcard, φ.B_card] at h
    by_contra! hn
    have he := Nat.mul_le_mul_left φ.b (show s ≤ 1 by omega)
    rw [Nat.mul_one] at he
    omega
  refine ⟨hs, ?_⟩
  have h := Finset.card_sdiff_add_card_eq_card hQ
  rw [hcard, φ.B_card] at h
  have hmul : φ.b * (s-2) + φ.b * 2 = φ.b * s := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hs]
  omega

theorem Almost.good_biclique_vertex (φ : Almost F k s) (hm : Minimal k s F) (hp : 3 ≤ φ.b)
    (hK : ¬ completeGraph (Fin (φ.b+1)) ⊑ (F.induced φ.B).graph)
    {Q : Finset F.Vertex} (hQ : Q ⊆ φ.B)
    (hclosed : ∀ x ∈ Q, ∀ z ∈ φ.B, F.graph.Adj x z → z ∈ Q)
    (hQiso : IsCompleteBipartiteGraph φ.b (F.induced Q).graph)
    {y : F.Vertex} (hy : y ∈ Q) : (F.induced (φ.B.erase y)).Equitable φ.b := by
  classical
  let R := φ.B \ Q
  let T := Q.erase y
  have hcardQ := card_of_induced_biclique hQiso
  obtain ⟨hs, hcardR⟩ := φ.biclique_complement_card (by omega) hQ hcardQ
  have hR : (F.induced R).order = φ.b*(s-2)+1 := (Fintype.card_coe R).trans hcardR
  have hT : (F.induced T).order = φ.b+(φ.b-1) := by
    change Fintype.card T = _
    rw [Fintype.card_coe,Finset.card_erase_of_mem hy,hcardQ]
    omega
  have equiv {X : Finset F.Vertex} (hX : X ⊆ φ.B)
      {a r : ℕ} (hr₀ : 0 < r) (hr : r < φ.b)
      (horder : (F.induced X).order = φ.b*a+r) :
      (F.induced X).Equitable φ.b := by
    have hd (v : F.Vertex) (hv : v ∈ X) : (neighbors F X v).card ≤ φ.b :=
      (count_neighbors_mono hX v).trans (φ.residual_degree hm v (hX hv))
    have hK' : ¬ completeGraph (Fin (φ.b+1)) ⊑ (F.induced X).graph := by
      rintro ⟨f⟩
      exact hK ⟨(F.graph.induceHomOfLE (Finset.coe_subset.mpr hX)).toCopy.comp f⟩
    by_contra hn
    have h := (F.induced X).order_dvd_of_not_equitable hp
      (FiniteGraph.smaller_palette_conjecture hm hp φ.b_lt_k) (F.induced_maxDegree hd)
      (F.induced_colorable_of_degree hp hd hK') hn
    have hs : φ.b ∣ φ.b*a+r := horder ▸ h
    have h' : φ.b ∣ r := by
      have he := Nat.dvd_sub hs (Nat.dvd_mul_right φ.b a)
      rwa [Nat.add_sub_cancel_left] at he
    exact (not_lt_of_ge (Nat.le_of_dvd hr₀ h')) hr
  obtain ⟨f,hf⟩ := equiv (show R ⊆ φ.B from Finset.sdiff_subset) (by omega) (by omega) hR
  obtain ⟨g,hg⟩ := equiv ((Finset.erase_subset _ _).trans hQ) (by omega) (by omega)
    (show (F.induced T).order = φ.b*1+(φ.b-1) by simpa using hT)
  obtain ⟨L,hL,hfs⟩ := equitable_profile hf (show 1 < φ.b by omega) hR
  obtain ⟨M,hM,hgs⟩ := equitable_profile hg (show φ.b-1 < φ.b by omega)
    (show (F.induced T).order = φ.b*1+(φ.b-1) by simpa using hT)
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hL
  have hM' : (Finset.univ \ M).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hM]
    omega
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hM'
  let e := Equiv.swap j i
  let g' := (F.induced T).graph.recolorOfEquiv e g
  have hg' (c : Fin φ.b) : colorClassSize g' c = 1 + if c = i then 0 else 1 := by
    rw [colorClassSize_relabel,hgs]
    have hmem : e.symm c ∉ M ↔ c = i := by
      have he : e.symm c ∈ Finset.univ \ M ↔ e.symm c ∉ M := by simp
      rw [← he,hj,Finset.mem_singleton]
      exact e.symm_apply_eq.trans (by simp [e])
    by_cases hc : c = i
    · rw [ite_eq_right (hmem.mpr hc),ite_eq_left hc]
    · have hm : e.symm c ∈ M := by by_contra hn; exact hc (hmem.mp hn)
      simp [hc,hm]
  have hd : Disjoint R T :=
    Finset.disjoint_left.mpr (fun _ hr ht => (Finset.mem_sdiff.mp hr).2 (Finset.mem_of_mem_erase ht))
  have hmiss : ∀ x ∈ R, ∀ z ∈ T, ¬ F.graph.Adj x z := fun x hx z hz ha =>
    (Finset.mem_sdiff.mp hx).2 (hclosed z (Finset.mem_of_mem_erase hz) x (Finset.mem_sdiff.mp hx).1 ha.symm)
  have hu : R ∪ T = φ.B.erase y := by
    ext x
    simp only [R,T,Finset.mem_union,Finset.mem_sdiff,Finset.mem_erase]
    by_cases hx : x ∈ Q
    · simp [hx, hQ hx]
    · have hxy : x ≠ y := fun h => hx (h.symm ▸ hy)
      simp [hx,hxy]
  obtain ⟨c,hc⟩ := color_union hd hmiss f g'
  rw [← hu]
  refine ⟨c,fun a b => ?_⟩
  have hs' (c' : Fin φ.b) : colorClassSize c c' = s := by
    rw [hc,hfs,hg',hi]
    by_cases h : c' = i <;> simp [h] <;> omega
  rw [hs' a,hs' b]
  omega

/-- Deleting a vertex outside a clique of size `φ.b+1` cannot make the residual graph colorable. -/
private theorem clique_meets_vacancy {φ : Almost F k s} {Q : Finset F.Vertex} (hQ : Q ⊆ φ.B)
    (hQc : Q.card = φ.b+1) (hcl : Clique F Q) {y : F.Vertex}
    (hgood : (F.induced (φ.B.erase y)).Equitable φ.b) : y ∈ Q := by
  classical
  by_contra hy
  obtain ⟨f,_⟩ := hgood
  let includeQ (v : Q) : ↥(φ.B.erase y) :=
    ⟨v.val,Finset.mem_erase.mpr ⟨fun he => hy (he ▸ v.property),hQ v.property⟩⟩
  have bound := f.colorable.card_le_of_pairwise_adj includeQ (fun {v w} hne =>
    hcl _ v.property _ w.property (fun he => hne (Subtype.ext he)))
  simp [Nat.card_eq_fintype_card,hQc] at bound

theorem Almost.good_clique_vertex (φ : Almost F k s)
    {Q : Finset F.Vertex} (hQ : Q ⊆ φ.B)
    (hclosed : ∀ x ∈ Q, ∀ z ∈ φ.B, F.graph.Adj x z → z ∈ Q)
    (hQc : Q.card = φ.b+1) (hcl : Clique F Q) {y : F.Vertex} (hy : y ∈ Q) :
    (F.induced (φ.B.erase y)).Equitable φ.b := by
  classical
  let z := φ.uncolored
  have hz : z ∈ Q := clique_meets_vacancy hQ hQc hcl φ.equitable_at_vacancy
  let e := Equiv.swap y z
  have heQ (v : F.Vertex) (hv : v ∈ Q) : e v ∈ Q := by
    by_cases hvy : v = y
    · simpa [e,hvy] using hz
    · by_cases hvz : v = z
      · simpa [e,hvz] using hy
      · rwa [Equiv.swap_apply_of_ne_of_ne hvy hvz]
  have hfix (v : F.Vertex) (hv : v ∉ Q) : e v = v :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hv (h.symm ▸ hy)) (fun h => hv (h.symm ▸ hz))
  have heB (v : F.Vertex) (hv : v ∈ φ.B) : e v ∈ φ.B := by
    by_cases h : v ∈ Q
    · exact hQ (heQ v h)
    · exact (hfix v h).symm ▸ hv
  have heAdj (v w : F.Vertex) (hv : v ∈ φ.B) (hw : w ∈ φ.B) :
      F.graph.Adj (e v) (e w) ↔ F.graph.Adj v w := by
    by_cases hvq : v ∈ Q <;> by_cases hwq : w ∈ Q
    · refine ⟨fun h => hcl v hvq w hwq (fun he => h.ne (congrArg e he)),
        fun h => hcl _ (heQ v hvq) _ (heQ w hwq) (fun he => h.ne (e.injective he))⟩
    · rw [hfix w hwq]
      exact ⟨fun h => (hwq (hclosed _ (heQ v hvq) w hw h)).elim,
        fun h => (hwq (hclosed _ hvq w hw h)).elim⟩
    · rw [hfix v hvq]
      exact ⟨fun h => (hvq (hclosed _ (heQ w hwq) v hv h.symm)).elim,
        fun h => (hvq (hclosed _ hwq v hv h.symm)).elim⟩
    · rw [hfix v hvq,hfix w hwq]
  have he_y : e y = z := Equiv.swap_apply_left _ _
  have he_z : e z = y := Equiv.swap_apply_right _ _
  have him (v : F.Vertex) (hv : v ∈ φ.B.erase y) : e v ∈ φ.B.erase z :=
    Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hv).1 (e.injective (h.trans he_y.symm)),
      heB v (Finset.mem_of_mem_erase hv)⟩
  have hinv (v : F.Vertex) (hv : v ∈ φ.B.erase z) : e v ∈ φ.B.erase y :=
    Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hv).1 (e.injective (h.trans he_z.symm)),
      heB v (Finset.mem_of_mem_erase hv)⟩
  let q : (F.induced (φ.B.erase y)).graph ≃g (F.induced (φ.B.erase z)).graph := {
    toEquiv := {
      toFun := fun v => ⟨e v.val,him v.val v.property⟩
      invFun := fun v => ⟨e v.val,hinv v.val v.property⟩
      left_inv := fun v => Subtype.ext (Equiv.swap_apply_self _ _ _)
      right_inv := fun v => Subtype.ext (Equiv.swap_apply_self _ _ _) }
    map_rel_iff' := fun {v w} => heAdj v.val w.val (Finset.mem_of_mem_erase v.property)
      (Finset.mem_of_mem_erase w.property) }
  exact FiniteGraph.equitable_of_iso q φ.equitable_at_vacancy

structure ComponentOn (F : FiniteGraph) (B Q : Finset F.Vertex) : Prop where
  sub : Q ⊆ B
  nonempty : Q.Nonempty
  connected : ConnectedOn F Q
  closed : ∀ v ∈ Q, ∀ w ∈ B, F.graph.Adj v w → w ∈ Q

namespace ComponentOn

variable {B Q R : Finset F.Vertex}

private theorem eq_piece (h : ComponentOn F B Q) {v : F.Vertex} (hv : v ∈ Q) :
    Q = piece F B v := by
  ext w
  refine ⟨fun hw => Finset.mem_filter.mpr ⟨h.sub hw,(h.connected v hv w hw).mono h.sub⟩,
    fun hw => (((Finset.mem_filter.mp hw).2).stays hv h.closed).1⟩

theorem of_piece {v : F.Vertex} (hv : v ∈ B) : ComponentOn F B (piece F B v) :=
  ⟨piece_sub _ _,⟨v,mem_piece_self hv⟩,piece_connected hv,fun _ hu _ hw ha => piece_closed hu hw ha⟩

theorem eq_of_mem (hQ : ComponentOn F B Q) (hR : ComponentOn F B R)
    {x : F.Vertex} (hxQ : x ∈ Q) (hxR : x ∈ R) : Q = R :=
  (hQ.eq_piece hxQ).trans (hR.eq_piece hxR).symm

theorem of_regular (hsub : Q ⊆ B) (hne : Q.Nonempty) (hc : ConnectedOn F Q)
    (hd : ∀ v ∈ B, (neighbors F B v).card ≤ p)
    (hreg : ∀ v ∈ Q, (neighbors F Q v).card = p) :
    ComponentOn F B Q := by
  refine ⟨hsub,hne,hc,?_⟩
  intro v hv w hw ha
  have he := Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hsub)
    ((hd v (hsub hv)).trans_eq (hreg v hv).symm)
  exact (Finset.mem_filter.mp (he.symm ▸
    (Finset.mem_filter.mpr ⟨hw,ha⟩ : w ∈ neighbors F B v))).1

theorem as_connectedComponent (h : ComponentOn F B Q) :
    ∃ C : (F.induced B).graph.ConnectedComponent,
      (∀ v : B, v ∈ C.supp ↔ v.val ∈ Q) ∧ Nonempty ((F.induced Q).graph ≃g C.toSimpleGraph) := by
  obtain ⟨v,hv⟩ := h.nonempty
  let G := (F.induced B).graph
  let u : B := ⟨v,h.sub hv⟩
  let C := G.connectedComponentMk u
  have hr {x y : B} (p : G.Walk x y) : ReachOn F B x.val y.val := by
    induction p with
    | nil => exact .refl
    | @cons x z y hxz _ ih => exact (ReachOn.single x.property z.property hxz).trans ih
  have hreach {x y : F.Vertex} (hx : x ∈ B) (hy : y ∈ B) (hr : ReachOn F B x y) :
      G.Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
    induction hr with
    | refl => exact SimpleGraph.Reachable.rfl
    | tail _ he ih =>
      exact (ih he.1).trans (show G.Adj ⟨_,he.1⟩ ⟨_,hy⟩ from he.2.2).reachable
  have he (w : B) : w ∈ C.supp ↔ w.val ∈ Q := by
    refine ⟨fun hw => ?_,fun hw => ?_⟩
    · have h' : G.Reachable u w := SimpleGraph.ConnectedComponent.exact ((C.mem_supp_iff w).mp hw).symm
      obtain ⟨p⟩ := h'
      exact ((hr p).stays hv h.closed).1
    · exact (C.mem_supp_iff w).mpr
        (SimpleGraph.ConnectedComponent.sound (hreach u.property w.property
          ((h.connected v hv w.val hw).mono h.sub))).symm
  refine ⟨C,he,⟨?_⟩⟩
  exact {
    toEquiv := {
      toFun := fun w => ⟨⟨w.val,h.sub w.property⟩,(he _).mpr w.property⟩
      invFun := fun w => ⟨w.val.val,(he w.val).mp w.property⟩
      left_inv := fun w => Subtype.ext rfl
      right_inv := fun w => Subtype.ext (Subtype.ext rfl) }
    map_rel_iff' := Iff.rfl }

/-- A regular connected copy at the degree bound induces a whole component. -/
theorem of_regular_copy (hd : ∀ v ∈ B, (neighbors F B v).card ≤ p)
    (hJ : J.graph.Connected) (hreg : J.graph.IsRegularOfDegree p)
    (f : J.graph.Copy (F.induced B).graph) :
    ∃ Q, ComponentOn F B Q ∧ Nonempty ((F.induced Q).graph ≃g J.graph) := by
  classical
  let g (v : J.Vertex) : F.Vertex := (f v).val
  let Q := Finset.univ.image g
  have hi : Function.Injective g := Subtype.val_injective.comp f.injective
  have hmem (v : J.Vertex) : g v ∈ Q := Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩
  have hN (v : J.Vertex) : neighbors F B (g v) = (J.graph.neighborFinset v).image g := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_filter.mpr ⟨(f u).property, f.toHom.map_adj (J.graph.mem_neighborFinset _ _ |>.mp hu)⟩
    · rw [Finset.card_image_of_injective _ hi,J.graph.card_neighborFinset_eq_degree,hreg v]
      exact hd _ (f v).property
  have hstep {u v : J.Vertex} (h : J.graph.Adj u v) : ReachOn F Q (g u) (g v) :=
    ReachOn.single (hmem u) (hmem v) (f.toHom.map_adj h)
  have hwalk {u v : J.Vertex} (h : J.graph.Walk u v) : ReachOn F Q (g u) (g v) := by
    induction h with
    | nil => exact .refl
    | cons ha _ ih => exact (hstep ha).trans ih
  have hconn : ConnectedOn F Q := by
    intro v hv w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨h⟩ := hJ i j
    exact hwalk h
  have hQsub : Q ⊆ B := fun _ h => by obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h; exact (f v).property
  obtain ⟨v⟩ := hJ.nonempty
  refine ⟨Q,⟨hQsub,⟨g v,hmem v⟩,hconn,?_⟩,?_⟩
  · intro u hu w hw ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    have h : w ∈ (J.graph.neighborFinset i).image g := hN i ▸ Finset.mem_filter.mpr ⟨hw,ha⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact hmem j
  · have hbij : Function.Bijective (fun i : J.Vertex => (⟨g i,hmem i⟩ : Q)) := by
      refine ⟨fun _ _ h => hi (congrArg (fun x : Q => x.val) h),?_⟩
      intro v
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp v.property
      exact ⟨j,Subtype.ext hj⟩
    let e := Equiv.ofBijective _ hbij
    refine ⟨({ toEquiv := e,map_rel_iff' := ?_ } : J.graph ≃g (F.induced Q).graph).symm⟩
    intro a b
    change F.graph.Adj (g a) (g b) ↔ _
    refine ⟨fun h => ?_,fun h => f.toHom.map_adj h⟩
    have hm : g b ∈ (J.graph.neighborFinset a).image g :=
      hN a ▸ Finset.mem_filter.mpr ⟨(f b).property,h⟩
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
    exact (hi he) ▸ (J.graph.mem_neighborFinset a j).mp hj

end ComponentOn

def ResidualException (F : FiniteGraph) (p : ℕ) (Q : Finset F.Vertex) : Prop :=
  IsCompleteGraph p (F.induced Q).graph ∨
    (Odd p ∧ IsCompleteBipartiteGraph p (F.induced Q).graph)

theorem ResidualException.regular {Q : Finset F.Vertex} (h : ResidualException F p Q) :
    ∀ v ∈ Q, (neighbors F Q v).card = p := by
  classical
  intro v hv
  rw [← F.induced_degree Q ⟨v,hv⟩]
  rcases h with h | ⟨_,h⟩
  · obtain ⟨e⟩ := h
    rw [← e.degree_eq ⟨v,hv⟩, complete_graph_degree]
    simp
  · obtain ⟨e⟩ := h
    exact (e.degree_eq ⟨v,hv⟩).symm.trans (completeBipartite_regular p _)

def exceptionsOn (F : FiniteGraph) (B : Finset F.Vertex) (p : ℕ) :
    Finset (Finset F.Vertex) :=
  B.powerset.filter (fun Q => ComponentOn F B Q ∧ ResidualException F p Q)

theorem mem_exceptionsOn {B Q : Finset F.Vertex} :
    Q ∈ exceptionsOn F B p ↔ ComponentOn F B Q ∧ ResidualException F p Q := by
  simp only [exceptionsOn,Finset.mem_filter,Finset.mem_powerset]
  exact ⟨And.right,fun h => ⟨h.1.sub,h⟩⟩

/-- Moving a vacancy from `y` to `x` preserves every new exception avoiding
`x`. If the exception count does not drop, the exception at `y` is replaced
by one at `x`, and the count stays equal. -/
theorem exception_push {B : Finset F.Vertex} {x y : F.Vertex}
    {Q : Finset F.Vertex} (hQ : Q ∈ exceptionsOn F B p) (hy : y ∈ Q)
    (hd : ∀ v ∈ B, (neighbors F B v).card ≤ p)
    (hcount : (exceptionsOn F B p).card ≤ (exceptionsOn F (insert x (B.erase y)) p).card) :
    ∃ R ∈ exceptionsOn F (insert x (B.erase y)) p, x ∈ R ∧
      (exceptionsOn F (insert x (B.erase y)) p).card = (exceptionsOn F B p).card := by
  classical
  let old := exceptionsOn F B p
  let new := exceptionsOn F (insert x (B.erase y)) p
  change old.card ≤ new.card at hcount
  have persists {T : Finset F.Vertex} (hT : T ∈ new) (hx : x ∉ T) : T ∈ old.erase Q := by
    obtain ⟨hC, hE⟩ := mem_exceptionsOn.mp hT
    have hs : T ⊆ B.erase y := fun v hv =>
      (Finset.mem_insert.mp (hC.sub hv)).resolve_left (fun he => hx (he ▸ hv))
    have hOld := ComponentOn.of_regular (hs.trans (Finset.erase_subset _ _)) hC.nonempty
      hC.connected hd hE.regular
    exact Finset.mem_erase.mpr ⟨fun he => Finset.notMem_erase _ _ (hs (he.symm ▸ hy)),
      mem_exceptionsOn.mpr ⟨hOld, hE⟩⟩
  have hOldCard : (old.erase Q).card + 1 = old.card := Finset.card_erase_add_one hQ
  obtain ⟨R, hR, hxR⟩ : ∃ R ∈ new, x ∈ R := by
    by_contra! hn
    have hsub : new ⊆ old.erase Q := fun T hT => persists hT (hn T hT)
    have := Finset.card_le_card hsub
    omega
  refine ⟨R, hR, hxR, le_antisymm ?_ hcount⟩
  have hsub : new.erase R ⊆ old.erase Q := by
    intro T hT
    obtain ⟨hne, hT⟩ := Finset.mem_erase.mp hT
    exact persists hT fun hxT =>
      hne ((mem_exceptionsOn.mp hT).1.eq_of_mem (mem_exceptionsOn.mp hR).1 hxT hxR)
  have hNewCard : (new.erase R).card + 1 = new.card := Finset.card_erase_add_one hR
  have := Finset.card_le_card hsub
  change new.card ≤ old.card
  omega

private theorem complete_component_of_copy {B : Finset F.Vertex}
    (hd : ∀ v ∈ B, (neighbors F B v).card ≤ p)
    (f : (completeGraph (Fin (p+1))).Copy (F.induced B).graph) :
    ∃ Q, ComponentOn F B Q ∧ IsCompleteGraph p (F.induced Q).graph :=
  ComponentOn.of_regular_copy (J := .clique (p+1)) hd
    (connected_top (V := Fin (p+1))) (clique_regular p) f

theorem biclique_component_of_copy {B : Finset F.Vertex} (hp : 0 < p)
    (hd : ∀ v ∈ B, (neighbors F B v).card ≤ p)
    (f : (completeBipartiteGraph (Fin p) (Fin p)).Copy (F.induced B).graph) :
    ∃ Q, ComponentOn F B Q ∧ IsCompleteBipartiteGraph p (F.induced Q).graph := by
  classical
  let J : FiniteGraph := ⟨Fin p ⊕ Fin p,inferInstance,
    completeBipartiteGraph (Fin p) (Fin p)⟩
  let a : Fin p := ⟨0,hp⟩
  have hc : J.graph.Connected := by
    let : Nonempty J.Vertex := ⟨Sum.inl a⟩
    constructor
    intro u v
    have hcross (i j : Fin p) : J.graph.Adj (.inl i) (.inr j) := by
      change (completeBipartiteGraph (Fin p) (Fin p)).Adj (.inl i) (.inr j)
      simp
    rcases u with u | u <;> rcases v with v | v
    · exact (hcross u a).reachable.trans (hcross v a).symm.reachable
    · exact (hcross u v).reachable
    · exact (hcross v u).symm.reachable
    · exact (hcross a u).symm.reachable.trans (hcross a v).reachable
  exact ComponentOn.of_regular_copy hd hc (completeBipartite_regular p) f

theorem clique_of_induced_complete {Q : Finset F.Vertex}
    (h : IsCompleteGraph p (F.induced Q).graph) : Q.card = p+1 ∧ Clique F Q := by
  obtain ⟨e⟩ := h
  have hc : Fintype.card Q = Fintype.card (Fin (p+1)) := Fintype.card_congr e.toEquiv
  refine ⟨by simpa using hc, ?_⟩
  intro x hx y hy hxy
  change (F.induced Q).graph.Adj ⟨x,hx⟩ ⟨y,hy⟩
  apply e.map_rel_iff.mp
  exact fun he => hxy (congrArg Subtype.val (e.injective he))

private theorem exception_good {φ : Almost F k s} (hm : Minimal k s F) (hp : 3 ≤ φ.b)
    (hn : (exceptionsOn F φ.B φ.b).Nonempty) :
    ∃ Q ∈ exceptionsOn F φ.B φ.b, ∀ y ∈ Q, (F.induced (φ.B.erase y)).Equitable φ.b := by
  classical
  by_cases hK : ∃ Q, ComponentOn F φ.B Q ∧ IsCompleteGraph φ.b (F.induced Q).graph
  · obtain ⟨Q,hC,hK⟩ := hK
    obtain ⟨hcard,hcl⟩ := clique_of_induced_complete hK
    exact ⟨Q,mem_exceptionsOn.mpr ⟨hC,Or.inl hK⟩,
      fun y hy => φ.good_clique_vertex hC.sub hC.closed hcard hcl hy⟩
  · obtain ⟨Q,hQ⟩ := hn
    obtain ⟨hC,h⟩ := mem_exceptionsOn.mp hQ
    have hQiso := (h.resolve_left (fun h => hK ⟨Q,hC,h⟩)).2
    refine ⟨Q,hQ,fun y hy => φ.good_biclique_vertex hm hp ?_ hC.sub hC.closed hQiso hy⟩
    exact fun ⟨f⟩ => hK (complete_component_of_copy (φ.residual_degree hm) f)

theorem exception_good_from_one {φ : Almost F k s} (hm : Minimal k s F)
    (hp : 3 ≤ φ.b) {Q : Finset F.Vertex} (hQ : Q ∈ exceptionsOn F φ.B φ.b)
    {y : F.Vertex} (hy : y ∈ Q) (hgood : (F.induced (φ.B.erase y)).Equitable φ.b) :
    ∀ z ∈ Q, (F.induced (φ.B.erase z)).Equitable φ.b := by
  obtain ⟨hC,hE⟩ := mem_exceptionsOn.mp hQ
  rcases hE with hK | ⟨ho,hB⟩
  · obtain ⟨hc,hcl⟩ := clique_of_induced_complete hK
    exact fun z hz => φ.good_clique_vertex hC.sub hC.closed hc hcl hz
  · have hcard := card_of_induced_biclique hB
    have hK : ¬ completeGraph (Fin (φ.b+1)) ⊑ (F.induced φ.B).graph := by
      rintro ⟨f⟩
      obtain ⟨R,hR,hE⟩ := complete_component_of_copy (φ.residual_degree hm) f
      obtain ⟨hc,hcl⟩ := clique_of_induced_complete hE
      have hyR := clique_meets_vacancy hR.sub hc hcl hgood
      have he := hC.eq_of_mem hR hy hyR
      rw [← he] at hc
      omega
    exact fun z hz => φ.good_biclique_vertex hm hp hK hC.sub hC.closed hB hz

private theorem good_of_no_exceptions {φ : Almost F k s} (hm : Minimal k s F) (hp : 3 ≤ φ.b)
    (hn : exceptionsOn F φ.B φ.b = ∅) : φ.GoodPartition := by
  apply φ.good_partition_of_exclusions hm hp
  · rintro ⟨f⟩
    obtain ⟨Q,hQ,hcl⟩ := complete_component_of_copy (φ.residual_degree hm) f
    exact Finset.notMem_empty Q (hn ▸ mem_exceptionsOn.mpr ⟨hQ,Or.inl hcl⟩)
  · intro ho
    rintro ⟨f⟩
    obtain ⟨Q,hQ,hB⟩ := biclique_component_of_copy (by omega) (φ.residual_degree hm) f
    exact Finset.notMem_empty Q (hn ▸ mem_exceptionsOn.mpr ⟨hQ,Or.inr ⟨ho,hB⟩⟩)

/-- Minimize the number of exceptional residual components among the
extremal almost colorings. If one remains, it has a usable vacancy. -/
theorem Almost.good_partition_or_exception (φ : Almost F k s)
    (hm : Minimal k s F) (hφ : φ.Extremal) (ha : 3 ≤ φ.a) (hb : 3 ≤ φ.b) :
    (∃ ψ : Almost F k s, ψ.Extremal ∧ 3 ≤ ψ.a ∧ 3 ≤ ψ.b ∧ ψ.GoodPartition) ∨
    ∃ (ψ : Almost F k s) (Q : Finset F.Vertex) (y : F.Vertex), ψ.Extremal ∧
      3 ≤ ψ.a ∧ 3 ≤ ψ.b ∧ Q ∈ exceptionsOn F ψ.B ψ.b ∧ y ∈ Q ∧
      (F.induced (ψ.B.erase y)).Equitable ψ.b ∧
      ∀ η : Almost F k s, η.Extremal →
        (exceptionsOn F ψ.B ψ.b).card ≤ (exceptionsOn F η.B η.b).card := by
  classical
  let M (n : ℕ) := ∃ ψ : Almost F k s, ψ.Extremal ∧ (exceptionsOn F ψ.B ψ.b).card = n
  have hM : ∃ n, M n := ⟨_,φ,hφ,rfl⟩
  obtain ⟨ψ,hψ,hmin⟩ := Nat.find_spec hM
  have haEq : ψ.a = φ.a := le_antisymm (hφ.1 ψ) (hψ.1 φ)
  have hbEq : ψ.b = φ.b := by rw [Almost.b,haEq]; rfl
  have hap : 3 ≤ ψ.a := haEq.symm ▸ ha
  have hbp : 3 ≤ ψ.b := hbEq.symm ▸ hb
  by_cases hne : (exceptionsOn F ψ.B ψ.b).Nonempty
  · obtain ⟨Q,hQ,hg⟩ := exception_good hm hbp hne
    obtain ⟨y,hy⟩ := (mem_exceptionsOn.mp hQ).1.nonempty
    exact Or.inr ⟨ψ,Q,y,hψ,hap,hbp,hQ,hy,hg y hy,
      fun η hη => hmin.trans_le (Nat.find_min' hM ⟨η,hη,rfl⟩)⟩
  · exact Or.inl ⟨ψ,hψ,hap,hbp,good_of_no_exceptions hm hbp (Finset.not_nonempty_iff_eq_empty.mp hne)⟩

end
end ChenLihWu.Certificate
