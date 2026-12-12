module

public import Certificate.ParityColoring

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

/-- The partial coloring and chosen routes at the start of the parity argument. -/
structure BicliqueParity (F : FiniteGraph) (k s : ℕ) where
  color : ClassPartition F k
  L : Finset F.Vertex
  R : Finset F.Vertex
  disjoint : Disjoint L R
  independentL : Independent F L
  independentR : Independent F R
  complete : ∀ x ∈ L, ∀ y ∈ R, F.graph.Adj x y
  used : color.used = Finset.univ \ (L ∪ R)
  tiny : Finset (Fin k)
  left_card : L.card = tiny.card
  right_card : R.card = tiny.card
  tiny_odd : Odd tiny.card
  tiny_ge : 3 ≤ tiny.card
  exterior : (Finset.univ \ tiny).Nonempty
  sizes : ∀ c, (color.cls c).card + (if c ∈ tiny then 2 else 0) = s
  tiny_misses : ∀ c ∈ tiny, ∀ x ∈ L ∪ R, ∀ y ∈ color.cls c, ¬ F.graph.Adj x y
  distinguished : Fin k
  distinguished_mem : distinguished ∈ tiny
  next : Fin k → Fin k
  witness : Fin k → F.Vertex
  rank : Fin k → ℕ
  witness_mem : ∀ c ∉ tiny, witness c ∈ color.cls c
  next_ne : ∀ c ∉ tiny, next c ≠ c
  next_distinguished : ∀ c ∉ tiny, next c ≠ distinguished
  decreases : ∀ c ∉ tiny, next c ∉ tiny → rank (next c) < rank c
  misses_target : ∀ c ∉ tiny, ∀ z ∈ color.cls (next c),
    (next c ∈ tiny ∨ z ≠ witness (next c)) → ¬ F.graph.Adj (witness c) z
  tiny_target_misses : ∀ c ∉ tiny, next c ∈ tiny →
    (∃ x ∈ L, ¬ F.graph.Adj (witness c) x) ∧ (∃ x ∈ R, ¬ F.graph.Adj (witness c) x)

namespace BicliqueParity

variable {F : FiniteGraph} {k s : ℕ} (D : BicliqueParity F k s)

def uncolored : Finset F.Vertex := D.L ∪ D.R

def openClass (c : Fin k) : Finset F.Vertex :=
  if c ∈ D.tiny then D.color.cls c else (D.color.cls c).erase (D.witness c)

theorem size_positive (D : BicliqueParity F k s) : 0 < s := by
  have h := D.sizes D.distinguished
  rw [ite_eq_left D.distinguished_mem] at h
  omega

/-- Replacing the witness of a full class by a vertex from another class
preserves its size. -/
private theorem card_insert_openClass {c d : Fin k} {v : F.Vertex}
    (hcd : c ≠ d) (hd : d ∉ D.tiny) (hv : v ∈ D.color.cls c) :
    (insert v (D.openClass d)).card = (D.color.cls d).card := by
  have hnot : v ∉ D.color.cls d := fun h => Finset.disjoint_left.mp (D.color.disjoint hcd) hv h
  rw [openClass, ite_eq_right hd, Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_of_mem_erase h))]
  exact Finset.card_erase_add_one (D.witness_mem d hd)

/-- The effect of following the chosen route from one exterior class. -/
structure Exposure (c : Fin k) where
  color : ClassPartition F k
  used : color.used = D.color.used
  source : color.cls c = D.openClass c
  leaf : Fin k
  leaf_mem : leaf ∈ D.tiny
  leaf_ne : leaf ≠ D.distinguished
  leafSource : Fin k
  leafSource_full : leafSource ∉ D.tiny
  leaf_eq : D.next leafSource = leaf
  leaf_class : color.cls leaf = insert (D.witness leafSource) (D.color.cls leaf)
  sizes : ∀ d, d ≠ c → d ≠ leaf → (color.cls d).card = (D.color.cls d).card
  fixed_tiny : ∀ d ∈ D.tiny, d ≠ leaf → color.cls d = D.color.cls d
  fixed_high : ∀ d, d ≠ c → d ∉ D.tiny → D.rank c ≤ D.rank d → color.cls d = D.color.cls d

theorem expose (c : Fin k) (hc : c ∉ D.tiny) : Nonempty (D.Exposure c) := by
  classical
  suffices h : ∀ n (c : Fin k), D.rank c = n → c ∉ D.tiny → Nonempty (D.Exposure c) from
    h _ c rfl hc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c hcn hc
    let d := D.next c
    have hdc : d ≠ c := D.next_ne c hc
    let v := D.witness c
    have hv : v ∈ D.color.cls c := D.witness_mem c hc
    have hopen : D.openClass c = (D.color.cls c).erase v := ite_eq_right hc
    by_cases hd : d ∈ D.tiny
    · obtain ⟨Q,hQ,hcQ,hdQ,hfix⟩ := D.color.move_vertex hdc.symm hv
        (fun z hz => D.misses_target c hc z hz (Or.inl hd))
      exact ⟨⟨Q,hQ,hcQ.trans hopen.symm,d,hd,D.next_distinguished c hc,c,hc,rfl,hdQ,
        fun a hac had => congrArg Finset.card (hfix a hac had),
        fun a ha had => hfix a (fun he => hc (he ▸ ha)) had,
        fun a hac ha _ => hfix a hac (fun he => ha (he.symm ▸ hd))⟩⟩
    · have hdlt : D.rank d < n := hcn ▸ D.decreases c hc hd
      obtain ⟨E⟩ := ih _ hdlt d rfl hd
      have hcd : E.color.cls c = D.color.cls c := E.fixed_high c hdc.symm hc (by omega)
      have hm : ∀ z ∈ E.color.cls d, ¬ F.graph.Adj v z := by
        rw [E.source,openClass,ite_eq_right hd]
        exact fun z hz => D.misses_target c hc z (Finset.mem_of_mem_erase hz)
          (Or.inr (Finset.mem_erase.mp hz).1)
      obtain ⟨Q,hQ,hcQ,hdQ,hfix⟩ := E.color.move_vertex hdc.symm (hcd.symm ▸ hv) hm
      have hleafc : E.leaf ≠ c := fun he => hc (he ▸ E.leaf_mem)
      have hleafd : E.leaf ≠ d := fun he => hd (he ▸ E.leaf_mem)
      refine ⟨⟨Q,hQ.trans E.used,?_,E.leaf,E.leaf_mem,E.leaf_ne,E.leafSource,E.leafSource_full,
        E.leaf_eq,(hfix _ hleafc hleafd).trans E.leaf_class,?_,?_,?_⟩⟩
      · rw [hcQ,hcd,hopen]
      · intro a hac hal
        by_cases he : a = d
        · subst a
          rw [hdQ, E.source, D.card_insert_openClass hdc.symm hd hv]
        · rw [hfix a hac he,E.sizes a he hal]
      · intro a ha hal
        exact (hfix a (fun he => hc (he ▸ ha)) (fun he => hd (he ▸ ha))).trans
          (E.fixed_tiny a ha hal)
      · intro a hac ha hra
        have had : a ≠ d := fun he => by rw [he] at hra; omega
        exact (hfix a hac had).trans (E.fixed_high a had ha (by omega))

/-- A second move restores an exposed full class, or goes directly into a
tiny one. The first source is a tiny class or a maximum-rank full class. -/
structure Relocation (c d : Fin k) (v : F.Vertex) where
  color : ClassPartition F k
  used : color.used = D.color.used
  source : color.cls c = (D.color.cls c).erase v
  leaf : Fin k
  leaf_mem : leaf ∈ D.tiny
  leaf_ne : leaf ≠ c
  leaf_not_distinguished : leaf ≠ D.distinguished
  payload : F.Vertex
  payload_from : (payload = v ∧ d ∈ D.tiny) ∨ ∃ e ∉ D.tiny, payload = D.witness e
  leaf_cls : color.cls leaf = insert payload (D.color.cls leaf)
  sizes : ∀ a, a ≠ c → a ≠ leaf → (color.cls a).card = (D.color.cls a).card
  fixed_tiny : ∀ a ∈ D.tiny, a ≠ c → a ≠ leaf → color.cls a = D.color.cls a

/-- Following an exposed route relocates the witness of its first class. -/
private def Exposure.toRelocation {D : BicliqueParity F k s} {c : Fin k}
    (E : D.Exposure c) (hc : c ∉ D.tiny) : D.Relocation c (D.next c) (D.witness c) where
  color := E.color
  used := E.used
  source := E.source.trans (ite_eq_right hc)
  leaf := E.leaf
  leaf_mem := E.leaf_mem
  leaf_ne := fun h => hc (h ▸ E.leaf_mem)
  leaf_not_distinguished := E.leaf_ne
  payload := D.witness E.leafSource
  payload_from := Or.inr ⟨E.leafSource, E.leafSource_full, rfl⟩
  leaf_cls := E.leaf_class
  sizes := E.sizes
  fixed_tiny := fun a ha _ => E.fixed_tiny a ha

/-- The leaf was short by two and receives one new vertex. -/
theorem Relocation.leaf_size {D : BicliqueParity F k s} {c d : Fin k} {v : F.Vertex}
    (E : D.Relocation c d v) (hv : v ∈ D.color.cls c) : (E.color.cls E.leaf).card + 1 = s := by
  have hnot : E.payload ∉ D.color.cls E.leaf := by
    rcases E.payload_from with ⟨he, _⟩ | ⟨a, ha, he⟩ <;> rw [he]
    · exact fun h => Finset.disjoint_left.mp (D.color.disjoint E.leaf_ne.symm) hv h
    · have hne : a ≠ E.leaf := fun h => ha (h.symm ▸ E.leaf_mem)
      exact fun h => Finset.disjoint_left.mp (D.color.disjoint hne) (D.witness_mem a ha) h
  rw [E.leaf_cls, Finset.card_insert_of_notMem hnot]
  have h := D.sizes E.leaf
  rw [ite_eq_left E.leaf_mem] at h
  omega

/-- Fill the source with a biclique vertex and the leaf with a vertex on
the opposite shore. All remaining tiny classes can then be filled in pairs. -/
private theorem Relocation.complete {D : BicliqueParity F k s} {c d : Fin k} {v y : F.Vertex}
    (E : D.Relocation c d v) (hc : c ∉ D.tiny) (hv : v ∈ D.color.cls c)
    (hyc : ∀ z ∈ E.color.cls c, ¬ F.graph.Adj y z)
    (hside : (y ∈ D.L ∧ ∃ z ∈ D.R, ¬ F.graph.Adj E.payload z) ∨
      (y ∈ D.R ∧ ∃ z ∈ D.L, ¬ F.graph.Adj E.payload z)) : F.Equitable k := by
  classical
  let I := D.tiny.erase E.leaf
  have hI : I.card = D.tiny.card - 1 := Finset.card_erase_of_mem E.leaf_mem
  have hp : 0 < (D.color.cls c).card := Finset.card_pos.mpr ⟨v, hv⟩
  have hfinish (L R : Finset F.Vertex) (hh : L ∪ R = D.uncolored)
      (hL : L.card = D.tiny.card) (hR : R.card = D.tiny.card)
      (hd : Disjoint L R) (hiL : Independent F L) (hiR : Independent F R)
      (hyL : y ∈ L) {z : F.Vertex} (hz : z ∈ R) (hzW : ¬ F.graph.Adj E.payload z) : F.Equitable k := by
    have hU : E.color.used = Finset.univ \ (L ∪ R) := by
      rw [hh]
      exact E.used.trans D.used
    obtain ⟨Q, hQ, _, hQc, hfix⟩ := E.color.add_from_shore L R {y} c
      (Finset.singleton_subset_iff.mpr hyL) hiL hd hU (fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hyc)
    have hL' : (L \ {y}).card = D.tiny.card - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hyL), hL, Finset.card_singleton]
    refine Q.finish_small (s := s) _ D.tiny_odd (L \ {y}) R I E.leaf hQ
      (hd.mono_left Finset.sdiff_subset)
      (hiL.mono Finset.sdiff_subset) hiR
      hL' hR hI (Finset.notMem_erase _ _) ?_ ?_ hz ?_
    · intro a
      by_cases hac : a = c
      · subst a
        rw [hQc, E.source, Finset.card_singleton, Finset.card_erase_of_mem hv, ite_eq_right E.leaf_ne.symm,
          ite_eq_right (fun h => hc (Finset.mem_of_mem_erase h))]
        have h := D.sizes c
        rw [ite_eq_right hc] at h
        omega
      by_cases ha : a = E.leaf
      · subst a
        rw [hfix _ hac, ite_eq_left rfl]
        exact E.leaf_size hv
      · rw [hfix a hac, E.sizes a hac ha, ite_eq_right ha]
        simpa [I, ha] using D.sizes a
    · intro a ha x hx b hb
      obtain ⟨hne, haT⟩ := Finset.mem_erase.mp ha
      have hac : a ≠ c := fun he => hc (he ▸ haT)
      rw [hfix a hac, E.fixed_tiny a haT hac hne] at hb
      have hxW : x ∈ D.uncolored := hh ▸ (Finset.union_subset_union Finset.sdiff_subset
        (Finset.Subset.refl _) hx)
      exact D.tiny_misses a haT x hxW b hb
    · intro b hb
      rw [hfix _ E.leaf_ne, E.leaf_cls] at hb
      rcases Finset.mem_insert.mp hb with he | hb
      · exact fun h => hzW (he ▸ h.symm)
      · have hzU : z ∈ D.uncolored := hh ▸ Finset.mem_union_right _ hz
        exact D.tiny_misses _ E.leaf_mem z hzU b hb
  rcases hside with ⟨hyL, z, hz, hno⟩ | ⟨hyR, z, hz, hno⟩
  · exact hfinish D.L D.R rfl D.left_card D.right_card D.disjoint D.independentL D.independentR hyL hz hno
  · exact hfinish D.R D.L (Finset.union_comm _ _) D.right_card D.left_card D.disjoint.symm
      D.independentR D.independentL hyR hz hno

theorem uncolored_sees_open (hm : Minimal k s F) {c : Fin k} (hc : c ∉ D.tiny)
    {y : F.Vertex} (hy : y ∈ D.uncolored) : ∃ z ∈ D.openClass c, F.graph.Adj y z := by
  by_contra! h
  obtain ⟨E⟩ := D.expose c hc
  have hleaf : D.next E.leafSource ∈ D.tiny := E.leaf_eq.symm ▸ E.leaf_mem
  obtain ⟨hL, hR⟩ := D.tiny_target_misses E.leafSource E.leafSource_full hleaf
  apply hm.bad
  apply (E.toRelocation hc).complete hc (D.witness_mem c hc) (y := y)
  · show ∀ z ∈ E.color.cls c, ¬ F.graph.Adj y z
    rwa [E.source]
  · rcases Finset.mem_union.mp hy with hyL | hyR
    · exact Or.inl ⟨hyL, hR⟩
    · exact Or.inr ⟨hyR, hL⟩

/-- Every biclique vertex has a unique neighbor in each full class, and
the chosen witnesses are outside these neighborhoods. -/
theorem uncolored_solo (hm : Minimal k s F) {y : F.Vertex} (hy : y ∈ D.uncolored) :
    ∀ c ∉ D.tiny, ∃ z ∈ D.openClass c, neighbors F (D.color.cls c) y = {z} := by
  classical
  let I := Finset.univ \ D.tiny
  have hsee (c : I) := D.uncolored_sees_open hm (Finset.mem_sdiff.mp c.property).2 hy
  choose f hf hfy using hsee
  have hfC (c : I) : f c ∈ D.color.cls c.val := by
    have h := hf c
    rw [openClass,ite_eq_right (Finset.mem_sdiff.mp c.property).2] at h
    exact Finset.mem_of_mem_erase h
  have hfi : Function.Injective f := by
    intro c d he
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (D.color.disjoint hne) (hfC c) (he.symm ▸ hfC d)
  let X := I.attach.image f
  have hXc : X.card = I.card := by simp [X,Finset.card_image_of_injective _ hfi]
  have hX : X ⊆ D.color.used := by
    intro v hv
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hv
    exact D.color.cls_sub_used c.val (hfC c)
  obtain ⟨Y,hY,hYc,hyY⟩ : ∃ Y ⊆ D.uncolored, Y.card = D.tiny.card ∧
      ∀ v ∈ Y, F.graph.Adj y v := by
    rcases Finset.mem_union.mp hy with hyL | hyR
    · exact ⟨D.R,Finset.subset_union_right,D.right_card,D.complete y hyL⟩
    · exact ⟨D.L,Finset.subset_union_left,D.left_card,fun v hv => (D.complete v hv y hyR).symm⟩
  have hdis : Disjoint X Y := Finset.disjoint_left.mpr fun v hx hv =>
    (Finset.mem_sdiff.mp (D.used ▸ hX hx)).2 (hY hv)
  have hsub : X ∪ Y ⊆ neighbors F Finset.univ y := by
    intro v hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hv with hx | hy
    · obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
      exact hfy c
    · exact hyY v hy
  have hN : neighbors F Finset.univ y = X ∪ Y := by
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_union_of_disjoint hdis,hXc,hYc]
    have hsum : I.card + D.tiny.card = k :=
      (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D.tiny)).trans (by simp)
    rw [hsum]
    exact hm.admissible.degree_bound y
  intro c hc
  let a : I := ⟨c,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hc⟩⟩
  refine ⟨f a,hf a,?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨hvC,ha⟩ := Finset.mem_filter.mp hv
    have hvN : v ∈ neighbors F Finset.univ y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
    rcases Finset.mem_union.mp (hN ▸ hvN) with hvX | hvY
    · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hvX
      have he : b = a := Subtype.ext (by
        by_contra h
        exact Finset.disjoint_left.mp (D.color.disjoint h) (hfC b) hvC)
      exact Finset.mem_singleton.mpr (congrArg f he)
    · exact ((Finset.mem_sdiff.mp (D.used ▸ D.color.cls_sub_used c hvC)).2 (hY hvY)).elim
  · intro hv
    rw [Finset.mem_singleton.mp hv]
    exact Finset.mem_filter.mpr ⟨hfC a,hfy a⟩

theorem witness_misses (hm : Minimal k s F) {c : Fin k} (hc : c ∉ D.tiny)
    {y : F.Vertex} (hy : y ∈ D.uncolored) : ¬ F.graph.Adj (D.witness c) y := by
  obtain ⟨v,hv,hN⟩ := D.uncolored_solo hm hy c hc
  intro h
  have hw : D.witness c ∈ neighbors F (D.color.cls c) y :=
    Finset.mem_filter.mpr ⟨D.witness_mem c hc,h.symm⟩
  rw [openClass,ite_eq_right hc] at hv
  exact (Finset.mem_erase.mp hv).1 (Finset.mem_singleton.mp (hN ▸ hw)).symm

theorem relocate {c d : Fin k} {v : F.Vertex} (hv : v ∈ D.color.cls c)
    (hc : c = D.distinguished ∨ (c ∉ D.tiny ∧ ∀ a ∉ D.tiny, D.rank a ≤ D.rank c))
    (hcd : c ≠ d) (hd₀ : d ≠ D.distinguished)
    (hmiss : ∀ z ∈ D.openClass d, ¬ F.graph.Adj v z) : Nonempty (D.Relocation c d v) := by
  classical
  by_cases hd : d ∈ D.tiny
  · rw [openClass,ite_eq_left hd] at hmiss
    obtain ⟨Q,hQ,hQc,hQd,hfix⟩ := D.color.move_vertex hcd hv hmiss
    exact ⟨⟨Q,hQ,hQc,d,hd,hcd.symm,hd₀,v,Or.inl ⟨rfl,hd⟩,hQd,
      fun a hac had => congrArg Finset.card (hfix a hac had),fun a _ => hfix a⟩⟩
  · obtain ⟨E⟩ := D.expose d hd
    have hlc : E.leaf ≠ c := by
      rcases hc with hc | ⟨hc,_⟩
      · exact fun h => E.leaf_ne (h.trans hc)
      · exact fun h => hc (h ▸ E.leaf_mem)
    have hEc : E.color.cls c = D.color.cls c := by
      rcases hc with rfl | ⟨hc,hr⟩
      · exact E.fixed_tiny _ D.distinguished_mem hlc.symm
      · exact E.fixed_high c hcd hc (hr d hd)
    obtain ⟨Q,hQ,hQc,hQd,hfix⟩ := E.color.move_vertex hcd (hEc.symm ▸ hv)
      (fun z hz => hmiss z (E.source ▸ hz))
    refine ⟨⟨Q,hQ.trans E.used,by rw [hQc,hEc],E.leaf,E.leaf_mem,hlc,E.leaf_ne,D.witness E.leafSource,
      Or.inr ⟨E.leafSource,E.leafSource_full,rfl⟩,?_,?_,?_⟩⟩
    · exact (hfix _ hlc (fun h => hd (h ▸ E.leaf_mem))).trans E.leaf_class
    · intro a hac hal
      by_cases he : a = d
      · subst a
        rw [hQd, E.source, D.card_insert_openClass hcd hd hv]
      · rw [hfix a hac he,E.sizes a he hal]
    · intro a ha hac hal
      exact (hfix a hac (fun h => hd (h ▸ ha))).trans (E.fixed_tiny a ha hal)

theorem distinguished_sees (hm : Minimal k s F) {v : F.Vertex}
    (hv : v ∈ D.color.cls D.distinguished) {d : Fin k} (hd : d ≠ D.distinguished) :
    ∃ z ∈ D.openClass d, F.graph.Adj v z := by
  classical
  by_contra! h
  obtain ⟨E⟩ := D.relocate hv (Or.inl rfl) hd.symm hd h
  let i := D.distinguished
  let j := E.leaf
  let I := (D.tiny.erase i).erase j
  have hI : I.card = D.tiny.card - 2 := by
    change ((D.tiny.erase i).erase j).card = _
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨E.leaf_ne,E.leaf_mem⟩),
      Finset.card_erase_of_mem D.distinguished_mem]
    omega
  have hei : i ∉ I := fun h => (Finset.notMem_erase _ _) (Finset.mem_of_mem_erase h)
  have hej : j ∉ I := Finset.notMem_erase _ _
  have hp : 0 < (D.color.cls i).card := Finset.card_pos.mpr ⟨v,hv⟩
  have hs (a : Fin k) : (E.color.cls a).card +
      (if a = i then 3 else if a = j then 1 else if a ∈ I then 2 else 0) = s := by
    by_cases hai : a = i
    · subst a
      rw [E.source,Finset.card_erase_of_mem hv,ite_eq_left rfl]
      have h := D.sizes D.distinguished
      rw [ite_eq_left D.distinguished_mem] at h
      change 0 < (D.color.cls D.distinguished).card at hp
      omega
    by_cases haj : a = j
    · subst a
      rw [ite_eq_right hai, ite_eq_left rfl]
      exact E.leaf_size hv
    · rw [E.sizes a hai haj,ite_eq_right hai,ite_eq_right haj]
      simpa [I,hai,haj] using D.sizes a
  apply hm.bad
  refine E.color.finish_short (s := s) _ D.tiny_odd D.tiny_ge D.L D.R I i j E.leaf_ne.symm
    (E.used.trans D.used) D.disjoint D.independentL D.independentR D.left_card D.right_card hI hei hej hs ?_
  intro a ha x hx z hz
  rcases ha with rfl | rfl | ha
  · exact D.tiny_misses i D.distinguished_mem x hx z (Finset.mem_of_mem_erase (E.source ▸ hz))
  · rcases Finset.mem_insert.mp (E.leaf_cls ▸ hz) with he | he
    · rw [he]
      rcases E.payload_from with ⟨he,_⟩ | ⟨a,ha,he⟩
      · exact he.symm ▸ D.tiny_misses i D.distinguished_mem x hx v hv
      · exact he.symm ▸ fun h => D.witness_misses hm ha hx h.symm
    · exact D.tiny_misses j E.leaf_mem x hx z he
  · have ha' := Finset.mem_erase.mp ha
    have hai := (Finset.mem_erase.mp ha'.2).1
    have ht := Finset.mem_of_mem_erase ha'.2
    exact D.tiny_misses a ht x hx z (E.fixed_tiny a ht hai ha'.1 ▸ hz)

/-- The two small classes in the relocation give (A2) whenever the moved
payload misses a vertex across from a neighbor of the source vertex. -/
theorem relocation_forbidden (hm : Minimal k s F) {c d : Fin k} (hc : c ∉ D.tiny)
    {v y : F.Vertex} (hv : v ∈ D.color.cls c) (E : D.Relocation c d v) (hyv : F.graph.Adj y v)
    (hside : (y ∈ D.L ∧ ∃ z ∈ D.R, ¬ F.graph.Adj E.payload z) ∨
      (y ∈ D.R ∧ ∃ z ∈ D.L, ¬ F.graph.Adj E.payload z)) : False := by
  classical
  have hy : y ∈ D.uncolored := hside.elim (fun h => Finset.mem_union_left _ h.1)
    (fun h => Finset.mem_union_right _ h.1)
  obtain ⟨z,_,hz⟩ := D.uncolored_solo hm hy c hc
  have hvN : v ∈ neighbors F (D.color.cls c) y := Finset.mem_filter.mpr ⟨hv,hyv⟩
  have he : z = v := (Finset.mem_singleton.mp (hz ▸ hvN)).symm
  have hyc : ∀ x ∈ E.color.cls c, ¬ F.graph.Adj y x := by
    intro x hx ha
    rw [E.source] at hx
    have hxN : x ∈ neighbors F (D.color.cls c) y := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hx,ha⟩
    exact (Finset.mem_erase.mp hx).1 ((Finset.mem_singleton.mp (hz ▸ hxN)).trans he)
  exact hm.bad (E.complete hc hv hyc hside)

end BicliqueParity

end
end ChenLihWu.Certificate
