module

public import Certificate.AccessLowerBound

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open Relation
open scoped BigOperators

variable {F : FiniteGraph} {k s : ℕ} {φ : Almost F k s}

/-- With two accessible colors, the unique full one has a direct arc to
the small class. -/
structure AccessiblePair (φ : Almost F k s) where
  full : Fin k
  distinct : full ≠ φ.small
  labels : φ.accessible = {full, φ.small}

namespace AccessiblePair

theorem exists_of_card (ha : φ.a = 2) : Nonempty (AccessiblePair φ) := by
  obtain ⟨c,d,hne,hcd⟩ := Finset.card_eq_two.mp ha
  have hs := φ.small_accessible
  rw [hcd] at hs
  rcases Finset.mem_insert.mp hs with hs | hs
  · subst c
    exact ⟨⟨d,hne.symm,hcd.trans (Finset.pair_comm _ _)⟩⟩
  · have hs' := Finset.mem_singleton.mp hs
    subst d
    exact ⟨⟨c,hne,hcd⟩⟩

variable (P : AccessiblePair φ)

include P in
theorem a_eq : φ.a = 2 := by simp [Almost.a,P.labels,P.distinct]

theorem full_accessible : P.full ∈ φ.accessible := by simp [P.labels]

theorem A_eq : φ.A = φ.cls φ.small ∪ φ.cls P.full := by
  ext v
  simp only [Almost.A,Finset.mem_filter,Finset.mem_univ,true_and,P.labels,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_union,Almost.cls,fiber]
  constructor
  · rintro ⟨d,hd,h⟩
    rcases hd with rfl | rfl
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact ⟨φ.small,Or.inr rfl,h⟩
    · exact ⟨P.full,Or.inl rfl,h⟩

theorem terminal : φ.Terminal P.full := by
  refine ⟨P.full_accessible,P.distinct,?_⟩
  intro d hd hn
  rw [P.labels] at hd
  have hs : d = φ.small := Finset.mem_singleton.mp ((Finset.mem_insert.mp hd).resolve_left hn)
  subst d
  exact .refl

theorem arc : φ.Arc P.full φ.small := by
  obtain ⟨d,hn,ha,hp⟩ := Directed.first_avoiding_source φ.Arc
    ((Finset.mem_filter.mp P.full_accessible).2) P.distinct
  have hd : d ∈ φ.accessible := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ReflTransGen.mono (fun _ _ h => h.2.2) _ _ hp⟩
  rw [P.labels] at hd
  have h := Finset.mem_singleton.mp ((Finset.mem_insert.mp hd).resolve_left hn)
  exact h ▸ ha

theorem moved_accessible (hmax : ∀ ψ : Almost F k s, ψ.a ≤ 2)
    {x : F.Vertex} (hx : x ∈ φ.cls P.full)
    (hm : ∀ v ∈ φ.cls φ.small, ¬ F.graph.Adj x v) :
    (φ.move P.full x P.distinct hx hm).accessible = φ.accessible := by
  let ψ := φ.move P.full x P.distinct hx hm
  have hcls : ψ.cls ψ.small = (φ.cls P.full).erase x := by
    change (φ.move P.full x P.distinct hx hm).cls P.full = _
    rw [φ.move_cls P.full x P.distinct hx hm P.full, ite_eq_left rfl]
  have hxψ : x ∈ ψ.cls φ.small := by
    change x ∈ (φ.move P.full x P.distinct hx hm).cls φ.small
    rw [φ.move_cls P.full x P.distinct hx hm,ite_eq_right P.distinct.symm,ite_eq_left rfl]
    exact Finset.mem_insert_self _ _
  have hs : φ.small ∈ ψ.accessible :=
    ψ.source_accessible φ.small x P.distinct.symm hxψ (fun y hy =>
      φ.cls_independent _ x hx y (Finset.mem_of_mem_erase (hcls ▸ hy)))
  have hsub : φ.accessible ⊆ ψ.accessible := by
    rw [P.labels]
    exact Finset.insert_subset ψ.small_accessible (Finset.singleton_subset_iff.mpr hs)
  exact (Finset.eq_of_subset_of_card_le hsub ((hmax ψ).trans_eq P.a_eq.symm)).symm

/-- The full class cannot contain a movable solo owner, even if the
solo neighbor itself cannot be used as a vacancy. -/
theorem solo_owner_sees_small (hm : Minimal k s F)
    (hmax : ∀ ψ : Almost F k s, ψ.a ≤ 2) {x y : F.Vertex} (hx : x ∈ φ.cls P.full)
    (hy : y ∈ φ.soloNeighbors P.full x) : ∃ z ∈ φ.cls φ.small, F.graph.Adj x z := by
  by_contra! hn
  let ψ := φ.move P.full x P.distinct hx hn
  have hacc := P.moved_accessible hmax hx hn
  have hA := φ.move_A P.full x P.distinct hx hn hacc
  have hB : ψ.B = φ.B := by rw [Almost.B,hA]; rfl
  have hcl : ψ.cls ψ.small = (φ.cls P.full).erase x := by
    change (φ.move P.full x P.distinct hx hn).cls P.full = _
    rw [φ.move_cls P.full x P.distinct hx hn P.full,ite_eq_left rfl]
  have hy' : y ∈ ψ.B := hB.symm ▸ (solo_neighbor_iff.mp hy).1
  obtain ⟨z,hz,h⟩ := ψ.residual_sees hm y hy' ψ.small ψ.small_accessible
  rw [hcl] at hz
  have he := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hz,h⟩
  exact (Finset.mem_erase.mp hz).1
    (Finset.mem_singleton.mp ((solo_neighbor_iff.mp hy).2 ▸ he))

theorem good_solo_adjacent (hm : Minimal k s F)
    (hmax : ∀ ψ : Almost F k s, ψ.a ≤ 2) {x y z : F.Vertex}
    (hx : x ∈ φ.cls P.full)
    (hy : y ∈ φ.soloNeighbors P.full x) (hz : z ∈ φ.soloNeighbors P.full x) (hyz : y ≠ z)
    (hgood : (F.induced (φ.B.erase y)).Equitable φ.b) : F.graph.Adj y z := by
  classical
  obtain ⟨hyB,hyN⟩ := solo_neighbor_iff.mp hy
  obtain ⟨hzB,hzN⟩ := solo_neighbor_iff.mp hz
  obtain ⟨ψ,hu,hacc,hA,hs,he⟩ := φ.recolor_residual_keeping_classes
    (fun ψ => (hmax ψ).trans_eq P.a_eq.symm) y hyB hgood
  have hB : ψ.B = φ.B := by rw [Almost.B,hA]; rfl
  have hcls : ψ.cls P.full = φ.cls P.full := he _ P.full_accessible
  let P' : AccessiblePair ψ := ⟨P.full,fun h => P.distinct (h.trans hs),hacc.trans (by rw [P.labels,hs])⟩
  have hun (v : F.Vertex) (hv : v ∈ ψ.cls P.full) (ha : F.graph.Adj ψ.uncolored v) : v = x :=
    Finset.mem_singleton.mp (hyN ▸ Finset.mem_filter.mpr ⟨hcls ▸ hv,hu ▸ ha⟩)
  obtain ⟨θ,_,hθ,_,hC,_,hBθ,_⟩ :=
    ψ.exchange_terminal_solo hm (fun θ => (hmax θ).trans_eq P'.a_eq.symm)
      P.full P'.terminal x (hcls.symm ▸ hx) hun
  have hzθ : z ∈ θ.B := by
    rw [hBθ,hu,hB]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyz.symm,hzB⟩)
  obtain ⟨v,hv,h⟩ := θ.residual_sees hm z hzθ P.full ((hθ.trans hacc).symm ▸ P.full_accessible)
  rw [hC,hu,hcls] at hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact h.symm
  · exact ((Finset.mem_erase.mp hv).1
      (Finset.mem_singleton.mp (hzN ▸ Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hv,h⟩))).elim

theorem residual_class_sub (i : Fin k) (hi : i ≠ φ.small) (hf : i ≠ P.full) :
    φ.cls i ⊆ φ.B.erase φ.uncolored := by
  intro v hv
  have hc : φ.color v = some i := by simpa [Almost.cls,fiber] using hv
  refine Finset.mem_erase.mpr ⟨?_,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩⟩
  · intro h
    rw [(φ.uncolored_iff v).mpr h] at hc
    cases hc
  ·
    intro ha
    obtain ⟨j,hj,hvc⟩ := (Finset.mem_filter.mp ha).2
    have he := Option.some.inj (hc.symm.trans hvc)
    subst j
    simp [P.labels,hi,hf] at hj

theorem remaining_classes (v : F.Vertex) (hv : v ∈ φ.B.erase φ.uncolored) :
    ∃ i : Fin k, i ≠ φ.small ∧ i ≠ P.full ∧ v ∈ φ.cls i := by
  let i := φ.totalColor v
  have hc : v ∈ φ.cls i := by
    simpa [Almost.cls,fiber,i] using φ.color_eq_some_total (Finset.mem_erase.mp hv).1
  have hi (d : Fin k) (hd : d ∈ φ.accessible) : i ≠ d := fun h =>
    (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hv)).2 (φ.cls_sub_A d hd (h ▸ hc))
  exact ⟨i,hi _ φ.small_accessible,hi _ P.full_accessible,hc⟩

theorem mem_B_iff (v : F.Vertex) : v ∈ φ.B ↔ v ∉ φ.cls φ.small ∧ v ∉ φ.cls P.full := by
  simp [Almost.B,P.A_eq]

theorem disjoint_classes : Disjoint (φ.cls φ.small) (φ.cls P.full) :=
  Finset.disjoint_left.mpr fun _ hs hf => P.distinct (φ.classes_eq_of_mem hf hs)

theorem full_card : (φ.cls P.full).card = s := by
  simpa [Almost.cls,P.distinct] using φ.sizes P.full

include P in
/-- The size-preserving repair covers every vertex except its vacancy, so the
two new classes and the colored residual set are automatically disjoint. -/
private theorem disjoint_of_repartition_cover {X Y : Finset F.Vertex} {w : F.Vertex}
    (hcX : X.card = s - 1) (hcY : Y.card = s)
    (hcover : X ∪ Y ∪ φ.B.erase φ.uncolored = Finset.univ.erase w) :
    Disjoint X Y ∧ Disjoint (X ∪ Y) (φ.B.erase φ.uncolored) := by
  let R := φ.B.erase φ.uncolored
  change Disjoint X Y ∧ Disjoint (X ∪ Y) R
  have hA : φ.A.card = X.card + Y.card := by
    rw [P.A_eq, Finset.card_union_of_disjoint P.disjoint_classes, P.full_card, hcX, hcY]
    simp [Almost.cls, φ.sizes]
  have horder : φ.B.card + φ.A.card = (Finset.univ : Finset F.Vertex).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ φ.A)
  have hsize : (X ∪ Y ∪ R).card = X.card + Y.card + R.card := by
    rw [show X ∪ Y ∪ R = Finset.univ.erase w from hcover]
    have hR : R.card + 1 = φ.B.card := Finset.card_erase_add_one φ.uncolored_mem_B
    have hw := Finset.card_erase_add_one (Finset.mem_univ w)
    omega
  have hXY := Finset.card_union_le X Y
  have hXYR := Finset.card_union_le (X ∪ Y) R
  exact ⟨Finset.card_union_eq_card_add_card.mp (by omega),
    Finset.card_union_eq_card_add_card.mp (by omega)⟩

/-- A new partition of the two accessible classes and the vacancy, keeping
all the residual classes fixed. -/
theorem repartition {X Y : Finset F.Vertex} {w : F.Vertex}
    (hX : Independent F X) (hY : Independent F Y)
    (hcX : X.card = s-1) (hcY : Y.card = s)
    (hcover : X ∪ Y ∪ φ.B.erase φ.uncolored = Finset.univ.erase w) :
    ∃ ψ : Almost F k s, ψ.small = φ.small ∧ ψ.cls ψ.small = X ∧ ψ.cls P.full = Y ∧
      ψ.uncolored = w ∧ ∀ i, i ≠ φ.small → i ≠ P.full → ψ.cls i = φ.cls i := by
  classical
  obtain ⟨hd, hdR⟩ := P.disjoint_of_repartition_cover hcX hcY hcover
  obtain ⟨hdX, hdY⟩ := Finset.disjoint_union_left.mp hdR
  let cls (i : Fin k) := if i = φ.small then X else if i = P.full then Y else φ.cls i
  have hhS : cls φ.small = X := ite_eq_left rfl
  have hhF : cls P.full = Y := by simp [cls,P.distinct]
  have hhR (i : Fin k) (hi : i ≠ φ.small) (hf : i ≠ P.full) :
      cls i = φ.cls i := by simp [cls,hi,hf]
  have him (i : Fin k) : Independent F (cls i) := by
    by_cases hi : i = φ.small
    · simpa [hi,hhS] using hX
    by_cases hf : i = P.full
    · simpa [hf,hhF] using hY
    · rw [hhR i hi hf]
      exact φ.cls_independent _
  have hdisj {i j : Fin k} (hne : i ≠ j) : Disjoint (cls i) (cls j) := by
    by_cases hi : i = φ.small <;> by_cases hj : j = φ.small
    · exact (hne (hi.trans hj.symm)).elim
    · rw [hi,hhS]
      by_cases hj' : j = P.full
      · simpa [hj',hhF] using hd
      · rw [hhR j hj hj']
        exact hdX.mono_right (P.residual_class_sub j hj hj')
    · rw [hj,hhS]
      by_cases hi' : i = P.full
      · simpa [hi',hhF] using hd.symm
      · rw [hhR i hi hi']
        exact (hdX.mono_right (P.residual_class_sub i hi hi')).symm
    · by_cases hi' : i = P.full <;> by_cases hj' : j = P.full
      · exact (hne (hi'.trans hj'.symm)).elim
      · rw [hi',hhF,hhR j hj hj']
        exact hdY.mono_right (P.residual_class_sub j hj hj')
      · rw [hj',hhF,hhR i hi hi']
        exact (hdY.mono_right (P.residual_class_sub i hi hi')).symm
      · rw [hhR i hi hi',hhR j hj hj']
        exact Finset.disjoint_left.mpr fun _ hvi hvj => hne (φ.classes_eq_of_mem hvi hvj)
  let C : ClassPartition F k := ⟨cls,him,fun h => hdisj h⟩
  have hused : C.used = Finset.univ.erase w := by
    rw [← hcover]
    ext v
    rw [C.mem_used,Finset.mem_union,Finset.mem_union]
    constructor
    · rintro ⟨i,hi⟩
      change v ∈ cls i at hi
      by_cases hs : i = φ.small
      · exact Or.inl (Or.inl (by rwa [hs,hhS] at hi))
      by_cases hf : i = P.full
      · exact Or.inl (Or.inr (by rwa [hf,hhF] at hi))
      exact Or.inr (P.residual_class_sub i hs hf (hhR i hs hf ▸ hi))
    · rintro ((h | h) | h)
      · exact ⟨φ.small,show v ∈ cls φ.small by rwa [hhS]⟩
      · exact ⟨P.full,show v ∈ cls P.full by rwa [hhF]⟩
      · obtain ⟨i,hi,hf,hm⟩ := P.remaining_classes v h
        exact ⟨i,show v ∈ cls i by rwa [hhR i hi hf]⟩
  have hsizes (i : Fin k) : (C.cls i).card = if i = φ.small then s-1 else s := by
    change (cls i).card = _
    by_cases hi : i = φ.small
    · simpa [hi,hhS] using hcX
    by_cases hf : i = P.full
    · simpa [hf,hhF,P.distinct] using hcY
    · rw [hhR i hi hf]
      exact φ.sizes i
  obtain ⟨ψ,hsmall,hcls,hw⟩ := C.toAlmost w φ.small hused hsizes
  exact ⟨ψ,hsmall,by rw [hsmall,hcls]; exact hhS,by rw [hcls]; exact hhF,hw,
    fun i hi hf => (congrFun hcls i).trans (hhR i hi hf)⟩

include P in
theorem repartition_increases {X Y : Finset F.Vertex} {w v t : F.Vertex}
    (hX : Independent F X) (hY : Independent F Y)
    (hcX : X.card = s-1) (hcY : Y.card = s)
    (hcover : X ∪ Y ∪ φ.B.erase φ.uncolored = Finset.univ.erase w)
    (hv : v ∈ Y) (hmv : ∀ u ∈ X, ¬ F.graph.Adj v u)
    (ht : t ∈ φ.B.erase φ.uncolored)
    (hmt : (∀ u ∈ X, ¬ F.graph.Adj t u) ∨ (∀ u ∈ Y, ¬ F.graph.Adj t u)) :
    ∃ ψ : Almost F k s, 3 ≤ ψ.a := by
  obtain ⟨ψ,hs,hx,hy,_,hother⟩ := repartition P hX hY hcX hcY hcover
  have hne : P.full ≠ ψ.small := fun h => P.distinct (h.trans hs)
  have hf : P.full ∈ ψ.accessible := ψ.source_accessible _ v hne (hy ▸ hv) (hx ▸ hmv)
  obtain ⟨i,his,hif,hi⟩ := P.remaining_classes t ht
  have hit : t ∈ ψ.cls i := hother i his hif ▸ hi
  have ha : i ∈ ψ.accessible := by
    rcases hmt with h | h
    · exact ψ.source_accessible _ t (hs.symm ▸ his) hit (hx ▸ h)
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,Relation.ReflTransGen.head ⟨hif,t,hit,hy ▸ h⟩
        (Finset.mem_filter.mp hf).2⟩
  have h := Finset.card_le_card (Finset.insert_subset ha (Finset.insert_subset hf
    (Finset.singleton_subset_iff.mpr ψ.small_accessible)))
  exact ⟨ψ,by simpa [Almost.a,hif,hs,his,P.distinct] using h⟩

end AccessiblePair
end
end ChenLihWu.Certificate
