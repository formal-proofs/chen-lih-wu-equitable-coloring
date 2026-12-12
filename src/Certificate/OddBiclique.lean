module

public import Certificate.ArcBiclique

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace FiniteGraph

private def completeBipartite (p : ℕ) : FiniteGraph :=
  ⟨Fin p ⊕ Fin p, inferInstance, completeBipartiteGraph (Fin p) (Fin p)⟩

private theorem biclique_profile {p : ℕ} (m : Fin p → ℕ) (L R : Finset (Fin p))
    (hdis : Disjoint L R) (hcover : L ∪ R = Finset.univ)
    (hL : ∑ i ∈ L, m i = p) (hR : ∑ i ∈ R, m i = p) :
    ∃ f : (completeBipartite p).graph.Coloring (Fin p), ∀ i, colorClassSize f i = m i := by
  classical
  let D (A : Finset (Fin p)) := Σ i : A, Fin (m i.val)
  have hc (A : Finset (Fin p)) (hA : ∑ i ∈ A, m i = p) :
      Fintype.card (Fin p) = Fintype.card (D A) := by
    rw [Fintype.card_fin,Fintype.card_sigma]
    simp only [Fintype.card_fin,Finset.sum_coe_sort, hA]
  let a := Fintype.equivOfCardEq (hc L hL)
  let b := Fintype.equivOfCardEq (hc R hR)
  let f : (completeBipartite p).Vertex → Fin p :=
    Sum.elim (fun v => (a v).1.val) (fun v => (b v).1.val)
  let g : (completeBipartite p).graph.Coloring (Fin p) := SimpleGraph.Coloring.mk f (by
    rintro (v | v) (w | w) h he
    · simp [completeBipartite] at h
    · change (a v).1.val = (b w).1.val at he
      exact Finset.disjoint_left.mp hdis (a v).1.property (he.symm ▸ (b w).1.property)
    · change (b v).1.val = (a w).1.val at he
      exact Finset.disjoint_left.mp hdis (he.symm ▸ (a w).1.property) (b v).1.property
    · simp [completeBipartite] at h)
  have hcount (A : Finset (Fin p)) (e : Fin p ≃ D A) (i : Fin p) :
      Nat.card {v // (e v).1.val = i} = if i ∈ A then m i else 0 := by
    by_cases hi : i ∈ A
    · let z : A := ⟨i,hi⟩
      let q : {v // (e v).1.val = i} ≃ {d : D A // d.1 = z} :=
        e.subtypeEquiv (fun v => ⟨fun h => Subtype.ext (show (e v).1.val = z.val from h),
          fun h => congrArg Subtype.val h⟩)
      let E : {v // (e v).1.val = i} ≃ Fin (m i) := q.trans (Equiv.sigmaSubtype z)
      rw [Nat.card_congr E,Nat.card_fin,ite_eq_left hi]
    · let : IsEmpty {v // (e v).1.val = i} :=
        ⟨fun v => hi (v.property ▸ (e v.val).1.property)⟩
      simp [hi]
  refine ⟨g,fun i => ?_⟩
  have hsplit : colorClassSize g i = Nat.card {v // (a v).1.val = i} +
      Nat.card {v // (b v).1.val = i} := by
    rw [colorClassSize,← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.subtypeSum (p := fun v => g v = i))).trans Nat.card_sum
  rw [hsplit,hcount L a,hcount R b]
  have hi : i ∈ L ∪ R := hcover.symm ▸ Finset.mem_univ i
  rcases Finset.mem_union.mp hi with hi | hi
  · simp [hi,Finset.disjoint_left.mp hdis hi]
  · simp [hi,Finset.disjoint_left.mp hdis.symm hi]

/-- In an odd complete bipartite component, choose the colors of the
singleton and triple, and use each other color twice. -/
theorem odd_biclique_coloring {H : FiniteGraph} {p : ℕ}
    (hp : 3 ≤ p) (ho : Odd p) (hK : IsCompleteBipartiteGraph p H.graph)
    (small large : Fin p) (hsl : small ≠ large) :
    ∃ f : H.graph.Coloring (Fin p), ∀ i,
      colorClassSize f i = if i = small then 1 else if i = large then 3 else 2 := by
  classical
  obtain ⟨t,ht⟩ := ho
  let C := (Finset.univ.erase small).erase large
  have hC : C.card = p - 2 := by
    dsimp [C]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hsl.symm,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨U,hU,hu⟩ := Finset.exists_subset_card_eq (show t ≤ C.card by omega)
  have hsmall : small ∉ U := fun h => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase (hU h))
  have hlarge : large ∉ U := fun h => Finset.notMem_erase _ _ (hU h)
  let L := insert small U
  let R := Finset.univ \ L
  let m (i : Fin p) := if i = small then 1 else if i = large then 3 else 2
  have hl : ∑ i ∈ L, m i = p := by
    have h : ∑ i ∈ U, m i = U.card * 2 := by
      apply Finset.sum_const_nat
      intro i hi
      simp [m,ne_of_mem_of_not_mem hi hsmall,ne_of_mem_of_not_mem hi hlarge]
    rw [Finset.sum_insert hsmall,h,hu]
    simp [m,ht]
    omega
  have hd : Disjoint L R := Finset.disjoint_sdiff
  have hh : L ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have htotal : ∑ i : Fin p, m i = 2 * p := by
    have h₁ := Finset.sum_erase_add (f := m) Finset.univ (Finset.mem_univ small)
    have h₂ := Finset.sum_erase_add (f := m) (Finset.univ.erase small)
      (Finset.mem_erase.mpr ⟨hsl.symm,Finset.mem_univ large⟩)
    have h₃ : ∑ c ∈ C, m c = C.card * 2 := by
      apply Finset.sum_const_nat
      intro i hi
      obtain ⟨hil,his,_⟩ := (Finset.mem_erase.mp hi).imp_right Finset.mem_erase.mp
      simp [m,his,hil]
    change (∑ i ∈ C, m i) + m large = _ at h₂
    rw [← h₁,← h₂,h₃,hC]
    simp [m,hsl.symm]
    omega
  have hr : ∑ i ∈ R, m i = p := by
    rw [← hh,Finset.sum_union hd,hl] at htotal
    omega
  obtain ⟨f,hf⟩ := biclique_profile m L R hd hh hl hr
  obtain ⟨e⟩ := hK
  exact ⟨f.comp e.toHom,fun i => (colorClassSize_comp_iso (J := completeBipartite p) e f i).trans (hf i)⟩

end FiniteGraph

end
end ChenLihWu.Certificate
