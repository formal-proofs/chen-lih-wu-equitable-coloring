module

public import Certificate.ColoringGlue
public import Certificate.ExchangeComponents

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace FiniteGraph

/-- If the two shores differ by two in a graph of degree at most two,
a component with one excess vertex can be switched to balance them. -/
theorem equitable_two_of_imbalance {F : FiniteGraph} (L R : Finset F.Vertex) {s : ℕ}
    (hd : Disjoint L R) (hl : Independent F L) (hr : Independent F R)
    (hL : L.card = s + 1) (hR : R.card + 1 = s)
    (hdeg : ∀ x ∈ R, (neighbors F L x).card ≤ 2) :
    (F.induced (L ∪ R)).Equitable 2 := by
  classical
  let G := F.graph.between (R : Set F.Vertex) L
  have hC : ∃ C : G.ConnectedComponent, (componentPart G C R).card < (componentPart G C L).card := by
    by_contra! h
    let P : Finset G.ConnectedComponent := Finset.univ
    have hsum := Finset.sum_le_sum (s := P) (fun C _ => h C)
    rw [sum_componentPart_card_over G P (fun _ => Finset.mem_univ _) L,
      sum_componentPart_card_over G P (fun _ => Finset.mem_univ _) R] at hsum
    omega
  obtain ⟨C,hC⟩ := hC
  let P := componentPart G C L
  let Q := componentPart G C R
  have hP : P ⊆ L := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hPQ : P.card = Q.card+1 := by
    have he := component_balance R L 1 hd.symm hdeg C
    change P.card ≤ 1 * Q.card + 1 at he
    change Q.card < P.card at hC
    omega
  let L' := (L \ P) ∪ Q
  let R' := (R \ Q) ∪ P
  have hLsub : L' ⊆ L ∪ R :=
    Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_left)
      (hQ.trans Finset.subset_union_right)
  have hRsub : R' ⊆ L ∪ R :=
    Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_right)
      (hP.trans Finset.subset_union_left)
  have hL' : L'.card = s := by
    have hD : Disjoint (L \ P) Q := hd.mono Finset.sdiff_subset hQ
    change ((L \ P) ∪ Q).card = _
    rw [Finset.card_union_of_disjoint hD,Finset.card_sdiff_of_subset hP]
    have := Finset.card_le_card hP
    omega
  have hR' : R'.card = s := by
    have hD : Disjoint (R \ Q) P := hd.symm.mono Finset.sdiff_subset hP
    change ((R \ Q) ∪ P).card = _
    rw [Finset.card_union_of_disjoint hD,Finset.card_sdiff_of_subset hQ]
    have := Finset.card_le_card hQ
    omega
  have hcross (u : F.Vertex) (hu : u ∈ R) (v : F.Vertex) (hv : v ∈ L)
      (ha : F.graph.Adj u v) : G.connectedComponentMk u = G.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (G := G) ⟨ha,Or.inl ⟨hu,hv⟩⟩
  have hsL : Independent F L' := by
    intro u hu v hv ha
    rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
    · exact hl _ (Finset.mem_sdiff.mp hu).1 _ (Finset.mem_sdiff.mp hv).1 ha
    · have he := hcross v (hQ hv) u (Finset.mem_sdiff.mp hu).1 ha.symm
      exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hu).1,he.symm.trans (Finset.mem_filter.mp hv).2⟩)
    · have he := hcross u (hQ hu) v (Finset.mem_sdiff.mp hv).1 ha
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hv).1,he.symm.trans (Finset.mem_filter.mp hu).2⟩)
    · exact hr _ (hQ hu) _ (hQ hv) ha
  have hsR : Independent F R' := by
    intro u hu v hv ha
    rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
    · exact hr _ (Finset.mem_sdiff.mp hu).1 _ (Finset.mem_sdiff.mp hv).1 ha
    · have he := hcross u (Finset.mem_sdiff.mp hu).1 v (hP hv) ha
      exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hu).1,he.trans (Finset.mem_filter.mp hv).2⟩)
    · have he := hcross v (Finset.mem_sdiff.mp hv).1 u (hP hu) ha.symm
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hv).1,he.trans (Finset.mem_filter.mp hu).2⟩)
    · exact hl _ (hP hu) _ (hP hv) ha
  have hU : L' ∪ R' = L ∪ R := by
    apply Finset.Subset.antisymm (Finset.union_subset hLsub hRsub)
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · by_cases hp : x ∈ P
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hp)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hp⟩))
    · by_cases hq : x ∈ Q
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hq)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hq⟩))
  have hD : Disjoint L' R' := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1
    · exact (Finset.mem_sdiff.mp hx).2 hy
    · exact (Finset.mem_sdiff.mp hy).2 hx
    · exact Finset.disjoint_left.mp hd (hP hy) (hQ hx)
  exact equitable_two_of_shores hU hD hsL hsR (by omega) (by omega)

end FiniteGraph
end
end ChenLihWu.Certificate
