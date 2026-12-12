module

public import Certificate.AccessThree
public import Certificate.CountTwoPartition
public import Certificate.DistinctExceptionPieces
public import Certificate.PieceColoring
public import Certificate.ComponentColoring

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

variable {F : FiniteGraph} {k s : ℕ}

theorem ExceptionalPosition.impossible (hm : Minimal k s F) {y : F.Vertex}
    (P : ExceptionalPosition F k s y) : False := by
  classical
  by_cases h : P.φ.a = P.φ.b
  swap
  · exact P.distinct_sizes_impossible hm h
  let C := reachableSet F y
  let d := P.φ.a
  have hd : 3 ≤ d := P.accessible_ge
  have hk : k = 2*d := by
    have hab := P.φ.a_add_b
    change k = 2*P.φ.a
    omega
  have hC (v : F.Vertex) (hv : v ∈ C) (w : F.Vertex) (hw : F.graph.Adj v w) : w ∈ C :=
    reachableSet_closed hv hw
  have hN (v : F.Vertex) (hv : v ∈ C) : Nonempty (NeighborhoodSplit F d d v) := by
    obtain ⟨V,ha,hb⟩ := P.walk hm (mem_reachableSet.mp hv)
    obtain ⟨N,_⟩ := V.split hm
    have hb' : V.φ.b = d := hb.trans h.symm
    have ha' : V.φ.a = d := ha
    rw [ha',hb'] at N
    exact ⟨N⟩
  obtain ⟨D⟩ := CliqueBicliquePieces.exists_of_splits hd hC hN
  have hcol : (F.induced C).Equitable k := by rw [hk]; exact D.equitable hd
  obtain ⟨N⟩ := hN y (mem_reachableSet.mpr SimpleGraph.Reachable.rfl)
  have hsub : N.first ∪ N.second ⊆ C := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · exact mem_reachableSet.mpr (N.first_adj hw).reachable
    · exact mem_reachableSet.mpr (N.second_adj hw).reachable
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint N.disjoint,N.first_card,N.second_card] at hc
  apply hm.equitable_of_large_colored_component (by omega : k ≤ C.card) hcol
  exact fun v hv w hw ha => hw (hC v hv w ha)

/-- Maximize accessibility, minimize the two edge counts, and eliminate the
residual components that can obstruct the smaller-palette coloring.
Keep the sparsity witness when the residual palette has two colors. -/
theorem Minimal.extremal_state (hm : Minimal k s F) (hk : 4 ≤ k) :
    ∃ S : State F k s, S.φ.SparseTwo := by
  obtain ⟨χ,hχ⟩ := hm.three_accessible hk
  obtain ⟨φ,hφ⟩ := Almost.extremal_exists ⟨χ⟩
  have ha := hχ.trans (hφ.1 χ)
  have hb := φ.residual_pos_of_extremal hm hφ ha
  by_cases h1 : φ.b = 1
  · refine ⟨State.ofExtremal φ hφ ha hb (φ.good_partition_one hm hφ ha h1), ?_⟩
    intro h
    change φ.b = 2 at h
    omega
  by_cases h2 : φ.b = 2
  · obtain ⟨ψ,hψ,hψa,hψb,hg,hs⟩ := φ.choose_sparse_two hm hφ ha h2
    exact ⟨State.ofExtremal ψ hψ hψa (by omega) hg,hs⟩
  rcases φ.good_partition_or_exception hm hφ ha (by omega) with ⟨ψ,he,hpa,hpb,hg⟩ |
    ⟨ψ,Q,y,he,hpa,hpb,hQ,hy,hgood,hmin⟩
  · refine ⟨State.ofExtremal ψ he hpa (by omega) hg, ?_⟩
    intro h
    change ψ.b = 2 at h
    omega
  · exact (ExceptionalPosition.impossible hm
      ⟨ψ,Q,he,hpa,hpb,hQ,hy,hgood,hmin⟩).elim

end
end ChenLihWu.Certificate
