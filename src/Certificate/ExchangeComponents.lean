module

public import Certificate.ProposalBound

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open scoped BigOperators

def componentPart {F : FiniteGraph} (G : SimpleGraph F.Vertex)
    (T : G.ConnectedComponent) (X : Finset F.Vertex) : Finset F.Vertex :=
  X.filter (fun v => G.connectedComponentMk v = T)

def componentLift {F : FiniteGraph} {G : SimpleGraph F.Vertex}
    (T : G.ConnectedComponent) (X : Finset F.Vertex) : Finset T :=
  Finset.univ.filter (fun v => v.val ∈ X)

theorem componentLift_card {F : FiniteGraph} {G : SimpleGraph F.Vertex}
    (T : G.ConnectedComponent) (X : Finset F.Vertex) :
    (componentLift T X).card = (componentPart G T X).card := by
  have he : (componentLift T X).image Subtype.val = componentPart G T X := by
    ext v
    constructor
    · intro hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2,w.property⟩
    · intro hv
      obtain ⟨hx,ht⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_image.mpr ⟨⟨v,ht⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
  rw [← he,Finset.card_image_of_injective _ Subtype.val_injective]

theorem sum_componentPart_card {F : FiniteGraph} (G : SimpleGraph F.Vertex)
    (X : Finset F.Vertex) :
    ∑ T : G.ConnectedComponent, (componentPart G T X).card = X.card := by
  classical
  simpa [componentPart] using (Finset.card_eq_sum_card_fiberwise
    (s := X) (t := Finset.univ) (f := G.connectedComponentMk) (by simp)).symm

theorem sum_componentPart_card_over {F : FiniteGraph} (G : SimpleGraph F.Vertex)
    (P : Finset G.ConnectedComponent) (hP : ∀ T, T ∈ P) (X : Finset F.Vertex) :
    ∑ T ∈ P, (componentPart G T X).card = X.card := by
  simpa [componentPart] using (Finset.card_eq_sum_card_fiberwise
    (s := X) (t := P) (f := G.connectedComponentMk) (fun _ _ => hP _)).symm

theorem component_bipartite {F : FiniteGraph} (U B : Finset F.Vertex)
    (hd : Disjoint U B) (T : (F.graph.between (U : Set F.Vertex) B).ConnectedComponent) :
    T.toSimpleGraph.IsBipartiteWith (componentLift T U) (componentLift T B) := by
  refine ⟨Set.disjoint_left.mpr ?_,?_⟩
  · intro v hvU hvB
    exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp hvU).2 (Finset.mem_filter.mp hvB).2
  · intro v w h
    change F.graph.Adj v.val w.val ∧ _ at h
    rcases h.2 with ⟨hv,hw⟩ | ⟨hv,hw⟩
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩⟩
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩⟩

theorem component_degree_left {F : FiniteGraph} (U B : Finset F.Vertex)
    (hd : Disjoint U B) (T : (F.graph.between (U : Set F.Vertex) B).ConnectedComponent)
    (u : T) (hu : u.val ∈ U) :
    T.toSimpleGraph.degree u = (neighbors F B u.val).card := by
  classical
  let N := T.toSimpleGraph.neighborFinset u
  have he : N.image Subtype.val = neighbors F B u.val := by
    ext y
    constructor
    · intro hy
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
      have hac : T.toSimpleGraph.Adj u v :=
        (T.toSimpleGraph.mem_neighborFinset u v).mp hv
      have ha : (F.graph.between (U : Set F.Vertex) B).Adj u.val v.val :=
        hac
      refine Finset.mem_filter.mpr ⟨?_,ha.1⟩
      rcases ha.2 with h | h
      · exact h.2
      · exact (Finset.disjoint_left.mp hd hu h.1).elim
    · intro hy
      obtain ⟨hyB,ha⟩ := Finset.mem_filter.mp hy
      have hcut : (F.graph.between (U : Set F.Vertex) B).Adj u.val y :=
        ⟨ha,Or.inl ⟨hu,hyB⟩⟩
      have hyT := T.mem_supp_of_adj_mem_supp u.property hcut
      exact Finset.mem_image.mpr ⟨⟨y,hyT⟩,
        (T.toSimpleGraph.mem_neighborFinset u ⟨y,hyT⟩).mpr hcut,rfl⟩
  calc
    T.toSimpleGraph.degree u = N.card :=
      (T.toSimpleGraph.card_neighborFinset_eq_degree u).symm
    _ = (N.image Subtype.val).card :=
      (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ = (neighbors F B u.val).card := congrArg Finset.card he

/-- Connectivity and the bipartite degree sum bound the excess of the
residual shore of one component by one. -/
theorem component_balance {F : FiniteGraph} (U B : Finset F.Vertex) (b : ℕ)
    (hd : Disjoint U B) (hdeg : ∀ u ∈ U, (neighbors F B u).card ≤ b + 1)
    (T : (F.graph.between (U : Set F.Vertex) B).ConnectedComponent) :
    (componentPart _ T B).card ≤ b * (componentPart _ T U).card + 1 := by
  classical
  let L := componentLift T U
  let R := componentLift T B
  have hbi := component_bipartite U B hd T
  have hLR : Disjoint L R := Finset.disjoint_coe.mp hbi.disjoint
  have hnodes : L.card + R.card ≤ Fintype.card T := by
    rw [← Finset.card_union_of_disjoint hLR]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
  have hedges : T.toSimpleGraph.edgeFinset.card ≤ (b + 1) * L.card := by
    rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbi]
    have h := Finset.sum_le_sum (s := L) (fun u hu => show T.toSimpleGraph.degree u ≤ b + 1 by
      rw [component_degree_left U B hd T u (Finset.mem_filter.mp hu).2]
      exact hdeg u.val (Finset.mem_filter.mp hu).2)
    simpa [Nat.mul_comm] using h
  have hconn : Fintype.card T ≤ T.toSimpleGraph.edgeFinset.card + 1 := by
    simpa only [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card] using
      T.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  have hL : L.card = (componentPart _ T U).card := componentLift_card T U
  have hR : R.card = (componentPart _ T B).card := componentLift_card T B
  nlinarith

/-- Positive excess is attained only by a tree whose left vertices all
attain the degree bound. This proves the tree characterization used by the
manuscript rather than adding it to a replacement assumption. -/
theorem component_tree_of_balance {F : FiniteGraph} (U B : Finset F.Vertex) (b : ℕ)
    (hd : Disjoint U B) (hdeg : ∀ u ∈ U, (neighbors F B u).card ≤ b + 1)
    (T : (F.graph.between (U : Set F.Vertex) B).ConnectedComponent)
    (htight : (componentPart _ T B).card = b * (componentPart _ T U).card + 1) :
    T.toSimpleGraph.IsTree ∧ (∀ v ∈ T.supp, v ∈ U ∪ B) ∧
      ∀ u ∈ U, u ∈ T.supp → (neighbors F B u).card = b + 1 := by
  classical
  let L := componentLift T U
  let R := componentLift T B
  have hbi := component_bipartite U B hd T
  have hLR : Disjoint L R := Finset.disjoint_coe.mp hbi.disjoint
  have hnodes : L.card + R.card ≤ Fintype.card T := by
    rw [← Finset.card_union_of_disjoint hLR]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
  have hle : ∀ u ∈ L, T.toSimpleGraph.degree u ≤ b + 1 := by
    intro u hu
    rw [component_degree_left U B hd T u (Finset.mem_filter.mp hu).2]
    exact hdeg u.val (Finset.mem_filter.mp hu).2
  have hsum : ∑ u ∈ L, T.toSimpleGraph.degree u = T.toSimpleGraph.edgeFinset.card :=
    SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbi
  have hedges : T.toSimpleGraph.edgeFinset.card ≤ (b + 1) * L.card := by
    rw [← hsum]
    simpa [Nat.mul_comm] using Finset.sum_le_sum hle
  have hconn : Fintype.card T ≤ T.toSimpleGraph.edgeFinset.card + 1 := by
    simpa only [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card] using
      T.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  have ht : R.card = b * L.card + 1 := by
    simpa only [L,R,componentLift_card] using htight
  have he : T.toSimpleGraph.edgeFinset.card + 1 = Fintype.card T := by nlinarith
  have hmax : T.toSimpleGraph.edgeFinset.card = (b + 1) * L.card := by nlinarith
  have hsize : L.card + R.card = Fintype.card T := by nlinarith
  refine ⟨?_,?_,?_⟩
  · apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨T.connected_toSimpleGraph,?_⟩
    simpa only [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card] using he
  · have hall : L ∪ R = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_union_of_disjoint hLR,Finset.card_univ,hsize]
    intro v hv
    have hmem : (⟨v,hv⟩ : T) ∈ L ∪ R := by rw [hall]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hmem with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mp h).2
    · exact Finset.mem_union_right _ (Finset.mem_filter.mp h).2
  · intro u hu huT
    let v : T := ⟨u,huT⟩
    have hv : v ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
    rw [← component_degree_left U B hd T v hu]
    apply le_antisymm (hle v hv)
    by_contra hn
    have hlt : T.toSimpleGraph.degree v < b + 1 := by omega
    have hs := Finset.sum_lt_sum hle ⟨v,hv,hlt⟩
    rw [hsum,hmax] at hs
    simp only [Finset.sum_const_nat] at hs
    nlinarith

def positiveComponents (F : FiniteGraph) (U B : Finset F.Vertex) (b : ℕ) :
    Finset (F.graph.between (U : Set F.Vertex) B).ConnectedComponent :=
  Finset.univ.filter (fun T => (componentPart _ T B).card =
    b * (componentPart _ T U).card + 1)

theorem positiveComponents_budget {F : FiniteGraph} (U B : Finset F.Vertex) (b : ℕ)
    (hd : Disjoint U B) (hdeg : ∀ u ∈ U, (neighbors F B u).card ≤ b + 1) :
    B.card ≤ b * U.card + (positiveComponents F U B b).card := by
  classical
  let G := F.graph.between (U : Set F.Vertex) B
  let Q : Finset G.ConnectedComponent := Finset.univ
  have hp (T : G.ConnectedComponent) (_ : T ∈ Q) :
      (componentPart G T B).card ≤ b * (componentPart G T U).card +
        (if (componentPart G T B).card = b * (componentPart G T U).card + 1 then 1 else 0) := by
    have h := component_balance U B b hd hdeg T
    change (componentPart G T B).card ≤ b * (componentPart G T U).card + 1 at h
    split_ifs with he
    · omega
    · omega
  have hs := Finset.sum_le_sum hp
  have hif : (∑ T ∈ Q,
      if (componentPart G T B).card = b * (componentPart G T U).card + 1 then 1 else 0) =
      (positiveComponents F U B b).card := by
    have he : positiveComponents F U B b = Q.filter (fun T : G.ConnectedComponent =>
        (componentPart G T B).card = b * (componentPart G T U).card + 1) := by
      ext T
      simp [positiveComponents,Q,G]
    rw [he]
    exact (Finset.card_filter _ _).symm
  have hB := sum_componentPart_card_over G Q (by intro T; exact Finset.mem_univ _) B
  have hU := sum_componentPart_card_over G Q (by intro T; exact Finset.mem_univ _) U
  rw [hB,Finset.sum_add_distrib,← Finset.mul_sum,hU,hif] at hs
  exact hs

def componentOwners {F : FiniteGraph} (G : SimpleGraph F.Vertex)
    (T : G.ConnectedComponent) (B M : Finset F.Vertex) : Finset F.Vertex :=
  M.filter (fun x => ∃ y ∈ componentPart G T B, F.graph.Adj x y)

/-- Each original residual edge is charged to only its own component. -/
theorem sum_componentOwners_le {F : FiniteGraph} (G : SimpleGraph F.Vertex)
    (P : Finset G.ConnectedComponent) (B M : Finset F.Vertex) :
    ∑ T ∈ P, (componentOwners G T B M).card ≤ ∑ x ∈ M, (neighbors F B x).card := by
  classical
  have he : (∑ T ∈ P, (componentOwners G T B M).card) =
      ∑ x ∈ M, (P.filter (fun T => ∃ y ∈ componentPart G T B, F.graph.Adj x y)).card := by
    simp only [componentOwners,Finset.card_eq_sum_ones,Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [he]
  apply Finset.sum_le_sum
  intro x _
  have hsub : P.filter (fun T => ∃ y ∈ componentPart G T B, F.graph.Adj x y) ⊆
      (neighbors F B x).image G.connectedComponentMk := by
    intro T hT
    obtain ⟨y,hy,ha⟩ := (Finset.mem_filter.mp hT).2
    exact Finset.mem_image.mpr ⟨y,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,ha⟩,(Finset.mem_filter.mp hy).2⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end
end ChenLihWu.Certificate
