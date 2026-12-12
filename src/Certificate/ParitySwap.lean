module

public import Certificate.BicliqueParity
public import Certificate.ExchangeComponents

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

variable {F : FiniteGraph}

private theorem degree_right (A B : Finset F.Vertex) (h : Disjoint A B)
    (C : (F.graph.between (A : Set F.Vertex) B).ConnectedComponent) (x : C) (hx : x.val ∈ B) :
    C.toSimpleGraph.degree x = (neighbors F A x.val).card := by
  revert C
  rw [SimpleGraph.between_comm]
  exact fun C x hx => component_degree_left B A h.symm C x hx

private theorem part_image {G : SimpleGraph F.Vertex} (C : G.ConnectedComponent) (A : Finset F.Vertex) :
    (componentLift C A).image Subtype.val = componentPart G C A := by
  ext v
  constructor
  · intro hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2,u.property⟩
  · intro hv
    obtain ⟨hvA,hvC⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_image.mpr ⟨⟨v,hvC⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvA⟩,rfl⟩

/-- The two shores of a component selected for a color exchange. -/
structure SwapComponent (A B : Finset F.Vertex) (y : F.Vertex) where
  left : Finset F.Vertex
  right : Finset F.Vertex
  left_sub : left ⊆ A
  right_sub : right ⊆ B
  anchor : y ∈ right
  left_misses : ∀ x ∈ left, ∀ z ∈ B \ right, ¬ F.graph.Adj x z
  right_misses : ∀ x ∈ right, ∀ z ∈ A \ left, ¬ F.graph.Adj x z
  edges : ℕ
  size_le : left.card + right.card ≤ edges + 1
  left_sum : ∑ x ∈ left, (neighbors F B x).card = edges
  right_sum : ∑ x ∈ right, (neighbors F A x).card = edges

theorem swap_component (A B : Finset F.Vertex) (hd : Disjoint A B) {y : F.Vertex} (hy : y ∈ B) :
    Nonempty (SwapComponent A B y) := by
  classical
  let G := F.graph.between (A : Set F.Vertex) B
  let C := G.connectedComponentMk y
  let L := componentPart G C A
  let R := componentPart G C B
  let e := C.toSimpleGraph.edgeFinset.card
  have hbi := component_bipartite A B hd C
  have hcard : L.card + R.card ≤ Fintype.card C := by
    rw [← componentLift_card C A,← componentLift_card C B,
      ← Finset.card_union_of_disjoint (Finset.disjoint_coe.mp hbi.disjoint)]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
  have hconn : Fintype.card C ≤ e + 1 := by
    simpa only [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card] using
      C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  refine ⟨⟨L,R,Finset.filter_subset _ _,Finset.filter_subset _ _,Finset.mem_filter.mpr ⟨hy,rfl⟩,
    ?_,?_,e,hcard.trans hconn,?_,?_⟩⟩
  · intro a ha b hb hab
    obtain ⟨haA,haC⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbB,hbR⟩ := Finset.mem_sdiff.mp hb
    have he := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (G := G)
      (show G.Adj a b from ⟨hab,Or.inl ⟨haA,hbB⟩⟩)
    exact hbR (Finset.mem_filter.mpr ⟨hbB,he.symm.trans haC⟩)
  · intro b hb a ha hba
    obtain ⟨hbB,hbC⟩ := Finset.mem_filter.mp hb
    obtain ⟨haA,haL⟩ := Finset.mem_sdiff.mp ha
    have he := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (G := G)
      (show G.Adj a b from ⟨hba.symm,Or.inl ⟨haA,hbB⟩⟩)
    exact haL (Finset.mem_filter.mpr ⟨haA,he.trans hbC⟩)
  · change (∑ x ∈ componentPart G C A, (neighbors F B x).card) = C.toSimpleGraph.edgeFinset.card
    rw [← part_image C A,Finset.sum_image (fun _ _ _ _ h => Subtype.ext h),
      ← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbi]
    apply Finset.sum_congr rfl
    intro x hx
    exact (component_degree_left A B hd C x (Finset.mem_filter.mp hx).2).symm
  · change (∑ x ∈ componentPart G C B, (neighbors F A x).card) = C.toSimpleGraph.edgeFinset.card
    rw [← part_image C B,Finset.sum_image (fun _ _ _ _ h => Subtype.ext h),
      ← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' hbi]
    apply Finset.sum_congr rfl
    intro x hx
    exact (degree_right A B hd C x (Finset.mem_filter.mp hx).2).symm

theorem neighbor_caps_add {U V H : Finset F.Vertex} (hUV : Disjoint U V) (hu : U ⊆ H) (hv : V ⊆ H)
    (x : F.Vertex) (n : ℕ) (hcap : (neighbors F H x).card ≤ n) :
    (neighbors F U x).card + (neighbors F V x).card ≤ n := by
  have hd : Disjoint (neighbors F U x) (neighbors F V x) := hUV.mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [← Finset.card_union_of_disjoint hd]
  exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset_filter _ hu)
    (Finset.filter_subset_filter _ hv))).trans hcap

theorem contact_card_le {U V : Finset F.Vertex} :
    (U.biUnion (neighbors F V)).card ≤ ∑ u ∈ U, (neighbors F V u).card := Finset.card_biUnion_le

namespace ClassPartition

variable {k : ℕ} (P : ClassPartition F k)

theorem degree_budget (hm : ∀ x, (neighbors F Finset.univ x).card ≤ k) (J : Finset (Fin k))
    (X : Finset F.Vertex) (x : F.Vertex) (hdis : ∀ c ∈ J, Disjoint (P.cls c) X)
    (hsee : ∀ c ∈ J, ∃ z ∈ P.cls c, F.graph.Adj x z) :
    (neighbors F X x).card + J.card ≤ k := by
  classical
  have h (c : J) := hsee c.val c.property
  choose f hf ha using h
  have hinj : Function.Injective f := by
    intro c d he
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (P.disjoint hne) (hf c) (he.symm ▸ hf d)
  let U := J.attach.image f
  have hu : U.card = J.card := by simp [U,Finset.card_image_of_injective _ hinj]
  have hd : Disjoint (neighbors F X x) U := Finset.disjoint_left.mpr fun v hv hw => by
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.disjoint_left.mp (hdis c.val c.property) (hf c) (Finset.mem_filter.mp hv).1
  have hsub : neighbors F X x ∪ U ⊆ neighbors F Finset.univ x := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hv with hv | hv
    · exact (Finset.mem_filter.mp hv).2
    · obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hv
      exact ha c
  rw [← hu,← Finset.card_union_of_disjoint hd]
  exact (Finset.card_le_card hsub).trans (hm x)

end ClassPartition

end
end ChenLihWu.Certificate
