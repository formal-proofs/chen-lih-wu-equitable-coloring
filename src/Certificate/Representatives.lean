module

public import Certificate.Colorings

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open scoped BigOperators

/-- The choices tested in Section 7. A clique is counted once, independently
of its selected representative. Pairwise conditions encode independence for
every choice from the candidate sets. -/
structure Representatives (F : FiniteGraph) (b : ℕ) (B C : Finset F.Vertex) where
  singletons : Finset F.Vertex
  blocks : Finset (Finset F.Vertex)
  candidates : Finset F.Vertex → Finset F.Vertex
  proposals : Finset F.Vertex
  singletons_sub : singletons ⊆ B
  solo : ∀ y ∈ singletons, (neighbors F C y).card = 1
  singletons_independent : Independent F singletons
  block_sub : ∀ Q ∈ blocks, Q ⊆ B
  block_card : ∀ Q ∈ blocks, Q.card = b
  block_clique : ∀ Q ∈ blocks, Clique F Q
  block_disjoint : (blocks : Set (Finset F.Vertex)).PairwiseDisjoint id
  block_singletons : ∀ Q ∈ blocks, Disjoint Q singletons
  block_boundary : ∀ Q ∈ blocks,
    (∑ y ∈ Q, (neighbors F (B \ Q) y).card) ≤ if b = 2 then 0 else 1
  candidates_sub : ∀ Q ∈ blocks, candidates Q ⊆ Q
  candidates_card : ∀ Q ∈ blocks, b - 1 ≤ (candidates Q).card
  candidates_miss_singletons : ∀ Q ∈ blocks, ∀ x ∈ candidates Q,
    ∀ y ∈ singletons, ¬ F.graph.Adj x y
  candidates_miss_other : ∀ Q ∈ blocks, ∀ R ∈ blocks, Q ≠ R →
    ∀ x ∈ candidates Q, ∀ y ∈ candidates R, ¬ F.graph.Adj x y
  proposals_sub : proposals ⊆ B
  proposals_solo_disjoint : Disjoint proposals singletons
  proposals_blocks_disjoint : ∀ Q ∈ blocks, Disjoint proposals Q
  proposals_degree : ∀ y ∈ proposals, (neighbors F C y).card = 2
  proposals_miss_singletons : ∀ x ∈ proposals, ∀ y ∈ singletons, ¬ F.graph.Adj x y
  proposals_miss_candidates : ∀ x ∈ proposals, ∀ Q ∈ blocks,
    ∀ y ∈ candidates Q, ¬ F.graph.Adj x y

namespace Representatives

variable {F : FiniteGraph} {b : ℕ} {B C : Finset F.Vertex}

def wp (D : Representatives F b B C) : ℚ :=
  D.singletons.card + D.blocks.card + (D.proposals.card : ℚ) / (2 * b - 1 : ℚ)

/-- Remove singleton representatives adjacent to a vertex entering the class.
All clique choices persist; there are no proposals at the marked class. -/
noncomputable def prune (D : Representatives F b B C) (z : F.Vertex)
    (C' : Finset F.Vertex) (hC : C' = C ∨ C' = insert z C)
    (hp : D.proposals = ∅) : Representatives F b B C' := by
  classical
  let Y := D.singletons.filter (fun y => ¬ F.graph.Adj z y)
  have hY : Y ⊆ D.singletons := Finset.filter_subset _ _
  refine {
    singletons := Y
    blocks := D.blocks
    candidates := D.candidates
    proposals := ∅
    singletons_sub := hY.trans D.singletons_sub
    solo := ?_
    singletons_independent := fun x hx y hy => D.singletons_independent x (hY hx) y (hY hy)
    block_sub := D.block_sub
    block_card := D.block_card
    block_clique := D.block_clique
    block_disjoint := D.block_disjoint
    block_singletons := fun Q hQ => (D.block_singletons Q hQ).mono_right hY
    block_boundary := D.block_boundary
    candidates_sub := D.candidates_sub
    candidates_card := D.candidates_card
    candidates_miss_singletons := fun Q hQ x hx y hy =>
      D.candidates_miss_singletons Q hQ x hx y (hY hy)
    candidates_miss_other := D.candidates_miss_other
    proposals_sub := Finset.empty_subset _
    proposals_solo_disjoint := by simp
    proposals_blocks_disjoint := by simp
    proposals_degree := by simp
    proposals_miss_singletons := by simp
    proposals_miss_candidates := by simp }
  intro y hy
  have he : neighbors F C' y = neighbors F C y := by
    rcases hC with rfl | rfl
    · rfl
    · have hzy := (Finset.mem_filter.mp hy).2
      have hyz : ¬ F.graph.Adj y z := fun h => hzy h.symm
      ext v
      simp [neighbors]
      aesop
  rw [he]
  exact D.solo y (hY hy)

theorem wp_le_prune_add (D : Representatives F b B C) (z : F.Vertex)
    (C' : Finset F.Vertex) (hC : C' = C ∨ C' = insert z C)
    (hp : D.proposals = ∅) :
    D.wp ≤ (D.prune z C' hC hp).wp + (neighbors F B z).card := by
  classical
  have hsub : D.singletons.filter (F.graph.Adj z) ⊆ neighbors F B z := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨D.singletons_sub (Finset.mem_filter.mp hy).1,
      (Finset.mem_filter.mp hy).2⟩
  have hcard := Finset.card_le_card hsub
  have hsplit := Finset.card_filter_add_card_filter_not (s := D.singletons) (p := F.graph.Adj z)
  have hineq : D.singletons.card ≤
      (D.singletons.filter (fun y => ¬ F.graph.Adj z y)).card + (neighbors F B z).card := by
    omega
  have hq : (D.singletons.card : ℚ) ≤
      (D.singletons.filter (fun y => ¬ F.graph.Adj z y)).card + (neighbors F B z).card := by
    exact_mod_cast hineq
  simp only [wp, prune, hp, Finset.card_empty, Nat.cast_zero, zero_div, add_zero]
  linarith

end Representatives

end
end ChenLihWu.Certificate
