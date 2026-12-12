module

public import Certificate.CountGroup
public import Certificate.CountEndBlocks

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

variable {F : FiniteGraph}

def Misses (F : FiniteGraph) (X Y : Finset F.Vertex) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ¬ F.graph.Adj x y

namespace Misses

variable {X Y Z X' Y' : Finset F.Vertex}

theorem mono (h : Misses F X Y) (hX : X' ⊆ X) (hY : Y' ⊆ Y) : Misses F X' Y' :=
  fun x hx y hy => h x (hX hx) y (hY hy)

theorem symm (h : Misses F X Y) : Misses F Y X := fun y hy x hx ha => h x hx y hy ha.symm

theorem union_left (hX : Misses F X Z) (hY : Misses F Y Z) : Misses F (X ∪ Y) Z :=
  fun x hx y hy => (Finset.mem_union.mp hx).elim (fun h => hX x h y hy) (fun h => hY x h y hy)

theorem union_right (hX : Misses F X Y) (hY : Misses F X Z) : Misses F X (Y ∪ Z) :=
  (hX.symm.union_left hY.symm).symm

theorem empty_left (Y : Finset F.Vertex) : Misses F ∅ Y :=
  fun x h => (Finset.notMem_empty x h).elim

theorem empty_right (X : Finset F.Vertex) : Misses F X ∅ := (empty_left X).symm

end Misses

namespace Representatives

variable {b : ℕ} {B C : Finset F.Vertex}

def support (D : Representatives F b B C) : Finset F.Vertex :=
  D.singletons ∪ D.proposals ∪ D.blocks.biUnion id

def contactsUsed (D : Representatives F b B C) : Finset F.Vertex :=
  D.singletons ∪ D.proposals ∪ D.blocks.biUnion D.candidates

theorem singleton_support (D : Representatives F b B C) : D.singletons ⊆ D.support :=
  Finset.subset_union_left.trans Finset.subset_union_left

theorem proposal_support (D : Representatives F b B C) : D.proposals ⊆ D.support :=
  Finset.subset_union_right.trans Finset.subset_union_left

theorem block_support (D : Representatives F b B C) {Q : Finset F.Vertex} (hQ : Q ∈ D.blocks) :
    Q ⊆ D.support :=
  (Finset.subset_biUnion_of_mem id hQ).trans Finset.subset_union_right

theorem singleton_contactsUsed (D : Representatives F b B C) : D.singletons ⊆ D.contactsUsed :=
  Finset.subset_union_left.trans Finset.subset_union_left

theorem proposal_contactsUsed (D : Representatives F b B C) : D.proposals ⊆ D.contactsUsed :=
  Finset.subset_union_right.trans Finset.subset_union_left

theorem candidate_contactsUsed (D : Representatives F b B C) {Q : Finset F.Vertex} (hQ : Q ∈ D.blocks) :
    D.candidates Q ⊆ D.contactsUsed :=
  (Finset.subset_biUnion_of_mem D.candidates hQ).trans Finset.subset_union_right

theorem contactsUsed_subset_support (D : Representatives F b B C) : D.contactsUsed ⊆ D.support :=
  Finset.union_subset Finset.subset_union_left (Finset.biUnion_subset.mpr fun Q hQ =>
    (D.candidates_sub Q hQ).trans (D.block_support hQ))

def empty : Representatives F b B C where
  singletons := ∅
  blocks := ∅
  candidates := fun _ => ∅
  proposals := ∅
  singletons_sub := Finset.empty_subset _
  solo := by simp
  singletons_independent := by simp [Independent]
  block_sub := by simp
  block_card := by simp
  block_clique := by simp
  block_disjoint := by simp
  block_singletons := by simp
  block_boundary := by simp
  candidates_sub := by simp
  candidates_card := by simp
  candidates_miss_singletons := by simp
  candidates_miss_other := by simp
  proposals_sub := Finset.empty_subset _
  proposals_solo_disjoint := by simp
  proposals_blocks_disjoint := by simp
  proposals_degree := by simp
  proposals_miss_singletons := by simp
  proposals_miss_candidates := by simp

theorem empty_support : (empty : Representatives F b B C).support = ∅ := by
  simp [support,empty]

theorem empty_contactsUsed : (empty : Representatives F b B C).contactsUsed = ∅ := by
  simp [contactsUsed,empty]

theorem empty_wp : (empty : Representatives F b B C).wp = 0 := by
  simp [wp,empty]

/-- A row with only solo vertices and proposals. -/
def of_vertices (I W : Finset F.Vertex) (hI : I ⊆ B) (hW : W ⊆ B)
    (hsolo : ∀ x ∈ I, (neighbors F C x).card = 1)
    (hind : Independent F I) (hd : Disjoint W I)
    (hprop : ∀ x ∈ W, (neighbors F C x).card = 2) (hmiss : Misses F W I) :
    Representatives F b B C :=
  { (empty : Representatives F b B C) with
    singletons := I
    singletons_sub := hI
    solo := hsolo
    singletons_independent := hind
    block_singletons := by simp [empty]
    candidates_miss_singletons := by simp [empty]
    proposals := W
    proposals_sub := hW
    proposals_solo_disjoint := hd
    proposals_blocks_disjoint := by simp [empty]
    proposals_degree := hprop
    proposals_miss_singletons := hmiss
    proposals_miss_candidates := by simp [empty] }

def of_block (Q U : Finset F.Vertex) (hQ : Q ⊆ B) (hcard : Q.card = b) (hcl : Clique F Q)
    (hboundary : (∑ y ∈ Q, (neighbors F (B \ Q) y).card) ≤ if b = 2 then 0 else 1)
    (hU : U ⊆ Q) (hc : b - 1 ≤ U.card) : Representatives F b B C where
  singletons := ∅
  blocks := {Q}
  candidates := fun _ => U
  proposals := ∅
  singletons_sub := Finset.empty_subset _
  solo := by simp
  singletons_independent := by simp [Independent]
  block_sub := by intro R hR; rw [Finset.mem_singleton.mp hR]; exact hQ
  block_card := by intro R hR; rw [Finset.mem_singleton.mp hR]; exact hcard
  block_clique := by intro R hR; rw [Finset.mem_singleton.mp hR]; exact hcl
  block_disjoint := by simp [Set.PairwiseDisjoint]
  block_singletons := by simp
  block_boundary := by intro R hR; rw [Finset.mem_singleton.mp hR]; exact hboundary
  candidates_sub := by intro R hR; rw [Finset.mem_singleton.mp hR]; exact hU
  candidates_card := fun _ _ => hc
  candidates_miss_singletons := by simp
  candidates_miss_other := by simp
  proposals_sub := Finset.empty_subset _
  proposals_solo_disjoint := by simp
  proposals_blocks_disjoint := by simp
  proposals_degree := by simp
  proposals_miss_singletons := by simp
  proposals_miss_candidates := by simp

set_option maxHeartbeats 1000000 in
/-- Union of rows on disjoint reserved vertex sets, with no edges between
their actual candidates or proposed vertices. -/
theorem combine (D E : Representatives F b B C) (hb : 0 < b)
    (hdis : Disjoint D.support E.support) (hmiss : Misses F D.contactsUsed E.contactsUsed) :
    ∃ R : Representatives F b B C, R.support = D.support ∪ E.support ∧
      R.contactsUsed = D.contactsUsed ∪ E.contactsUsed ∧
      R.proposals = D.proposals ∪ E.proposals ∧ R.wp = D.wp + E.wp := by
  classical
  have hBlocks : Disjoint D.blocks E.blocks := Finset.disjoint_left.mpr fun Q hQ hQ' => by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < Q.card by rw [D.block_card Q hQ]; exact hb)
    exact Finset.disjoint_left.mp hdis (D.block_support hQ hx) (E.block_support hQ' hx)
  let pick (Q : Finset F.Vertex) := if Q ∈ D.blocks then D.candidates Q else E.candidates Q
  have hD (Q : Finset F.Vertex) (h : Q ∈ D.blocks) : pick Q = D.candidates Q := ite_eq_left h
  have hE (Q : Finset F.Vertex) (h : Q ∈ E.blocks) : pick Q = E.candidates Q :=
    ite_eq_right (fun h' => Finset.disjoint_left.mp hBlocks h' h)
  let R : Representatives F b B C := {
    singletons := D.singletons ∪ E.singletons
    blocks := D.blocks ∪ E.blocks
    candidates := pick
    proposals := D.proposals ∪ E.proposals
    singletons_sub := Finset.union_subset D.singletons_sub E.singletons_sub
    solo := fun x hx => (Finset.mem_union.mp hx).elim (D.solo x) (E.solo x)
    singletons_independent := D.singletons_independent.union E.singletons_independent
      (hmiss.mono D.singleton_contactsUsed E.singleton_contactsUsed)
    block_sub := fun Q hQ => (Finset.mem_union.mp hQ).elim (D.block_sub Q) (E.block_sub Q)
    block_card := fun Q hQ => (Finset.mem_union.mp hQ).elim (D.block_card Q) (E.block_card Q)
    block_clique := fun Q hQ => (Finset.mem_union.mp hQ).elim (D.block_clique Q) (E.block_clique Q)
    block_disjoint := fun Q hQ T hT hn => by
      rcases Finset.mem_union.mp hQ with hQ | hQ <;> rcases Finset.mem_union.mp hT with hT | hT
      · exact D.block_disjoint hQ hT hn
      · exact hdis.mono (D.block_support hQ) (E.block_support hT)
      · exact hdis.symm.mono (E.block_support hQ) (D.block_support hT)
      · exact E.block_disjoint hQ hT hn
    block_singletons := fun Q hQ => by
      apply Finset.disjoint_union_right.mpr
      rcases Finset.mem_union.mp hQ with hQ | hQ
      · exact ⟨D.block_singletons Q hQ,hdis.mono (D.block_support hQ) E.singleton_support⟩
      · exact ⟨hdis.symm.mono (E.block_support hQ) D.singleton_support,E.block_singletons Q hQ⟩
    block_boundary := fun Q hQ => (Finset.mem_union.mp hQ).elim (D.block_boundary Q) (E.block_boundary Q)
    candidates_sub := fun Q hQ => by
      rcases Finset.mem_union.mp hQ with hQ | hQ
      · rw [hD Q hQ]; exact D.candidates_sub Q hQ
      · rw [hE Q hQ]; exact E.candidates_sub Q hQ
    candidates_card := fun Q hQ => by
      rcases Finset.mem_union.mp hQ with hQ | hQ
      · rw [hD Q hQ]; exact D.candidates_card Q hQ
      · rw [hE Q hQ]; exact E.candidates_card Q hQ
    candidates_miss_singletons := fun Q hQ x hx y hy => by
      rcases Finset.mem_union.mp hQ with hQ | hQ
      · rw [hD Q hQ] at hx
        exact (Finset.mem_union.mp hy).elim (D.candidates_miss_singletons Q hQ x hx y)
          (fun hy => hmiss x (D.candidate_contactsUsed hQ hx) y (E.singleton_contactsUsed hy))
      · rw [hE Q hQ] at hx
        exact (Finset.mem_union.mp hy).elim
          (fun hy => hmiss.symm x (E.candidate_contactsUsed hQ hx) y (D.singleton_contactsUsed hy))
          (E.candidates_miss_singletons Q hQ x hx y)
    candidates_miss_other := fun Q hQ T hT hn x hx y hy => by
      rcases Finset.mem_union.mp hQ with hQ | hQ <;> rcases Finset.mem_union.mp hT with hT | hT
      · rw [hD Q hQ] at hx
        rw [hD T hT] at hy
        exact D.candidates_miss_other Q hQ T hT hn x hx y hy
      · rw [hD Q hQ] at hx
        rw [hE T hT] at hy
        exact hmiss x (D.candidate_contactsUsed hQ hx) y (E.candidate_contactsUsed hT hy)
      · rw [hE Q hQ] at hx
        rw [hD T hT] at hy
        exact hmiss.symm x (E.candidate_contactsUsed hQ hx) y (D.candidate_contactsUsed hT hy)
      · rw [hE Q hQ] at hx
        rw [hE T hT] at hy
        exact E.candidates_miss_other Q hQ T hT hn x hx y hy
    proposals_sub := Finset.union_subset D.proposals_sub E.proposals_sub
    proposals_solo_disjoint := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨D.proposals_solo_disjoint,hdis.mono D.proposal_support E.singleton_support⟩,
      Finset.disjoint_union_right.mpr ⟨hdis.symm.mono E.proposal_support D.singleton_support,
        E.proposals_solo_disjoint⟩⟩
    proposals_blocks_disjoint := fun Q hQ => by
      apply Finset.disjoint_union_left.mpr
      rcases Finset.mem_union.mp hQ with hQ | hQ
      · exact ⟨D.proposals_blocks_disjoint Q hQ,hdis.symm.mono E.proposal_support (D.block_support hQ)⟩
      · exact ⟨hdis.mono D.proposal_support (E.block_support hQ),E.proposals_blocks_disjoint Q hQ⟩
    proposals_degree := fun x hx => (Finset.mem_union.mp hx).elim (D.proposals_degree x) (E.proposals_degree x)
    proposals_miss_singletons := fun x hx y hy => by
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · exact D.proposals_miss_singletons x hx y hy
      · exact hmiss x (D.proposal_contactsUsed hx) y (E.singleton_contactsUsed hy)
      · exact hmiss.symm x (E.proposal_contactsUsed hx) y (D.singleton_contactsUsed hy)
      · exact E.proposals_miss_singletons x hx y hy
    proposals_miss_candidates := fun x hx Q hQ y hy => by
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hQ with hQ | hQ
      · rw [hD Q hQ] at hy; exact D.proposals_miss_candidates x hx Q hQ y hy
      · rw [hE Q hQ] at hy
        exact hmiss x (D.proposal_contactsUsed hx) y (E.candidate_contactsUsed hQ hy)
      · rw [hD Q hQ] at hy
        exact hmiss.symm x (E.proposal_contactsUsed hx) y (D.candidate_contactsUsed hQ hy)
      · rw [hE Q hQ] at hy; exact E.proposals_miss_candidates x hx Q hQ y hy }
  refine ⟨R,?_,?_,rfl,?_⟩
  · simp only [R, support, Finset.union_biUnion]
    ac_rfl
  · simp only [R, contactsUsed, Finset.union_biUnion]
    rw [Finset.biUnion_congr rfl hD, Finset.biUnion_congr rfl hE]
    ac_rfl
  · unfold wp
    change (↑(D.singletons ∪ E.singletons).card : ℚ) + ↑(D.blocks ∪ E.blocks).card +
      ↑(D.proposals ∪ E.proposals).card / _ = _
    rw [Finset.card_union_of_disjoint (hdis.mono D.singleton_support E.singleton_support),
      Finset.card_union_of_disjoint hBlocks,
      Finset.card_union_of_disjoint (hdis.mono D.proposal_support E.proposal_support)]
    push_cast
    ring

end Representatives

end
end ChenLihWu.Certificate
