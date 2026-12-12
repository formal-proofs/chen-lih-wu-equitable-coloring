module

public import Certificate.SingleExit
public import Certificate.NeighborCounts

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

/-- Counting all neighbors agrees with graph-theoretic degree. -/
private theorem all_neighbors_card (F : FiniteGraph) (x : F.Vertex) :
    (neighbors F Finset.univ x).card = (F.graph.neighborSet x).ncard := by
  classical
  have h : ↑(neighbors F Finset.univ x) = F.graph.neighborSet x := by
    ext y
    simp [neighbors]
  rw [← h, Set.ncard_coe_finset]

theorem FiniteGraph.neighbors_card_le {p : ℕ} (F : FiniteGraph) (h : maximumDegree F.graph ≤ p)
    (v : F.Vertex) : (neighbors F Finset.univ v).card ≤ p := by
  classical
  rw [all_neighbors_card, ← Set.fintypeCard_eq_ncard, SimpleGraph.card_neighborSet_eq_degree]
  exact (F.graph.degree_le_maxDegree v).trans h

/-- The generated admissibility class preserves the degree bound. In a disjoint
sum the neighbors stay on their own side; induction of a graph can only remove edges. -/
theorem Admissible.degree_bound {F : FiniteGraph} {k : ℕ} (h : Admissible k F) :
    ∀ x, (neighbors F Finset.univ x).card ≤ k := by
  classical
  induction h with
  | connected F _ hd _ _ => exact F.neighbors_card_le hd
  | clique p hp =>
    intro x
    exact (Finset.card_le_univ _).trans (by
      rw [← Nat.card_eq_fintype_card]
      exact (Nat.card_fin p).trans_le hp.le)
  | @sum F H _ _ ihF ihH =>
    rintro (x | x) <;> erw [all_neighbors_card]
    · change ((F.graph ⊕g H.graph).neighborSet (.inl x)).ncard ≤ k
      rw [SimpleGraph.neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective,
        ← all_neighbors_card]
      exact ihF x
    · change ((F.graph ⊕g H.graph).neighborSet (.inr x)).ncard ≤ k
      rw [SimpleGraph.neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective,
        ← all_neighbors_card]
      exact ihH x
  | @induced F _ X ih =>
    intro x
    have hd := ih x.val
    rw [all_neighbors_card, ← Set.fintypeCard_eq_ncard, SimpleGraph.card_neighborSet_eq_degree] at hd ⊢
    exact ((SimpleGraph.Copy.induce F.graph (X : Set F.Vertex)).degree_le x).trans hd

theorem Almost.neighbor_partition {F : FiniteGraph} {k s : ℕ} (φ : Almost F k s)
    (x : F.Vertex) : (neighbors F φ.A x).card + (neighbors F φ.B x).card =
      (neighbors F Finset.univ x).card := by
  simpa only [Almost.B, Nat.add_comm] using
    (count_neighbors_sdiff (F := F) (Finset.subset_univ φ.A) x).symm

theorem Almost.cls_sub_A {F : FiniteGraph} {k s : ℕ} (φ : Almost F k s) (c : Fin k)
    (hc : c ∈ φ.accessible) : φ.cls c ⊆ φ.A := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc, by simpa [cls, fiber] using hx⟩

/-- Each seen class contained in a vertex set contributes a distinct neighbor there. -/
theorem Almost.card_le_neighbors_of_sees {F : FiniteGraph} {k s : ℕ}
    (φ : Almost F k s) (x : F.Vertex) (J : Finset (Fin k)) {X : Finset F.Vertex}
    (hsub : ∀ d ∈ J, φ.cls d ⊆ X)
    (hsee : ∀ d ∈ J, ∃ y ∈ φ.cls d, F.graph.Adj x y) : J.card ≤ (neighbors F X x).card := by
  have himage : J.image Option.some ⊆ (neighbors F X x).image φ.color := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨y, hy, hxy⟩ := hsee d hd
    exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hsub d hd hy, hxy⟩,
      by simpa [cls, fiber] using hy⟩
  rw [← Finset.card_image_of_injective J (Option.some_injective (Fin k))]
  exact (Finset.card_le_card himage).trans Finset.card_image_le

theorem Almost.card_le_neighbors_A_of_sees {F : FiniteGraph} {k s : ℕ}
    (φ : Almost F k s) (x : F.Vertex) (J : Finset (Fin k)) (hJ : J ⊆ φ.accessible)
    (hsee : ∀ d ∈ J, ∃ y ∈ φ.cls d, F.graph.Adj x y) : J.card ≤ (neighbors F φ.A x).card :=
  φ.card_le_neighbors_of_sees x J (fun d hd => φ.cls_sub_A d (hJ hd)) hsee

/-- Each accessible class seen from `x` uses one neighbor that cannot lie on the residual side. -/
theorem Almost.residual_degree_add_seen_le {F : FiniteGraph} {k s : ℕ}
    (φ : Almost F k s) (hm : Minimal k s F) (x : F.Vertex) (J : Finset (Fin k))
    (hJ : J ⊆ φ.accessible) (hsee : ∀ d ∈ J, ∃ y ∈ φ.cls d, F.graph.Adj x y) :
    J.card + (neighbors F φ.B x).card ≤ k := by
  calc
    _ ≤ (neighbors F φ.A x).card + (neighbors F φ.B x).card :=
      Nat.add_le_add_right (φ.card_le_neighbors_A_of_sees x J hJ hsee) _
    _ ≤ k := (φ.neighbor_partition x).trans_le (hm.admissible.degree_bound x)

private theorem SingleExit.outside_labels_card {F : FiniteGraph} {k s : ℕ} {S : State F k s}
    (R : SingleExit S) :
    (S.φ.accessible \ insert R.exit R.members).card + (R.members.card + 1) = S.φ.a := by
  have hsub := Finset.insert_subset R.exit_accessible R.accessible
  simpa only [Almost.a, Finset.card_insert_of_notMem R.exit_notMem] using
    Finset.card_sdiff_add_card_eq_card hsub

theorem SingleExit.member_sees_outside {F : FiniteGraph} {k s : ℕ} {S : State F k s}
    (R : SingleExit S) {c : Fin k} (hc : c ∈ R.members) {x : F.Vertex}
    (hx : x ∈ S.φ.cls c) {d : Fin k} (hd : d ∈ S.φ.accessible \ insert R.exit R.members) :
    ∃ y ∈ S.φ.cls d, F.graph.Adj x y := by
  obtain ⟨hdacc,hdout⟩ := Finset.mem_sdiff.mp hd
  have hdc : c ≠ d := by intro he; subst d; exact hdout (Finset.mem_insert_of_mem hc)
  have hdR : d ∉ R.members := fun h => hdout (Finset.mem_insert_of_mem h)
  by_contra! hn
  have he := R.unique_exit c hc d hdacc hdR ⟨hdc,x,hx,hn⟩
  exact hdout (he ▸ Finset.mem_insert_self R.exit R.members)

/-- Lemma 6.3(ii)'s residual degree estimate, proved from the unique exit. -/
theorem SingleExit.member_degree {F : FiniteGraph} {k s : ℕ} (hm : Minimal k s F)
    (S : State F k s) (R : SingleExit S) (c : Fin k) (hc : c ∈ R.members)
    (x : F.Vertex) (hx : x ∈ S.φ.cls c) :
    (neighbors F S.φ.B x).card ≤ S.φ.b + R.members.card + 1 := by
  classical
  let J := S.φ.accessible \ insert R.exit R.members
  have seen := S.φ.residual_degree_add_seen_le hm x J Finset.sdiff_subset
    (fun _ hd => R.member_sees_outside hc hx hd)
  have outside : J.card + (R.members.card + 1) = S.φ.a := R.outside_labels_card
  have palette := S.φ.a_add_b
  omega

/-- Equality leaves precisely the degree budget for the colors outside the
family and its exit. -/
theorem SingleExit.member_misses_at_degree {F : FiniteGraph} {k s : ℕ} {S : State F k s}
    (hm : Minimal k s F) (R : SingleExit S) {c : Fin k} (hc : c ∈ R.members)
    {x : F.Vertex} (hx : x ∈ S.φ.cls c)
    (hdeg : (neighbors F S.φ.B x).card = S.φ.b + R.members.card + 1)
    (d : Fin k) (hd : d ∈ insert R.exit R.members) (y : F.Vertex) (hy : y ∈ S.φ.cls d) :
    ¬ F.graph.Adj x y := by
  classical
  intro ha
  let J := S.φ.accessible \ insert R.exit R.members
  have hsub : insert R.exit R.members ⊆ S.φ.accessible :=
    Finset.insert_subset R.exit_accessible R.accessible
  have hn : d ∉ J := fun h => (Finset.mem_sdiff.mp h).2 hd
  have hJle := S.φ.residual_degree_add_seen_le hm x (insert d J)
    (Finset.insert_subset (hsub hd) Finset.sdiff_subset) (fun e he => by
      rcases Finset.mem_insert.mp he with rfl | he
      · exact ⟨y,hy,ha⟩
      · exact R.member_sees_outside hc hx he)
  rw [Finset.card_insert_of_notMem hn] at hJle
  have outside : J.card + (R.members.card + 1) = S.φ.a := R.outside_labels_card
  have palette := S.φ.a_add_b
  omega

end
end ChenLihWu.Certificate
