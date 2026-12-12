module

public import Certificate.Colorings

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

variable {F : FiniteGraph}

/-- Degree in an induced graph counts the neighbors lying in its vertex set. -/
theorem FiniteGraph.induced_degree (X : Finset F.Vertex) (v : X) :
    (F.induced X).graph.degree v = (neighbors F X v.val).card := by
  classical
  let e : (F.induced X).graph.neighborSet v ≃ ↥(neighbors F X v.val) :=
    ⟨fun w => ⟨w.val.val, Finset.mem_filter.mpr ⟨w.val.property, w.property⟩⟩,
      fun w => ⟨⟨w.val, (Finset.mem_filter.mp w.property).1⟩, (Finset.mem_filter.mp w.property).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  exact ((F.induced X).graph.card_neighborSet_eq_degree v).symm.trans
    ((Fintype.card_congr e).trans (Fintype.card_coe _))

theorem FiniteGraph.induced_maxDegree {X : Finset F.Vertex} {p : ℕ}
    (hd : ∀ v ∈ X, (neighbors F X v).card ≤ p) :
    maximumDegree (F.induced X).graph ≤ p := by
  classical
  exact (F.induced X).graph.maxDegree_le_of_forall_degree_le p (fun v =>
    (FiniteGraph.induced_degree X v).trans_le (hd v.val v.property))

theorem count_neighbors_mono {X Y : Finset F.Vertex} (h : X ⊆ Y) (v : F.Vertex) :
    (neighbors F X v).card ≤ (neighbors F Y v).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem count_neighbors_union {X Y : Finset F.Vertex} (hd : Disjoint X Y) (v : F.Vertex) :
    (neighbors F (X ∪ Y) v).card = (neighbors F X v).card + (neighbors F Y v).card := by
  have hd' : Disjoint (neighbors F X v) (neighbors F Y v) :=
    hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  simpa only [neighbors, Finset.filter_union] using Finset.card_union_of_disjoint hd'

theorem count_neighbors_sdiff {X Y : Finset F.Vertex} (hYX : Y ⊆ X) (v : F.Vertex) :
    (neighbors F X v).card = (neighbors F (X \ Y) v).card + (neighbors F Y v).card := by
  have hu : X \ Y ∪ Y = X := Finset.sdiff_union_of_subset hYX
  have h := count_neighbors_union (F := F) (Finset.disjoint_sdiff (s := Y) (t := X)).symm v
  rwa [hu] at h

/-- If a vertex sees at most one vertex of `X` and already sees one in `X.erase v`,
it cannot also see `v`. -/
theorem not_adj_of_neighbor_in_erase {X : Finset F.Vertex} {y v : F.Vertex}
    (hv : v ∈ X) (hsolo : (neighbors F X y).card ≤ 1)
    (hsee : ∃ z ∈ X.erase v, F.graph.Adj y z) : ¬ F.graph.Adj y v := by
  obtain ⟨z,hz,haz⟩ := hsee
  intro hav
  exact (Finset.mem_erase.mp hz).1 (Finset.card_le_one.mp hsolo z
    (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hz,haz⟩) v (Finset.mem_filter.mpr ⟨hv,hav⟩))

/-- Sum the weights on edges between two vertex sets, grouping by either endpoint. -/
theorem weighted_edge_count {M : Type*} [AddCommMonoid M] (F : FiniteGraph)
    (X B : Finset F.Vertex) (w : F.Vertex → M) :
    (∑ x ∈ X, ∑ y ∈ neighbors F B x, w y) = ∑ y ∈ B, ∑ _ ∈ neighbors F X y, w y := by
  simp only [neighbors, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
    if_congr (F.graph.adj_comm x y) rfl rfl

theorem edge_count (F : FiniteGraph) (X L : Finset F.Vertex) :
    ∑ x ∈ X, (neighbors F L x).card = ∑ v ∈ L, (neighbors F X v).card := by
  simpa using weighted_edge_count F X L (fun _ => (1 : ℕ))

/-- The vertices whose unique neighbor in `X` is `x` are precisely the neighbors
of `x` that see `X` only once. -/
theorem solo_neighbors_eq_filter {F : FiniteGraph} {X B : Finset F.Vertex}
    {x : F.Vertex} (hx : x ∈ X) :
    B.filter (fun y => neighbors F X y = {x}) =
      (neighbors F B x).filter (fun y => (neighbors F X y).card = 1) := by
  ext y
  constructor
  · intro h
    obtain ⟨hyB, hsolo⟩ := Finset.mem_filter.mp h
    have hxN : x ∈ neighbors F X y := hsolo.symm ▸ Finset.mem_singleton_self x
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hyB, (Finset.mem_filter.mp hxN).2.symm⟩,
      by rw [hsolo, Finset.card_singleton]⟩
  · intro h
    obtain ⟨hyN, hone⟩ := Finset.mem_filter.mp h
    obtain ⟨hyB, hxy⟩ := Finset.mem_filter.mp hyN
    have hxN : x ∈ neighbors F X y := Finset.mem_filter.mpr ⟨hx, hxy.symm⟩
    exact Finset.mem_filter.mpr ⟨hyB, (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hxN) (by simp [hone])).symm⟩

/-- If every vertex of `B` sees `X`, counting a sole neighbor twice gives
each vertex of `B` weight at least two. -/
theorem solo_neighbor_count {F : FiniteGraph} {X B : Finset F.Vertex}
    (hsee : ∀ y ∈ B, ∃ x ∈ X, F.graph.Adj y x) :
    2 * B.card ≤ ∑ x ∈ X, ((neighbors F B x).card +
      (B.filter (fun y => neighbors F X y = {x})).card) := by
  classical
  let w (y : F.Vertex) : ℕ := 1 + if (neighbors F X y).card = 1 then 1 else 0
  have receives (y : F.Vertex) (hy : y ∈ B) : 2 ≤ ∑ _ ∈ neighbors F X y, w y := by
    obtain ⟨x, hx, hyx⟩ := hsee y hy
    have hpos : 0 < (neighbors F X y).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hyx⟩⟩
    by_cases h : (neighbors F X y).card = 1
    · simp [w, h]
    · simp [w, h]
      omega
  calc
    2 * B.card = ∑ _ ∈ B, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ y ∈ B, ∑ _ ∈ neighbors F X y, w y := Finset.sum_le_sum receives
    _ = ∑ x ∈ X, ∑ y ∈ neighbors F B x, w y := (weighted_edge_count F X B w).symm
    _ = _ := Finset.sum_congr rfl fun x hx => by
      rw [solo_neighbors_eq_filter hx]
      simp [w, Finset.sum_add_distrib]

end
end ChenLihWu.Certificate
