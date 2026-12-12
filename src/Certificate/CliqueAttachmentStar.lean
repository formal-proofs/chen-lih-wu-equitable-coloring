module

public import Certificate.ClosedReach
public import Certificate.BicliqueExclusion

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open SimpleGraph
open scoped SimpleGraph

variable {F : FiniteGraph} {k s : ℕ}

theorem Minimal.degree_budget_of_neighbors (hm : Minimal k s F) (v : F.Vertex)
    {X Y : Finset F.Vertex} (hd : Disjoint X Y) (hX : ∀ u ∈ X, F.graph.Adj v u) :
    (neighbors F Y v).card + X.card ≤ k := by
  have he : Disjoint (neighbors F Y v) X := hd.symm.mono_left (Finset.filter_subset _ _)
  rw [← Finset.card_union_of_disjoint he]
  refine (Finset.card_le_card (t := neighbors F Finset.univ v) ?_).trans (hm.admissible.degree_bound v)
  intro x hx
  have h := (Finset.mem_union.mp hx).elim (fun h => (Finset.mem_filter.mp h).2) (hX x)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

theorem clique_iff_isClique {X : Finset F.Vertex} : Clique F X ↔ F.graph.IsClique (X : Set F.Vertex) :=
  ⟨fun h _ hx _ hy => h _ hx _ hy, fun h _ hx _ hy => h hx hy⟩

theorem Admissible.no_complete_copy (h : Admissible k F) :
    ¬ completeGraph (Fin (k+1)) ⊑ F.graph := by
  classical
  induction h with
  | connected F hc hd hK hB =>
    rintro ⟨f⟩
    let X := Finset.univ.map f.toEmbedding
    have hXi (i : Fin (k+1)) : f i ∈ X := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hX : X.card = k+1 := by simp [X]
    have hcl : Clique F X := clique_iff_isClique.mpr (isNClique_map_copy_top f).isClique
    have hdeg := (Admissible.connected F hc hd hK hB).degree_bound
    have hNs (x : F.Vertex) (hx : x ∈ X) : neighbors F Finset.univ x = X.erase x := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro y hy
        obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcl x hx y hy hne.symm⟩
      · rw [Finset.card_erase_of_mem hx,hX,Nat.add_sub_cancel]
        exact hdeg x
    have hsurj : Function.Surjective f := by
      intro v
      let i : Fin (k+1) := ⟨0,by omega⟩
      have hp := (reachable_iff_reflTransGen (G := F.graph) (f i) v).mp (hc (f i) v)
      have hv := (Directed.path_within F.graph.Adj (hXi i) (fun x hx y ha => by
        have hy : y ∈ neighbors F Finset.univ x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
        exact Finset.mem_of_mem_erase (hNs x hx ▸ hy)) hp).1
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hv
      exact ⟨j,hj⟩
    refine hK ⟨({toEquiv := Equiv.ofBijective f ⟨f.injective,hsurj⟩,map_rel_iff' := ?_} :
      completeGraph (Fin (k+1)) ≃g F.graph).symm⟩
    intro i j
    exact ⟨fun h he => h.ne (congrArg f he),fun h => f.toHom.map_adj h⟩
  | clique p hp =>
    rintro ⟨f⟩
    have he := Fintype.card_le_of_injective f f.injective
    change Fintype.card (Fin (k+1)) ≤ Fintype.card (Fin p) at he
    simp only [Fintype.card_fin] at he
    omega
  | @sum F H _ _ ihF ihH =>
    intro hcopy
    exact (contained_in_one_summand preconnected_top hcopy).elim ihF ihH
  | @induced F _ X ih =>
    rintro ⟨f⟩
    exact ih ⟨(Copy.induce F.graph (X : Set F.Vertex)).comp f⟩

theorem copy_of_clique {X : Finset F.Vertex} {n : ℕ} (hX : X.card = n) (h : Clique F X) :
    completeGraph (Fin n) ⊑ F.graph :=
  (not_cliqueFree_iff_top_isContained n).mp
    (fun hfree => hfree X ⟨clique_iff_isClique.mp h, hX⟩)

/-- A graph on the vertices left after deletion, with extra edges from one hub. -/
structure AddedStar (F : FiniteGraph) (Y : Finset F.Vertex) where
  hub : F.Vertex
  hub_mem : hub ∈ Y
  leaves : Finset F.Vertex
  leaves_sub : leaves ⊆ Y
  hub_notMem : hub ∉ leaves

namespace AddedStar

variable {Y : Finset F.Vertex} (A : AddedStar F Y)

def fromNeighbors (v : F.Vertex) (w : Y) (h : ¬ F.graph.Adj v w.val) :
    AddedStar F Y :=
  ⟨w.val,w.property,neighbors F Y v,Finset.filter_subset _ _,fun h' => h (Finset.mem_filter.mp h').2⟩

def graph : FiniteGraph :=
  ⟨Y,inferInstance,{
    Adj := fun x y => F.graph.Adj x.val y.val ∨
      (x.val = A.hub ∧ y.val ∈ A.leaves) ∨ (y.val = A.hub ∧ x.val ∈ A.leaves)
    symm := ⟨by intro x y h; exact h.elim (fun ha => Or.inl ha.symm) (fun z => Or.inr z.symm)⟩
    loopless := ⟨by
      intro x h
      rcases h with h | ⟨he,hm⟩ | ⟨he,hm⟩
      · exact h.ne rfl
      · exact A.hub_notMem (he ▸ hm)
      · exact A.hub_notMem (he ▸ hm)⟩ }⟩

theorem adj {x y : A.graph.Vertex} :
    A.graph.graph.Adj x y ↔ F.graph.Adj x.val y.val ∨
      (x.val = A.hub ∧ y.val ∈ A.leaves) ∨ (y.val = A.hub ∧ x.val ∈ A.leaves) := Iff.rfl

theorem adj_of_original {x y : A.graph.Vertex} (h : F.graph.Adj x.val y.val) :
    A.graph.graph.Adj x y := Or.inl h

theorem original_of_not_hub {x y : A.graph.Vertex}
    (hx : x.val ≠ A.hub) (hy : y.val ≠ A.hub) (h : A.graph.graph.Adj x y) :
    F.graph.Adj x.val y.val := by
  rcases A.adj.mp h with h | ⟨he,_⟩ | ⟨he,_⟩
  · exact h
  · exact (hx he).elim
  · exact (hy he).elim

theorem order : A.graph.order = Y.card := Fintype.card_coe Y

theorem degree_le {n : ℕ} (v : A.graph.Vertex)
    (hh : v.val = A.hub → (neighbors F Y v.val).card + A.leaves.card ≤ n)
    (hl : v.val ≠ A.hub → (neighbors F Y v.val).card + (if v.val ∈ A.leaves then 1 else 0) ≤ n) :
    A.graph.graph.degree v ≤ n := by
  classical
  let T := if v.val = A.hub then A.leaves else if v.val ∈ A.leaves then {A.hub} else ∅
  have hsub (u : A.graph.graph.neighborSet v) : u.val.val ∈ neighbors F Y v.val ∪ T := by
    rcases A.adj.mp u.property with h | ⟨he,hm⟩ | ⟨he,hm⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨u.val.property,h⟩)
    · exact Finset.mem_union_right _ (by rwa [show T = A.leaves from ite_eq_left he])
    · have hv : v.val ≠ A.hub := fun h => A.hub_notMem (h ▸ hm)
      exact Finset.mem_union_right _ (by simpa [T,hv,hm] using he)
  let f (u : A.graph.graph.neighborSet v) : (neighbors F Y v.val ∪ T : Finset F.Vertex) :=
    ⟨u.val.val,hsub u⟩
  have he := Fintype.card_le_of_injective f
    (fun _ _ h => Subtype.ext (Subtype.ext
      (congrArg (fun w : ↥(neighbors F Y v.val ∪ T) => w.val) h)))
  rw [A.graph.graph.card_neighborSet_eq_degree,Fintype.card_coe] at he
  apply he.trans ((Finset.card_union_le _ _).trans ?_)
  by_cases hv : v.val = A.hub
  · simpa [T,hv] using hh hv
  · by_cases ht : v.val ∈ A.leaves
    · simpa [T,hv,ht] using hl hv
    · simpa [T,hv,ht] using hl hv

/-- Replacing the deleted vertex by a star restores at most one lost edge at each leaf. -/
theorem fromNeighbors_degree_bound (hm : Minimal k s F) {X : Finset F.Vertex}
    (hXY : Disjoint X Y) {z : F.Vertex} (hz : z ∈ X) (w : Y) (hn : ¬ F.graph.Adj z w.val)
    (hHub : (neighbors F Y w.val).card + (neighbors F Y z).card ≤ k)
    (v : (fromNeighbors z w hn).graph.Vertex) : (fromNeighbors z w hn).graph.graph.degree v ≤ k := by
  let A := fromNeighbors z w hn
  apply A.degree_le v (fun h => h.symm ▸ hHub)
  intro _
  by_cases h : v.val ∈ A.leaves
  · have hvz : F.graph.Adj v.val z := (Finset.mem_filter.mp h).2.symm
    have hl := hm.degree_budget_of_neighbors v.val (hXY.mono_left (Finset.singleton_subset_iff.mpr hz))
      (fun u hu => (Finset.mem_singleton.mp hu).symm ▸ hvz)
    simpa [h] using hl
  · rw [ite_eq_right h,Nat.add_zero]
    exact (Finset.card_le_card (show neighbors F Y v.val ⊆ neighbors F Finset.univ v.val from
      Finset.filter_subset_filter _ (Finset.subset_univ Y))).trans (hm.admissible.degree_bound v.val)

theorem color_of_exclusions (hm : Minimal k s F) {t : ℕ} (hY : Y.card = k*t) (ht : t < s)
    (hd : ∀ v : A.graph.Vertex, A.graph.graph.degree v ≤ k)
    (hK : ¬ completeGraph (Fin (k+1)) ⊑ A.graph.graph)
    (hB : Odd k → ¬ completeBipartiteGraph (Fin k) (Fin k) ⊑ A.graph.graph) :
    ∃ g : A.graph.graph.Coloring (Fin k), ∀ c, (fiber g c).card = t := by
  have horder := A.order.trans hY
  obtain ⟨g,hg⟩ := FiniteGraph.equitable_of_smaller_order hm horder ht
    (A.graph.graph.maxDegree_le_of_forall_degree_le _ hd) hK hB
  exact ⟨g,equal_classes_of_divisible g hg horder⟩

def restrict (g : A.graph.graph.Coloring (Fin k)) : (F.induced Y).graph.Coloring (Fin k) :=
  g.comp ⟨id,A.adj_of_original⟩

theorem restrict_fiber (g : A.graph.graph.Coloring (Fin k)) (c : Fin k) :
    (fiber (A.restrict g) c).card = (fiber g c).card := rfl

/-- A low-degree hub cannot be in a new saturated component. -/
theorem color_of_low_hub (hm : Minimal k s F) {t : ℕ} (hY : Y.card = k*t) (ht : t < s)
    (hd : ∀ v : A.graph.Vertex, A.graph.graph.degree v ≤ k)
    (hh : A.graph.graph.degree ⟨A.hub,A.hub_mem⟩ < k) :
    ∃ g : A.graph.graph.Coloring (Fin k), ∀ c, (fiber g c).card = t := by
  classical
  -- Every copy of a k-regular graph avoids the hub, so all its edges are original.
  have originalCopy {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      (hreg : G.IsRegularOfDegree k) (f : Copy G A.graph.graph) : G ⊑ F.graph := by
    have away (v : V) : (f v).val ≠ A.hub := by
      intro he
      have hv : f v = ⟨A.hub, A.hub_mem⟩ := Subtype.ext he
      have hdegree := f.degree_le v
      rw [hreg v, hv] at hdegree
      exact (Nat.not_le_of_lt hh) hdegree
    exact ⟨⟨⟨fun v => (f v).val,
      fun {v w} e => A.original_of_not_hub (away v) (away w) (f.toHom.map_adj e)⟩,
      Subtype.val_injective.comp f.injective⟩⟩
  apply A.color_of_exclusions hm hY ht hd
  · rintro ⟨f⟩
    exact hm.admissible.no_complete_copy
      (originalCopy (fun v => by simp [complete_graph_degree]) f)
  · rintro ho ⟨f⟩
    exact hm.admissible.no_odd_complete_bipartite_copy ho
      (originalCopy (completeBipartite_regular k) f)

end AddedStar
end
end ChenLihWu.Certificate
