module

public import Certificate.ExceptionWalk

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open SimpleGraph

variable {F : FiniteGraph} {k s a b : ℕ}

def TriangleFreeEdge (F : FiniteGraph) (x y : F.Vertex) : Prop :=
  F.graph.Adj x y ∧ ∀ z, F.graph.Adj x z → ¬ F.graph.Adj y z

theorem TriangleFreeEdge.symm {x y : F.Vertex} (h : TriangleFreeEdge F x y) :
    TriangleFreeEdge F y x := ⟨h.1.symm,fun v hv hu => h.2 v hu hv⟩

/-- An edge with no common neighbor cannot end in a clique of at least two neighbors. -/
theorem TriangleFreeEdge.not_mem_clique {u w : F.Vertex} (h : TriangleFreeEdge F u w)
    {X : Finset F.Vertex} (hc : 1 < X.card) (hX : Clique F X)
    (hadj : ∀ z ∈ X, F.graph.Adj u z) : w ∉ X := by
  intro hw
  obtain ⟨z, hz, hzw⟩ := Finset.exists_mem_ne hc w
  exact h.2 z (hadj z hz) (hX w hw z hz hzw.symm)

def reachableSet (F : FiniteGraph) (y : F.Vertex) :=
  Finset.univ.filter (fun z => F.graph.Reachable y z)

theorem mem_reachableSet {y z : F.Vertex} :
    z ∈ reachableSet F y ↔ F.graph.Reachable y z := by simp [reachableSet]

theorem reachableSet_closed {y u v : F.Vertex} (hu : u ∈ reachableSet F y)
    (h : F.graph.Adj u v) : v ∈ reachableSet F y :=
  mem_reachableSet.mpr ((mem_reachableSet.mp hu).trans h.reachable)

theorem ReachOn.reachable {X : Finset F.Vertex} {u v : F.Vertex} (h : ReachOn F X u v) :
    F.graph.Reachable u v := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  exact Relation.ReflTransGen.mono (fun _ _ h => h.2.2) _ _ h

/-- The second half of an exceptional site's neighborhood is either a clique
or the opposite shore of a residual biclique with no triangle on its edges. -/
structure NeighborhoodSplit (F : FiniteGraph) (a b : ℕ) (v : F.Vertex) where
  first : Finset F.Vertex
  second : Finset F.Vertex
  first_card : first.card = a
  second_card : second.card = b
  disjoint : Disjoint first second
  cover : neighbors F Finset.univ v = first ∪ second
  clique : Clique F first
  separate : ∀ x ∈ first, ∀ y ∈ second, ¬ F.graph.Adj x y
  other : Clique F second ∨ ∃ (Q : Finset F.Vertex) (K : BicliqueOn F b Q),
    v ∈ K.left ∧ second = K.right ∧
      (∀ x ∈ K.left, ∀ y ∈ K.right, TriangleFreeEdge F x y) ∧
      ∀ w ∈ Q, F.graph.Reachable v w

namespace ExceptionalPosition

variable {v : F.Vertex} (P : ExceptionalPosition F k s v)

theorem triangleFree_cross (hm : Minimal k s F) (K : BicliqueOn F P.φ.b P.Q)
    {u w : F.Vertex} (hu : u ∈ K.left) (hw : w ∈ K.right) : TriangleFreeEdge F u w := by
  let U := P.atSite hm (K.left_sub hu)
  refine ⟨K.cross u hu w hw,?_⟩
  intro t ht hwt
  by_cases htA : t ∈ P.φ.A
  · exact U.separates hm (Finset.mem_filter.mpr ⟨htA,ht⟩)
      (Finset.mem_erase.mpr ⟨(K.cross u hu w hw).ne.symm,K.right_sub hw⟩) hwt.symm
  · have htB : t ∈ P.φ.B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,htA⟩
    have htQ := P.component.closed u (K.left_sub hu) t htB ht
    have ht' : t ∈ K.right := by
      rw [← K.cover] at htQ
      exact (Finset.mem_union.mp htQ).resolve_left (fun h => K.left_independent u hu t h ht)
    exact K.right_independent w hw t ht' hwt

theorem split (hm : Minimal k s F) :
    ∃ N : NeighborhoodSplit F P.φ.a P.φ.b v, N.first = neighbors F P.φ.A v := by
  obtain ⟨ha,hb,hd,hcover,hcl,hsep,h⟩ := P.local_shape hm
  refine ⟨⟨_,_,ha,hb,hd,hcover,hcl,hsep,?_⟩,rfl⟩
  rcases h with h | ⟨K,hv,he⟩
  · exact Or.inl h
  · exact Or.inr ⟨P.Q,K,hv,he,fun _ hu _ hw => P.triangleFree_cross hm K hu hw,
      fun w hw => (P.component.connected v P.site w hw).reachable⟩

end ExceptionalPosition

def MaximalCliqueOn (F : FiniteGraph) (Q : Finset F.Vertex) : Prop :=
  Maximal (Clique F) Q

/-- A nonempty clique separated from the rest of a vertex's neighbors
forms a maximal clique together with that vertex. -/
private theorem maximal_clique_of_side {v : F.Vertex} {X Y : Finset F.Vertex}
    (hX : Clique F X) (hne : X.Nonempty) (hadj : ∀ x ∈ X, F.graph.Adj v x)
    (hcover : ∀ x, F.graph.Adj v x → x ∈ X ∨ x ∈ Y)
    (hsep : ∀ x ∈ X, ∀ y ∈ Y, ¬ F.graph.Adj x y) : MaximalCliqueOn F (insert v X) := by
  refine ⟨clique_insert_of_adjacent hX hadj, ?_⟩
  intro E hE hsub y hy
  by_contra hyOut
  have sees (x : F.Vertex) (hx : x ∈ insert v X) : F.graph.Adj x y :=
    hE x (hsub hx) y hy (fun he => hyOut (he ▸ hx))
  obtain ⟨x, hx⟩ := hne
  exact (hcover y (sees v (Finset.mem_insert_self _ _))).elim
    (fun hyX => hyOut (Finset.mem_insert_of_mem hyX))
    (fun hyY => hsep x hx y hyY (sees x (Finset.mem_insert_of_mem hx)))

/-- A clique contained in the union of two separated vertex sets lies on one side. -/
private theorem clique_subset_one_side {D X Y : Finset F.Vertex} (hD : Clique F D)
    (hsub : D ⊆ X ∪ Y) (hdis : Disjoint X Y)
    (hsep : ∀ x ∈ X, ∀ y ∈ Y, ¬ F.graph.Adj x y) : D ⊆ X ∨ D ⊆ Y := by
  by_cases hx : ∃ x ∈ D, x ∈ X
  · obtain ⟨x, hxD, hxX⟩ := hx
    left
    intro y hyD
    apply (Finset.mem_union.mp (hsub hyD)).resolve_right
    intro hyY
    exact hsep x hxX y hyY (hD x hxD y hyD (fun he =>
      Finset.disjoint_left.mp hdis hxX (he.symm ▸ hyY)))
  · exact Or.inr fun y hy => (Finset.mem_union.mp (hsub hy)).resolve_left (fun h => hx ⟨y, hy, h⟩)

namespace NeighborhoodSplit

variable {v : F.Vertex} (N : NeighborhoodSplit F a b v)

theorem first_adj {w : F.Vertex} (hw : w ∈ N.first) : F.graph.Adj v w :=
  (Finset.mem_filter.mp (N.cover.symm ▸ Finset.mem_union_left N.second hw)).2

theorem second_adj {w : F.Vertex} (hw : w ∈ N.second) : F.graph.Adj v w :=
  (Finset.mem_filter.mp (N.cover.symm ▸ Finset.mem_union_right N.first hw)).2

theorem mem_union_of_adj {w : F.Vertex} (hw : F.graph.Adj v w) : w ∈ N.first ∪ N.second :=
  N.cover ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩

theorem not_mem_first : v ∉ N.first := fun h => (N.first_adj h).ne rfl
theorem not_mem_second : v ∉ N.second := fun h => (N.second_adj h).ne rfl

theorem card_first_insert : (insert v N.first).card = a+1 := by
  rw [Finset.card_insert_of_notMem N.not_mem_first,N.first_card]

theorem card_second_insert : (insert v N.second).card = b+1 := by
  rw [Finset.card_insert_of_notMem N.not_mem_second,N.second_card]

theorem first_maximal (ha : 0 < a) : MaximalCliqueOn F (insert v N.first) :=
  maximal_clique_of_side N.clique (Finset.card_pos.mp (N.first_card.symm ▸ ha))
    (fun _ => N.first_adj) (fun _ h => Finset.mem_union.mp (N.mem_union_of_adj h)) N.separate

theorem second_maximal (hb : 0 < b) (hcl : Clique F N.second) :
    MaximalCliqueOn F (insert v N.second) :=
  maximal_clique_of_side hcl (Finset.card_pos.mp (N.second_card.symm ▸ hb))
    (fun _ => N.second_adj) (fun _ h => (Finset.mem_union.mp (N.mem_union_of_adj h)).symm)
    (fun x hx y hy h => N.separate y hy x hx h.symm)

theorem large_clique_cases {D : Finset F.Vertex} (hcl : MaximalCliqueOn F D)
    (hv : v ∈ D) (hcard : 3 ≤ D.card) :
    D = insert v N.first ∨ (D = insert v N.second ∧ Clique F N.second) := by
  have herase : Clique F (D.erase v) := fun x hx y hy =>
    hcl.1 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
  have hsub : D.erase v ⊆ N.first ∪ N.second := fun z hz =>
    N.mem_union_of_adj (hcl.1 v hv z (Finset.mem_of_mem_erase hz) (Finset.mem_erase.mp hz).1.symm)
  have eq_side {X : Finset F.Vertex} (hX : Clique F X)
      (hadj : ∀ x ∈ X, F.graph.Adj v x) (hDX : D.erase v ⊆ X) : D = insert v X := by
    apply Maximal.eq_of_le hcl (clique_insert_of_adjacent hX hadj)
    simpa only [Finset.insert_erase hv] using Finset.insert_subset_insert v hDX
  rcases clique_subset_one_side herase hsub N.disjoint N.separate with h | h
  · exact Or.inl (eq_side N.clique (fun _ => N.first_adj) h)
  · have second_clique : Clique F N.second := by
      rcases N.other with hc | ⟨_, K, _, he, _, _⟩
      · exact hc
      · have hpos : 1 < (D.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
        obtain ⟨u, hu, w, hw, hne⟩ := Finset.one_lt_card.mp hpos
        exact (K.right_independent u (he ▸ h hu) w (he ▸ h hw) (herase u hu w hw hne)).elim
    exact Or.inr ⟨eq_side second_clique (fun _ => N.second_adj) h, second_clique⟩

theorem large_clique_unique (ha : 3 ≤ a) (hne : a ≠ b)
    {D : Finset F.Vertex} (hcl : MaximalCliqueOn F D) (hv : v ∈ D) (hcard : D.card = a+1) :
    D = insert v N.first := by
  rcases N.large_clique_cases hcl hv (by omega) with h | ⟨h,_⟩
  · exact h
  · have hc := N.card_second_insert
    rw [h] at hcard
    exact (hne (by omega)).elim

theorem triangleFree_subset_second (ha : 2 ≤ a) {w : F.Vertex} (hw : TriangleFreeEdge F v w) :
    w ∈ N.second := (Finset.mem_union.mp (N.mem_union_of_adj hw.1)).resolve_left
      (TriangleFreeEdge.not_mem_clique hw (by rw [N.first_card]; omega) N.clique (fun _ => N.first_adj))

end NeighborhoodSplit
end
end ChenLihWu.Certificate
