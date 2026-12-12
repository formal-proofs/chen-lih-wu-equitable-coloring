module

public import Certificate.CliqueAttachmentBipartite
public import Certificate.CliqueAttachmentExtension

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open SimpleGraph
open scoped BigOperators

variable {F : FiniteGraph} {k s : ℕ}

theorem clique_insert_of_adjacent {Q : Finset F.Vertex} {x : F.Vertex} (hQ : Clique F Q)
    (hx : ∀ y ∈ Q, F.graph.Adj x y) : Clique F (insert x Q) := by
  rw [clique_iff_isClique, Finset.coe_insert, isClique_insert]
  exact ⟨clique_iff_isClique.mp hQ, fun y hy _ => hx y hy⟩

theorem Minimal.outside_clique_degree (hm : Minimal k s F) {X : Finset F.Vertex}
    (hX : X.card = k) (hcl : Clique F X) {v : F.Vertex} (hv : v ∈ X) :
    (neighbors F (Finset.univ \ X) v).card ≤ 1 := by
  have hd : Disjoint (X.erase v) (Finset.univ \ X) :=
    Finset.disjoint_sdiff.mono_left (Finset.erase_subset _ _)
  have hb := hm.degree_budget_of_neighbors v hd
    (fun u hu => hcl v hv u (Finset.mem_of_mem_erase hu) (Finset.mem_erase.mp hu).1.symm)
  rw [Finset.card_erase_of_mem hv,hX] at hb
  omega

theorem AddedStar.hub_available {Y : Finset F.Vertex} (A : AddedStar F Y)
    (g : A.graph.graph.Coloring (Fin k)) {v : F.Vertex}
    (h : neighbors F Y v ⊆ A.leaves) :
    g ⟨A.hub,A.hub_mem⟩ ∈ availableColors (A.restrict g) v := by
  apply (mem_availableColors _ _ _).mpr
  intro u hu he
  have hm := h (Finset.mem_filter.mpr ⟨u.property,hu⟩)
  exact g.valid (A.adj.mpr (Or.inr (Or.inr ⟨rfl,hm⟩))) he

theorem available_union_of_empty_neighbors {X Y : Finset F.Vertex}
    (g : (F.induced Y).graph.Coloring (Fin k)) (x : X)
    (h : (neighbors F Y x.val).card = 0) :
    (Finset.univ : Finset X).biUnion (fun u => availableColors g u.val) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro c
  refine Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,(mem_availableColors _ _ _).mpr ?_⟩
  intro w hw
  have he : w.val ∈ neighbors F Y x.val := Finset.mem_filter.mpr ⟨w.property,hw⟩
  exact (Finset.notMem_empty _ (Finset.card_eq_zero.mp h ▸ he)).elim

theorem available_union_of_port {X Y : Finset F.Vertex}
    (g : (F.induced Y).graph.Coloring (Fin k)) (x z : X) (w : Y)
    (h : neighbors F Y x.val = {w.val}) (hAvail : g w ∈ availableColors g z.val) :
    (Finset.univ : Finset X).biUnion (fun u => availableColors g u.val) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro c
  by_cases hc : c = g w
  · exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,hc.symm ▸ hAvail⟩
  refine Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,(mem_availableColors _ _ _).mpr ?_⟩
  intro u hu he
  have hv : u.val ∈ neighbors F Y x.val := Finset.mem_filter.mpr ⟨u.property,hu⟩
  have hu' : u = w := Subtype.ext (Finset.mem_singleton.mp (h ▸ hv))
  exact hc (he.symm.trans (congrArg g hu'))

set_option maxHeartbeats 800000 in
/-- Proposition 6's near-clique case. When one endpoint of the missing edge
is kept, its new degree is at most two. -/
private theorem Minimal.excludes_near_complete (hm : Minimal k s F) (hk : 3 ≤ k)
    (Q : Finset F.Vertex) (hQ : Q.card + 1 = k) (hcl : Clique F Q)
    (x y : F.Vertex) (hx : x ∉ Q) (hy : y ∉ Q) (hne : x ≠ y) (hn : ¬ F.graph.Adj x y)
    (hAdjX : ∀ z ∈ Q, F.graph.Adj x z) (hAdjY : ∀ z ∈ Q, F.graph.Adj y z) : False := by
  classical
  let X := insert x Q
  let Y := Finset.univ \ X
  have hX : X.card = k := by rw [Finset.card_insert_of_notMem hx]; omega
  have hxX : x ∈ X := Finset.mem_insert_self _ _
  have hyX : y ∉ X := by simpa [X,hne.symm] using hy
  let w : Y := ⟨y,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hyX⟩⟩
  let A := AddedStar.fromNeighbors x w hn
  have hXY : Disjoint X Y := Finset.disjoint_sdiff
  have hXcl : Clique F X := clique_insert_of_adjacent hcl hAdjX
  have hxBud : (neighbors F Y x).card ≤ 1 := hm.outside_clique_degree hX hXcl hxX
  have hyBud : (neighbors F Y y).card ≤ 1 := by
    have h := hm.degree_budget_of_neighbors y (hXY.mono_left (Finset.subset_insert x Q)) hAdjY
    omega
  have hd : (neighbors F Y A.hub).card + A.leaves.card ≤ 2 := by
    change (neighbors F Y y).card + (neighbors F Y x).card ≤ 2
    omega
  have hDeg := AddedStar.fromNeighbors_degree_bound hm hXY hxX w hn (hd.trans (by omega))
  have hHub : A.graph.graph.degree ⟨A.hub,A.hub_mem⟩ < k :=
    (A.degree_le _ (fun _ => hd) (fun h => (h rfl).elim)).trans_lt (by omega)
  have ⟨hY,hs⟩ := hm.complement_card hX
  obtain ⟨g,hg⟩ := A.color_of_low_hub hm hY (by omega) hDeg hHub
  let f := A.restrict g
  apply hm.bad
  refine hm.extend_rainbow hX f (fun c => (A.restrict_fiber g c).trans (hg c)) ?_
  apply hall_of_large_lists hX _
  · intro v
    have hn : (neighbors F Y v.val).card ≤ 1 := hm.outside_clique_degree hX hXcl v.property
    have hb := availableColors_card f v.val
    omega
  · obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < Q.card by omega)
    have hzX : z ∈ X := Finset.mem_insert_of_mem hz
    have hcard := hm.outside_clique_degree hX hXcl hzX
    have hwN : y ∈ neighbors F Y z := Finset.mem_filter.mpr ⟨w.property,(hAdjY z hz).symm⟩
    have he : neighbors F Y z = {y} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hwN) (by simpa using hcard)).symm
    exact available_union_of_port f ⟨z,hzX⟩ ⟨x,hxX⟩ w he
      (A.hub_available g (Finset.Subset.refl A.leaves))

/-- Project a clique in the augmented graph to its vertices in the original graph. -/
private theorem AddedStar.vertices_of_complete_copy {Y : Finset F.Vertex} (A : AddedStar F Y)
    {n : ℕ} (hcopy : completeGraph (Fin n) ⊑ A.graph.graph) :
    ∃ W : Finset F.Vertex, W.card = n ∧ ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
      F.graph.Adj u v ∨ (u = A.hub ∧ v ∈ A.leaves) ∨ (v = A.hub ∧ u ∈ A.leaves) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, A.graph.graph.IsNClique n S := not_forall_not.mp hcopy.not_cliqueFree
  let project : A.graph.Vertex ↪ F.Vertex := .subtype _
  refine ⟨S.map project, (Finset.card_map _).trans hS.card_eq, ?_⟩
  intro u hu v hv hne
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
  exact A.adj.mp (hS.isClique ha hb (fun he => hne (congrArg project he)))

set_option maxHeartbeats 800000 in
private theorem AddedStar.no_complete_with_one_leaf {Y : Finset F.Vertex} (A : AddedStar F Y)
    (hm : Minimal k s F) (hk : 3 ≤ k) (hA : A.leaves.card ≤ 1) :
    ¬ completeGraph (Fin (k+1)) ⊑ A.graph.graph := by
  classical
  intro hcopy
  obtain ⟨W, hW, hAdj⟩ := A.vertices_of_complete_copy hcopy
  by_cases hcl : Clique F W
  · exact hm.admissible.no_complete_copy (copy_of_clique hW hcl)
  have hn : ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ¬ F.graph.Adj x y := by
    by_contra! h
    exact hcl (fun x hx y hy hne => h x hx y hy hne)
  obtain ⟨x,hx,y,hy,hxy,hn⟩ := hn
  obtain ⟨z,hz,hzA,hw,hn'⟩ :
      ∃ z ∈ W, z ∈ A.leaves ∧ A.hub ∈ W ∧ ¬ F.graph.Adj A.hub z := by
    rcases (hAdj x hx y hy hxy).resolve_left hn with ⟨he,hm⟩ | ⟨he,hm⟩
    · exact ⟨y,hy,hm,he ▸ hx,he ▸ hn⟩
    · exact ⟨x,hx,hm,he ▸ hy,fun h => hn (he.symm ▸ h.symm)⟩
  let Q := (W.erase A.hub).erase z
  have hCore (u : F.Vertex) (hu : u ∈ Q) : u ∈ W ∧ u ≠ z ∧ u ≠ A.hub := by
    obtain ⟨a,b⟩ := Finset.mem_erase.mp hu
    obtain ⟨c,d⟩ := Finset.mem_erase.mp b
    exact ⟨d,a,c⟩
  have hcz : z ≠ A.hub := fun he => A.hub_notMem (he ▸ hzA)
  have hQc : Q.card + 1 = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcz,hz⟩),
      Finset.card_erase_of_mem hw,hW]
    omega
  have hQA (u : F.Vertex) (hu : u ∈ Q) (v : F.Vertex) (hv : v ∈ W) (hne : u ≠ v) :
      F.graph.Adj u v := by
    obtain ⟨huW,hnz,hnu⟩ := hCore u hu
    rcases hAdj u huW v hv hne with h | ⟨h,_⟩ | ⟨_,h⟩
    · exact h
    · exact (hnu h).elim
    · exact (hnz (Finset.card_le_one.mp hA u h z hzA)).elim
  exact hm.excludes_near_complete hk Q hQc
    (fun u hu v hv hne => hQA u hu v (hCore v hv).1 hne)
    A.hub z (fun hu => (hCore _ hu).2.2 rfl) (fun hu => (hCore _ hu).2.1 rfl) hcz.symm hn'
    (fun u hu => (hQA u hu A.hub hw (hCore _ hu).2.2).symm)
    (fun u hu => (hQA u hu z hz (hCore _ hu).2.1).symm)

theorem Minimal.no_palette_clique (hm : Minimal k s F)
    (X : Finset F.Vertex) (hX : X.card = k) (hcl : Clique F X) : False := by
  classical
  have hk := hm.palette_ge
  let Y := Finset.univ \ X
  have ⟨hY,hs⟩ := hm.complement_card hX
  have hbd (v : X) : (neighbors F Y v.val).card ≤ 1 := hm.outside_clique_degree hX hcl v.property
  have hHall (g : (F.induced Y).graph.Coloring (Fin k))
      (h : (Finset.univ : Finset X).biUnion (fun u => availableColors g u.val) = Finset.univ) :
      ∀ U : Finset X, U.card ≤ (U.biUnion (fun v => availableColors g v.val)).card := by
    apply hall_of_large_lists hX _ _ h
    intro v
    have hB := availableColors_card g v.val
    have hD := hbd v
    omega
  by_cases h : ∃ v : X, (neighbors F Y v.val).card = 0
  · obtain ⟨v,hv⟩ := h
    obtain ⟨g,hg⟩ := hm.color_induced hY (by omega : s-1 < s)
    exact hm.bad (hm.extend_rainbow hX g hg (hHall g (available_union_of_empty_neighbors g v hv)))
  have hone (v : X) : (neighbors F Y v.val).card = 1 := by
    have h0 : (neighbors F Y v.val).card ≠ 0 := fun he => h ⟨v,he⟩
    have h1 := hbd v
    omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
  let u : X := ⟨y,hy⟩
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp (hone u)
  have hwN : w ∈ neighbors F Y y := hw.symm ▸ Finset.mem_singleton_self _
  let w' : Y := ⟨w,(Finset.mem_filter.mp hwN).1⟩
  have hwX : w ∉ X := (Finset.mem_sdiff.mp w'.property).2
  have ht : ∃ z ∈ X, ¬ F.graph.Adj z w := by
    by_contra! ht
    have hW : (insert w X).card = k + 1 := by rw [Finset.card_insert_of_notMem hwX,hX,Nat.add_comm]
    exact hm.admissible.no_complete_copy
      (copy_of_clique hW (clique_insert_of_adjacent hcl (fun z hz => (ht z hz).symm)))
  obtain ⟨z,hz,hn⟩ := ht
  let A := AddedStar.fromNeighbors z w' hn
  have hXY : Disjoint X Y := Finset.disjoint_sdiff
  have hHub : (neighbors F Y A.hub).card + A.leaves.card ≤ k := by
    have hb := hm.degree_budget_of_neighbors w (hXY.mono_left (Finset.singleton_subset_iff.mpr hy))
      (fun v hv => (Finset.mem_singleton.mp hv).symm ▸ (Finset.mem_filter.mp hwN).2.symm)
    have hL := hone ⟨z,hz⟩
    simpa [A,AddedStar.fromNeighbors,hL] using hb
  have hLeaves : A.leaves.card ≤ 1 := by exact hbd ⟨z,hz⟩
  obtain ⟨g,hg⟩ := A.color_of_exclusions hm hY (by omega : s-1 < s)
    (AddedStar.fromNeighbors_degree_bound hm hXY hz w' hn hHub)
    (A.no_complete_with_one_leaf hm hm.palette_ge hLeaves)
    (A.no_odd_biclique_of_small_cut hm (by omega) (by omega))
  let f := A.restrict g
  exact hm.bad (hm.extend_rainbow hX f (fun c => (A.restrict_fiber g c).trans (hg c))
    (hHall f (available_union_of_port f u ⟨z,hz⟩ w' hw (A.hub_available g (Finset.Subset.refl _)))))

theorem Minimal.no_clique_of_palette_size (hm : Minimal k s F) (_hk : 4 ≤ k)
    (X : Finset F.Vertex) (hX : X.card = k) (hcl : Clique F X) : False :=
  hm.no_palette_clique X hX hcl

set_option maxHeartbeats 800000 in
theorem AddedStar.no_complete {Y : Finset F.Vertex} (A : AddedStar F Y)
    (hm : Minimal k s F) (hk : 4 ≤ k) : ¬ completeGraph (Fin (k+1)) ⊑ A.graph.graph := by
  classical
  intro hcopy
  obtain ⟨W, hW, hAdj⟩ := A.vertices_of_complete_copy hcopy
  have hc : k ≤ (W.erase A.hub).card := by
    by_cases h : A.hub ∈ W
    · rw [Finset.card_erase_of_mem h,hW]; omega
    · rw [Finset.erase_eq_of_notMem h,hW]; omega
  obtain ⟨Q,hQ,hQc⟩ := Finset.exists_subset_card_eq hc
  apply hm.no_clique_of_palette_size hk Q hQc
  intro x hx y hy hne
  have hxa := Finset.mem_erase.mp (hQ hx)
  have hya := Finset.mem_erase.mp (hQ hy)
  rcases hAdj x hxa.2 y hya.2 hne with ha | ⟨hx, _⟩ | ⟨hy, _⟩
  · exact ha
  · exact (hxa.1 hx).elim
  · exact (hya.1 hy).elim

end
end ChenLihWu.Certificate
