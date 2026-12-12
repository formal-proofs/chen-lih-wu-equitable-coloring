module

public import Certificate.RigidColoring
public import Certificate.CliqueAttachmentExtension
public import Certificate.CountListColor

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace FiniteGraph

variable {F : FiniteGraph} {p s : ℕ}

/-- Deleting a nonempty block leaves a strictly smaller induced graph. -/
theorem order_compl_lt {Q : Finset F.Vertex} (hQ : Q.Nonempty) :
    (F.induced (F.compVertices Q)).order < F.order := by
  change Fintype.card ↥(F.compVertices Q) < Fintype.card F.Vertex
  rw [Fintype.card_coe]
  simpa only [Finset.card_univ] using
    Finset.card_lt_card (Finset.sdiff_ssubset (Finset.subset_univ Q) hQ)

/-- A proper coloring of a clique of palette size uses every color exactly once. -/
private theorem bijective_on_clique (f : F.graph.Coloring (Fin p)) {Q : Finset F.Vertex}
    (hQ : Clique F Q) (hc : Q.card = p) : Function.Bijective (F.inducedColoring f Q) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro u v he
    apply Subtype.ext
    by_contra h
    exact f.valid (hQ _ u.property _ v.property h) he
  · change Fintype.card Q = Fintype.card (Fin p)
    simpa using hc

theorem colorClassSize_eq_one_on_clique (f : F.graph.Coloring (Fin p))
    {Q : Finset F.Vertex} (hQ : Clique F Q) (hc : Q.card = p) (i : Fin p) :
    colorClassSize (F.inducedColoring f Q) i = 1 := by
  apply colorClassSize_eq_one_of_injective _ (bijective_on_clique f hQ hc).injective
  exact (Fintype.card_coe Q).trans hc

theorem neighbors_compl_le_one (hdeg : maximumDegree F.graph ≤ p)
    {Q : Finset F.Vertex} (hQ : Clique F Q) (hc : Q.card = p) (v : Q) :
    (neighbors F (F.compVertices Q) v.val).card ≤ 1 := by
  classical
  have hA : Q.erase v.val ⊆ neighbors F Q v.val := fun w hw => Finset.mem_filter.mpr
    ⟨Finset.mem_of_mem_erase hw,
      hQ _ v.property _ (Finset.mem_of_mem_erase hw) (Finset.mem_erase.mp hw).1.symm⟩
  have h := count_neighbors_sdiff (Finset.subset_univ Q) v.val
  have hd := F.neighbors_card_le hdeg v.val
  have ht := Finset.card_le_card hA
  rw [Finset.card_erase_of_mem v.property,hc] at ht
  change (neighbors F (Finset.univ \ Q) v.val).card ≤ 1
  omega

theorem UniformNoNear.near_compl_obstruction (H : F.UniformNoNear p s) (hd : maximumDegree F.graph ≤ p)
    {Q : Finset F.Vertex} (hQ : Clique F Q) (hc : Q.card = p)
    (g : (F.induced (F.compVertices Q)).graph.Coloring (Fin p))
    (hn : (F.induced (F.compVertices Q)).IsNearlyEquitable g (s-1)) (hs : 0 < s) :
    ∃ i, ∀ v : Q, ∃ w : ↥(F.compVertices Q), F.graph.Adj v.val w.val ∧ g w = i := by
  by_contra! h
  have hfull : (Finset.univ : Finset Q).biUnion (fun v => availableColors g v.val) = Finset.univ := by
    apply Finset.Subset.antisymm (Finset.subset_univ _)
    intro i _
    obtain ⟨v,hv⟩ := h i
    exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,(mem_availableColors g _ _).mpr hv⟩
  have hL (v : Q) : p ≤ (availableColors g v.val).card + 1 :=
    (availableColors_card g v.val).trans (Nat.add_le_add_left (neighbors_compl_le_one hd hQ hc v) _)
  obtain ⟨f,hf⟩ := rainbow_extension_of_hall hc g (hall_of_large_lists hc _ hL hfull)
  obtain ⟨a,b,hab,hnear⟩ := hn
  apply H.noNear f
  refine ⟨a,b,hab,fun i => ?_⟩
  have h := hnear i
  rw [hf]
  omega

private def withEdge (F : FiniteGraph) (x y : F.Vertex) : FiniteGraph :=
  ⟨F.Vertex,F.vertices,F.graph ⊔ SimpleGraph.edge x y⟩

private theorem withEdge_adj (x y u v : F.Vertex) :
    (F.withEdge x y).graph.Adj u v ↔ F.graph.Adj u v ∨
      (u ≠ v ∧ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) := by
  change (F.graph ⊔ SimpleGraph.edge x y).Adj u v ↔ _
  rw [SimpleGraph.sup_adj,SimpleGraph.edge_adj]
  rw [and_comm]

private theorem mem_all_neighbors (H : FiniteGraph) (u v : H.Vertex) :
    v ∈ neighbors H Finset.univ u ↔ H.graph.Adj u v := by simp [neighbors]

private theorem withEdge_degree {x y : F.Vertex} (hd : maximumDegree F.graph ≤ p)
    (hxy : x ≠ y)
    (hx : (neighbors F Finset.univ x).card < p) (hy : (neighbors F Finset.univ y).card < p) :
    maximumDegree (F.withEdge x y).graph ≤ p := by
  classical
  let G := F.withEdge x y
  let := Classical.decRel G.graph.Adj
  apply G.graph.maxDegree_le_of_forall_degree_le
  intro v
  have hcap (z : F.Vertex) (hX : v = x → z = y) (hY : v = y → z = x) :
      G.graph.neighborFinset v ⊆ insert z (neighbors F Finset.univ v) := by
    intro w hw
    rcases (withEdge_adj x y v w).mp ((G.graph.mem_neighborFinset v w).mp hw) with ha | ⟨_,ha⟩
    · exact Finset.mem_insert_of_mem ((mem_all_neighbors F v w).mpr ha)
    · rcases ha with ⟨hv,hw⟩ | ⟨hv,hw⟩
      · exact Finset.mem_insert.mpr (Or.inl (hw.trans (hX hv).symm))
      · exact Finset.mem_insert.mpr (Or.inl (hw.trans (hY hv).symm))
  rw [← G.graph.card_neighborFinset_eq_degree]
  by_cases hv : v = x
  · subst v
    have hb := (Finset.card_le_card (hcap y
      (fun _ => rfl) (fun h => (hxy h).elim))).trans (Finset.card_insert_le _ _)
    exact hb.trans (Nat.succ_le_of_lt hx)
  by_cases hv' : v = y
  · subst v
    have hb := (Finset.card_le_card (hcap x
      (fun h => (hxy h.symm).elim) (fun _ => rfl))).trans (Finset.card_insert_le _ _)
    exact hb.trans (Nat.succ_le_of_lt hy)
  · have hb : G.graph.neighborFinset v ⊆ neighbors F Finset.univ v := by
      intro w hw
      apply (mem_all_neighbors F v w).mpr
      rcases (withEdge_adj x y v w).mp ((G.graph.mem_neighborFinset v w).mp hw) with ha | ⟨_,ha⟩
      · exact ha
      · exact (ha.elim (fun h => hv h.1) (fun h => hv' h.1)).elim
    exact (Finset.card_le_card hb).trans (F.neighbors_card_le hd v)

private theorem neighbor_count_frontier {Q : Finset F.Vertex}
    (hd : maximumDegree F.graph ≤ p) (w : ↥(F.compVertices Q))
    (hw : ∃ v ∈ Q, F.graph.Adj v w.val) :
    (neighbors (F.induced (F.compVertices Q)) Finset.univ w).card < p := by
  classical
  obtain ⟨v,hv,ha⟩ := hw
  let R := F.compVertices Q
  let J := F.induced R
  let N := neighbors J Finset.univ w
  let A := N.image Subtype.val
  have hA : A ⊆ neighbors F Finset.univ w.val := by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    exact (mem_all_neighbors F _ _).mpr ((mem_all_neighbors J w t).mp ht)
  have hvA : v ∉ A := by
    intro h
    obtain ⟨t,_,ht⟩ := Finset.mem_image.mp h
    exact (Finset.mem_sdiff.mp t.property).2 (ht.symm ▸ hv)
  have h := F.neighbors_card_le hd w.val
  have hsub : insert v A ⊆ neighbors F Finset.univ w.val := Finset.insert_subset
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha.symm⟩) hA
  have hc := (Finset.card_le_card hsub).trans h
  rw [Finset.card_insert_of_notMem hvA] at hc
  have hAcard : A.card = N.card := Finset.card_image_of_injective N Subtype.val_injective
  exact Nat.lt_of_succ_le (hAcard ▸ hc)

private def restrictEdge {x y : F.Vertex} (f : (F.withEdge x y).graph.Coloring (Fin p)) :
    F.graph.Coloring (Fin p) :=
  f.comp (SimpleGraph.Hom.ofLE le_sup_left)

private def addEdgeColoring {x y : F.Vertex} (f : F.graph.Coloring (Fin p)) (hxy : f x ≠ f y) :
    (F.withEdge x y).graph.Coloring (Fin p) := SimpleGraph.Coloring.mk f (by
  intro u v h
  rcases (withEdge_adj x y u v).mp h with h | ⟨_,(⟨hu,hv⟩ | ⟨hu,hv⟩)⟩
  · exact f.valid h
  · rwa [hu,hv]
  · rw [hu,hv]; exact hxy.symm)

private theorem restrictEdge_separates {x y : F.Vertex} (hxy : x ≠ y)
    (f : (F.withEdge x y).graph.Coloring (Fin p)) : restrictEdge f x ≠ restrictEdge f y :=
  f.valid ((withEdge_adj x y x y).mpr (Or.inr ⟨hxy,Or.inl ⟨rfl,rfl⟩⟩))

set_option maxHeartbeats 1600000 in
/-- Rigidity induction in the clique case. Adding one edge to the
complement tests all pairs separated by a known uniform coloring. -/
theorem UniformNoNear.rigid_of_clique (H : F.UniformNoNear p s) (hd : maximumDegree F.graph ≤ p)
    (hp : 0 < p) {Q : Finset F.Vertex} (hQ : Clique F Q) (hc : Q.card = p)
    (ih : ∀ (J : FiniteGraph) (t : ℕ), J.order < F.order →
      maximumDegree J.graph ≤ p → J.UniformNoNear p t →
        ∀ q : J.graph.Coloring (Fin p), ∀ i, colorClassSize q i = t)
    (g : F.graph.Coloring (Fin p)) (i : Fin p) : colorClassSize g i = s := by
  classical
  let R := F.compVertices Q
  let J := F.induced R
  let W := fun v : J.Vertex => ∃ w ∈ Q, F.graph.Adj w v.val
  obtain ⟨f,hf⟩ := H.uniform
  let f' := F.inducedColoring f R
  let g' := F.inducedColoring g R
  have split (q : F.graph.Coloring (Fin p)) (j : Fin p) :
      colorClassSize q j = 1 + colorClassSize (F.inducedColoring q R) j := by
    rw [colorClassSize_add_compl q Q, colorClassSize_eq_one_on_clique q hQ hc]
  have fsplit (j : Fin p) : s = 1 + colorClassSize f' j := (hf j).symm.trans (split f j)
  have hfuniform (j : Fin p) : colorClassSize f' j = s - 1 := by
    have := fsplit j
    omega
  have hs : 0 < s := by have := fsplit i; omega
  have hsmall : J.order < F.order := order_compl_lt (Finset.card_pos.mp (hc.trans_gt hp))
  by_contra hgoal
  have hgbad : colorClassSize g' i ≠ s - 1 := by
    have h : colorClassSize g i = 1 + colorClassSize g' i := split g i
    omega
  have hn : ∃ q : J.graph.Coloring (Fin p), J.IsNearlyEquitable q (s - 1) := by
    by_contra! hnone
    exact hgbad (ih J (s - 1) hsmall (F.induced_degree_bound hd) ⟨⟨f', hfuniform⟩, hnone⟩ g' i)
  have same (x y : J.Vertex) (hx : W x) (hy : W y) (hfxy : f' x ≠ f' y) : g' x = g' y := by
    by_contra hne
    let K := J.withEdge x y
    have hxy : x ≠ y := fun h => hfxy (congrArg f' h)
    have hdeg := withEdge_degree (F := J) (x := x) (y := y) (F.induced_degree_bound hd) hxy
      (neighbor_count_frontier hd x hx) (neighbor_count_frontier hd y hy)
    have hnK : ∀ q : K.graph.Coloring (Fin p), ¬ K.IsNearlyEquitable q (s-1) := by
      intro q hq
      obtain ⟨c,hc⟩ := H.near_compl_obstruction hd hQ ‹Q.card = p› (restrictEdge q) hq hs
      have hfront (v : J.Vertex) (hv : W v) : q v = c := by
        obtain ⟨w,hw,hwa⟩ := hv
        obtain ⟨u,hu,huc⟩ := hc ⟨w,hw⟩
        have hneigh := neighbors_compl_le_one hd hQ ‹Q.card = p› ⟨w,hw⟩
        have hset : v.val = u.val := Finset.card_le_one.mp hneigh v.val
          (Finset.mem_filter.mpr ⟨v.property,hwa⟩) u.val (Finset.mem_filter.mpr ⟨u.property,hu⟩)
        exact (congrArg q (Subtype.ext hset)).trans huc
      exact restrictEdge_separates hxy q ((hfront x hx).trans (hfront y hy).symm)
    exact hgbad (ih K (s-1) hsmall hdeg
      ⟨⟨addEdgeColoring f' hfxy,hfuniform⟩,hnK⟩ (addEdgeColoring g' hne) i)
  obtain ⟨q,hq⟩ := hn
  obtain ⟨c,hcover⟩ := H.near_compl_obstruction hd hQ hc q hq hs
  have block (h : F.graph.Coloring (Fin p)) :
      ∃ x y : J.Vertex, W x ∧ W y ∧ (F.inducedColoring h R) x ≠ (F.inducedColoring h R) y := by
    classical
    by_contra! hb
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < Q.card by omega)
    obtain ⟨u, hu, _⟩ := hcover ⟨z, hz⟩
    have huW : W u := ⟨z, hz, hu⟩
    obtain ⟨v, hv⟩ := (bijective_on_clique h hQ hc).surjective (h u.val)
    obtain ⟨w,hw,_⟩ := hcover v
    exact h.valid hw (hv.trans (hb u w huW ⟨v.val,v.property,hw⟩))
  obtain ⟨x,y,hx,hy,hxy⟩ := block f
  obtain ⟨u,v,hu,hv,huv⟩ := block g
  have all (v : J.Vertex) (hv : W v) : g' v = g' x := by
    by_cases h : f' v = f' x
    · exact (same v y hv hy (fun he => hxy (h.symm.trans he))).trans (same x y hx hy hxy).symm
    · exact same v x hv hx h
  exact huv ((all u hu).trans (all v hv).symm)

end FiniteGraph

end
end ChenLihWu.Certificate
