module

public import Certificate.ArcBiclique
public import Certificate.FamilyBiclique
public import Certificate.OneResidualBiclique

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

namespace FiniteGraph

private theorem rigid_complement_sizes (F : FiniteGraph) {J W : Finset F.Vertex} {p s : ℕ}
    (hW : W ⊆ J) (hWcard : W.card = p * 2) (hJ : J.card = p * s)
    (C : (F.induced J).graph.ConnectedComponent)
    (hC : ∀ v : (F.induced J).Vertex, v ∈ C.supp ↔ v.val ∈ W)
    (hrigid : ∀ q : ((F.induced J).induced ((F.induced J).outsideComponent C)).graph.Coloring
      (Fin p), IsEquitableColoring q)
    (g : (F.induced (J \ W)).graph.Coloring (Fin p)) (d : Fin p) :
    (fiber g d).card = s - 2 := by
  let e := F.outsideComponentIso C hC
  let f := g.comp e.toHom
  have hf := F.fiber_card_outsideComponent C hC hW hWcard hJ f (hrigid f) d
  simpa only [f, ← colorClassSize_eq_fiber, colorClassSize_comp_iso] using hf

end FiniteGraph

namespace State

variable {F : FiniteGraph} {k s : ℕ}

private theorem closed_one_palette_ge_three (hm : Minimal k s F) (S : State F k s)
    (hb : S.φ.b = 1) {U : Finset (Fin k)} (hU : U ⊆ S.φ.accessible) (hs : S.φ.small ∈ U)
    (hd : ∀ v ∈ S.φ.closedSide U,
      (neighbors F (S.φ.closedSide U) v).card ≤ S.φ.b + U.card) :
    3 ≤ S.φ.b + U.card := by
  by_contra hn
  have hp := Finset.card_pos.mpr ⟨_,hs⟩
  have hcard : U.card = 1 := by omega
  have hUeq : U = {S.φ.small} := by
    apply (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hs) _).symm
    rw [hcard,Finset.card_singleton]
  have hside : S.φ.closedSide U = S.φ.B ∪ S.φ.cls S.φ.small := by
    ext v
    simp [Almost.closedSide,hUeq,Almost.mem_verticesOfColors]
  have hdis : Disjoint S.φ.B (S.φ.cls S.φ.small) :=
    Finset.disjoint_left.mpr fun _ hB hS =>
      (Finset.mem_sdiff.mp hB).2 (S.φ.cls_sub_A _ S.φ.small_accessible hS)
  have hsmall : (S.φ.cls S.φ.small).card + 1 = s := by
    have hf : 0 < F.order := Fintype.card_pos_iff.mpr ⟨S.φ.uncolored⟩
    rw [hm.order_eq] at hf
    have hpos : 0 < s := Nat.pos_of_mul_pos_left hf
    have hsize : (S.φ.cls S.φ.small).card = s - 1 := by
      simpa [Almost.cls] using S.φ.sizes S.φ.small
    omega
  have hdeg (v : F.Vertex) (hv : v ∈ S.φ.cls S.φ.small) : (neighbors F S.φ.B v).card ≤ 2 := by
    have he := hd v (hside.symm ▸ Finset.mem_union_right S.φ.B hv)
    rw [hb,hcard] at he
    apply (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)).trans
    rwa [← hside]
  apply S.closed_side_not_equitable hm hU hs
  rw [hside,hb,hcard]
  exact FiniteGraph.equitable_two_of_imbalance S.φ.B (S.φ.cls S.φ.small) hdis
    (S.residual_one_independent hm hb) (S.φ.cls_independent _)
    (by simp [S.φ.B_card,hb]) hsmall hdeg

private theorem class_outside_biclique_card {J W D : Finset F.Vertex} {p : ℕ}
    (hD : D ⊆ J) (g : (F.induced (J \ W)).graph.Coloring (Fin p)) (d : Fin p)
    (hf : ∀ v : (F.induced (J \ W)).Vertex, g v = d ↔ v.val ∈ D) :
    (D \ W).card = (fiber g d).card := by
  have hmem (v : ↥(J \ W)) : g v = d ↔ v.val ∈ D \ W := by
    rw [hf v, Finset.mem_sdiff, and_iff_left (Finset.mem_sdiff.mp v.property).2]
  have hsub : D \ W ⊆ J \ W := Finset.sdiff_subset_sdiff_left W hD
  let E := (Equiv.subtypeEquivRight hmem).trans (Equiv.subtypeSubtypeEquivSubtype (fun hx => hsub hx))
  rw [fiber_card]
  exact ((Nat.card_congr E).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))).symm

/-- Rigidity of the complement forces one vertex from the small class and
two from each full class in the closed family. The common shore argument
then supplies the biclique for Corollary 5.2. -/
theorem closed_side_family_biclique (hm : Minimal k s F) (S : State F k s)
    {U : Finset (Fin k)} (hU : U ⊆ S.φ.accessible) (hs : S.φ.small ∈ U)
    (hd : ∀ v ∈ S.φ.closedSide U,
      (neighbors F (S.φ.closedSide U) v).card ≤ S.φ.b + U.card)
    (hrigid : (F.induced (S.φ.closedSide U)).RigidOddComponent (S.φ.b + U.card)) :
    Nonempty S.FamilyBiclique := by
  classical
  let J := S.φ.closedSide U
  let p := S.φ.b + U.card
  obtain ⟨_,C,hK,hcolorRigid⟩ := hrigid
  obtain ⟨L,R,hL,hR,hdis,hLc,hRc,hLN,hRN,hmem⟩ :=
    F.saturated_biclique_shores (Finset.Subset.refl J) hd C hK
  change L.card = p at hLc
  change R.card = p at hRc
  let W := L ∪ R
  let Z := J \ W
  have hW : W ⊆ J := Finset.union_subset hL hR
  have hWcard : W.card = p * 2 := by
    change (L ∪ R).card = p * 2
    rw [Finset.card_union_of_disjoint hdis,hLc,hRc,Nat.mul_two]
  have hJ : J.card = p * s := by
    have ho := S.φ.closedSide_order hm hU hs
    change Fintype.card ↥J = p * s at ho
    simpa using ho
  have hs₂ : 2 ≤ s := by
    have hc := Finset.card_le_card hW
    rw [hWcard,hJ] at hc
    exact Nat.le_of_mul_le_mul_left hc (by have := S.residual_pos; dsimp [p]; omega)
  have hCsub (d : Fin k) (hd : d ∈ U) : S.φ.cls d ⊆ J := fun v hv =>
    Finset.mem_union_right _ ((S.φ.mem_verticesOfColors U v).mpr ⟨d,hd,hv⟩)
  obtain ⟨q,_,hqU⟩ := S.reduced_side_coloring hm (U := U) (X := Z) Finset.sdiff_subset
  let e : (Fin S.φ.b ⊕ U) ≃ Fin p := Fintype.equivOfCardEq (by simp [p])
  let g : (F.induced Z).graph.Coloring (Fin p) :=
    SimpleGraph.Coloring.mk (fun v => e (q v)) (fun ha he => q.valid ha (e.injective he))
  have hcard (D : Finset F.Vertex) (hD : D ⊆ J) (d : Fin S.φ.b ⊕ U)
      (htrace : ∀ v : (F.induced Z).Vertex, q v = d ↔ v.val ∈ D) :
      (D \ W).card = s - 2 := by
    rw [class_outside_biclique_card hD g (e d) (fun v => by
      change e (q v) = e d ↔ _
      rw [e.apply_eq_iff_eq,htrace])]
    exact F.rigid_complement_sizes hW hWcard hJ C hmem hcolorRigid g (e d)
  have hcount (c : Fin k) (hc : c ∈ U) :
      (S.φ.cls c ∩ W).card = if c = S.φ.small then 1 else 2 := by
    let D := S.φ.cls c
    have hout : (D \ W).card = s - 2 := hcard D (hCsub c hc) (Sum.inr ⟨c,hc⟩) fun v => by
      rw [hqU]
      refine ⟨And.right,fun hv => ⟨?_,hv⟩⟩
      exact fun hvB => (Finset.mem_sdiff.mp hvB).2 (S.φ.cls_sub_A c (hU hc) hv)
    have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : D ∩ W ⊆ D)
    have hsize : D.card = if c = S.φ.small then s - 1 else s := S.φ.sizes c
    rw [show D \ (D ∩ W) = D \ W by ext v; simp,hout,hsize] at hsplit
    change (D ∩ W).card = _
    by_cases he : c = S.φ.small
    · rw [ite_eq_left he] at hsplit ⊢
      omega
    · rw [ite_eq_right he] at hsplit ⊢
      omega
  obtain ⟨hUc,_,hQc,hXN,hQN,hXcount⟩ :=
    S.split_saturated_shores hm hU hs L R hL hR hdis hLc hRc hLN hRN hcount
  let X := W \ S.φ.B
  let Q := W ∩ S.φ.B
  change ∀ v ∈ X, neighbors F J v = Q at hXN
  change ∀ v ∈ Q, neighbors F J v = X at hQN
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp
    (show (S.φ.cls S.φ.small ∩ X).card = 1 by simpa using hXcount _ hs)
  have hwX : w ∈ S.φ.cls S.φ.small ∩ X := hw.symm ▸ Finset.mem_singleton_self w
  let M := U.erase S.φ.small
  have hM : M ⊆ U := Finset.erase_subset _ _
  have hMs : S.φ.small ∉ M := Finset.notMem_erase _ _
  have hMU : insert S.φ.small M = U := Finset.insert_erase hs
  have hMc : M.card = S.φ.b := by
    rw [Finset.card_erase_of_mem hs,hUc]
    omega
  let V := X.erase w
  have hVX : V ⊆ X := Finset.erase_subset _ _
  have hQB : Q ⊆ S.φ.B := Finset.inter_subset_right
  have hVM (z : F.Vertex) (hz : z ∈ V) : ∃ c ∈ M, z ∈ S.φ.cls c := by
    have hzX := Finset.mem_sdiff.mp (hVX hz)
    have hzU := (Finset.mem_union.mp (hW hzX.1)).resolve_left hzX.2
    obtain ⟨c,hc,hzc⟩ := (S.φ.mem_verticesOfColors U z).mp hzU
    refine ⟨c,Finset.mem_erase.mpr ⟨?_,hc⟩,hzc⟩
    intro he
    have h := Finset.mem_inter.mpr ⟨he ▸ hzc,hVX hz⟩
    exact (Finset.mem_erase.mp hz).1 (Finset.mem_singleton.mp (hw ▸ h))
  have hpair (c : Fin k) (hc : c ∈ M) : (V ∩ S.φ.cls c).card = 2 := by
    have hcs := (Finset.mem_erase.mp hc).1
    have he : V ∩ S.φ.cls c = S.φ.cls c ∩ X := by
      ext z
      constructor
      · intro hz
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).2,hVX (Finset.mem_inter.mp hz).1⟩
      · intro hz
        obtain ⟨hzc,hzX⟩ := Finset.mem_inter.mp hz
        refine Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨?_,hzX⟩,hzc⟩
        intro he
        exact hcs (S.φ.classes_eq_of_mem (he ▸ hzc) (Finset.mem_inter.mp hwX).1)
    rw [he,hXcount c (hM hc),ite_eq_right hcs]
  have hQind : Independent F Q := by
    intro y hy z hz h
    have hzN : z ∈ neighbors F J y := Finset.mem_filter.mpr ⟨hW (Finset.mem_inter.mp hz).1,h⟩
    exact (Finset.mem_sdiff.mp (hQN y hy ▸ hzN)).2 (hQB hz)
  have hcomplete (z : F.Vertex) (hz : z ∈ X) (y : F.Vertex) (hy : y ∈ Q) :
      F.graph.Adj z y := (Finset.mem_filter.mp ((hXN z hz).symm ▸ hy)).2
  have hN (z : F.Vertex) (hz : z ∈ V) : neighbors F S.φ.B z = Q := by
    apply Finset.Subset.antisymm
    · rw [← hXN z (hVX hz)]
      exact Finset.filter_subset_filter _ Finset.subset_union_left
    · exact fun y hy => Finset.mem_filter.mpr ⟨hQB hy,hcomplete z (hVX hz) y hy⟩
  have hmiss (z : F.Vertex) (hz : z ∈ V) (c : Fin k) (hc : c ∈ insert S.φ.small M)
      (v : F.Vertex) (hv : v ∈ S.φ.cls c) : ¬ F.graph.Adj z v := by
    have hcU : c ∈ U := hMU ▸ hc
    intro h
    have hvN : v ∈ neighbors F J z := Finset.mem_filter.mpr ⟨hCsub c hcU hv,h⟩
    have hvB := hQB (hXN z (hVX hz) ▸ hvN)
    exact (Finset.mem_sdiff.mp hvB).2 (S.φ.cls_sub_A c (hU hcU) hv)
  have hbalance : (F.induced (S.φ.B \ Q)).Equitable S.φ.b :=
    S.equitable_of_subset_residual hm Finset.sdiff_subset
  exact ⟨⟨M,hM.trans hU,hMs,hMc,V,hVM,hpair,Q,hQB,hQc,hQind,w,
    (Finset.mem_inter.mp hwX).1,hcomplete w (Finset.mem_inter.mp hwX).2,hN,hmiss,hbalance⟩⟩

private theorem one_residual_repair_of_family {S : State F k s} (hb : S.φ.b = 1)
    (W : S.FamilyBiclique) (hrepair : S.OneResidualBicliqueRepair) : F.Equitable k := by
  classical
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (by rw [W.classes_card,hb]; decide : 0 < W.classes.card)
  obtain ⟨x₁,hx₁,x₂,hx₂,hne⟩ := Finset.one_lt_card.mp (by rw [W.pairs c hc]; decide :
    1 < (W.selected ∩ S.φ.cls c).card)
  have hs : c ≠ S.φ.small := fun he => W.full (he ▸ hc)
  obtain ⟨hx₁,hx₁c⟩ := Finset.mem_inter.mp hx₁
  obtain ⟨hx₂,hx₂c⟩ := Finset.mem_inter.mp hx₂
  exact hrepair hb c (W.accessible hc) hs x₁ hx₁c x₂ hx₂c hne W.smallVertex W.small_mem
    W.residual W.residual_sub (by rw [W.residual_card,hb]) (W.residual_neighbors x₁ hx₁)
    (W.residual_neighbors x₂ hx₂) W.small_complete (fun v hv => ⟨
      W.misses_classes x₁ hx₁ _ (Finset.mem_insert_self _ _) v hv,
      W.misses_classes x₂ hx₂ _ (Finset.mem_insert_self _ _) v hv⟩)

/-- Palette minimality gives the rigid remainder for a proper closed family
whose reduced palette has at least three colors. -/
theorem closed_side_rigid_component (hm : Minimal k s F) (S : State F k s)
    {U : Finset (Fin k)} (hU : U ⊂ S.φ.accessible) (hs : S.φ.small ∈ U)
    (hp : 3 ≤ S.φ.b + U.card)
    (hd : ∀ v ∈ S.φ.closedSide U,
      (neighbors F (S.φ.closedSide U) v).card ≤ S.φ.b + U.card)
    (hclassify : ∀ (H : FiniteGraph) (p : ℕ), 3 ≤ p → FiniteGraph.PaletteConjecture p →
      maximumDegree H.graph ≤ p → H.graph.Colorable p → ¬ H.Equitable p → H.RigidOddComponent p) :
    (F.induced (S.φ.closedSide U)).RigidOddComponent (S.φ.b + U.card) := by
  classical
  let X := S.φ.closedSide U
  let p := S.φ.b + U.card
  let H := F.induced X
  have hpk : p < k := by
    have hcU : U.card < S.φ.a := Finset.card_lt_card hU
    have hab := S.φ.a_add_b
    dsimp [p]
    omega
  have hdeg : maximumDegree H.graph ≤ p := F.induced_maxDegree hd
  obtain ⟨q,_,_⟩ := S.reduced_side_coloring hm (Finset.Subset.refl X)
  have hcol : H.graph.Colorable p := by simpa [p] using q.colorable
  exact hclassify H p hp (FiniteGraph.smaller_palette_conjecture hm hp hpk)
    hdeg hcol (S.closed_side_not_equitable hm hU.subset hs)

/-- A missing route for one residual color would yield the same three-by-three
biclique used by the exceptional-vertex argument. -/
theorem small_reach_of_one_residual_repair (hm : Minimal k s F) (S : State F k s) (hb : S.φ.b = 1)
    (hclassify : ∀ (H : FiniteGraph) (p : ℕ), 3 ≤ p → FiniteGraph.PaletteConjecture p →
      maximumDegree H.graph ≤ p → H.graph.Colorable p → ¬ H.Equitable p → H.RigidOddComponent p)
    (hrepair : S.OneResidualBicliqueRepair) (c : Fin k) (hc : c ∈ S.φ.accessible) :
    S.φ.Reach S.φ.small c := by
  classical
  by_contra hn
  let U := S.φ.accessible.filter (S.φ.Reach S.φ.small)
  have hs : S.φ.small ∈ U := Finset.mem_filter.mpr ⟨S.φ.small_accessible,.refl⟩
  have hU : U ⊂ S.φ.accessible := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _,fun he => hn (Finset.mem_filter.mp (he.symm ▸ hc)).2⟩
  have hclosed (d : Fin k) (hd : d ∈ U) (e : Fin k) (he : e ∈ S.φ.accessible)
      (hde : S.φ.Arc d e) : e ∈ U :=
    Finset.mem_filter.mpr ⟨he,((Finset.mem_filter.mp hd).2).tail hde⟩
  have hd := S.φ.closedSide_degree hm hU.subset hclosed
  have hp := S.closed_one_palette_ge_three hm hb hU.subset hs hd
  have hrigid := S.closed_side_rigid_component hm hU hs hp hd hclassify
  obtain ⟨W⟩ := S.closed_side_family_biclique hm hU.subset hs hd hrigid
  exact hm.bad (one_residual_repair_of_family hb W hrepair)

end State

end
end ChenLihWu.Certificate
