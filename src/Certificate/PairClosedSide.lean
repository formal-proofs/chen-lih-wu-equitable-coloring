module

public import Certificate.AccessiblePair

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace AccessiblePair

variable {F : FiniteGraph} {k s : ℕ} {φ : Almost F k s} (P : AccessiblePair φ)

/-- With exactly two accessible colors and a properly colorable residual side,
each of the two colors has an arc to the other. -/
theorem small_arc (hm : Minimal k s F) (hb : 2 ≤ φ.b)
    (hproper : (F.induced φ.B).graph.Colorable φ.b) : φ.Arc φ.small P.full := by
  classical
  by_contra hn
  let U : Finset (Fin k) := {φ.small}
  let X := φ.cls φ.small
  let p := φ.b + U.card
  let J := φ.closedSide U
  let H := F.induced J
  have hU : U ⊆ φ.accessible := Finset.singleton_subset_iff.mpr φ.small_accessible
  have hUs : φ.small ∈ U := Finset.mem_singleton_self _
  have hUnion : J = φ.B ∪ X := by
    ext v
    simp [J,Almost.closedSide,Almost.verticesOfColors,U,X,Almost.cls,fiber]
  have hpk : p < k := by
    have hp : p = φ.b+1 := by simp [p,U]
    have ha := P.a_eq
    have hab := φ.a_add_b
    omega
  have hp : 3 ≤ p := by simpa [p,U] using (show 3 ≤ φ.b+1 by omega)
  have hdeg : ∀ v ∈ J, (neighbors F J v).card ≤ p :=
    φ.closedSide_degree hm hU (by
      intro c hc d hd ha
      have hc' : c = φ.small := Finset.mem_singleton.mp hc
      rw [P.labels] at hd
      rcases Finset.mem_insert.mp hd with hd | hd
      · exact (hn (hc' ▸ hd ▸ ha)).elim
      · exact hd)
  obtain ⟨q,_,hq⟩ := φ.reduced_side_coloring hproper (Finset.Subset.refl J)
  let d : U := ⟨φ.small,hUs⟩
  let e : (Fin φ.b ⊕ U) ≃ Fin p := Fintype.equivOfCardEq (by simp [p,U])
  let f : H.graph.Coloring (Fin p) := SimpleGraph.Coloring.mk (e ∘ q) (fun h he => q.valid h (e.injective he))
  let a := e (.inr d)
  have hf (v : H.Vertex) : f v = a ↔ v.val ∈ X := by
    have hdis (hx : v.val ∈ X) : v.val ∉ φ.B :=
      fun h => (Finset.mem_sdiff.mp h).2 (φ.cls_sub_A _ φ.small_accessible hx)
    change e (q v) = e (.inr d) ↔ _
    rw [e.apply_eq_iff_eq,hq d]
    exact ⟨And.right,fun h => ⟨hdis h,h⟩⟩
  have hdegH : maximumDegree H.graph ≤ p := F.induced_maxDegree hdeg
  obtain ⟨ho,C,t,hK,hUcol,hN⟩ := H.uniform_complement_of_exception hp
    (FiniteGraph.smaller_palette_conjecture hm hp hpk) hdegH ⟨f⟩
    (φ.closed_side_not_equitable hm hU hUs)
  obtain ⟨L,R,hL,hR,hLR,hLc,hRc,hNL,hNR,hmem⟩ :=
    F.saturated_biclique_shores (Finset.Subset.refl J) hdeg C hK
  have hXc : X.card = s-1 := by simpa [X,Almost.cls] using φ.sizes φ.small
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  have hex : ∃ v ∈ L ∪ R, v ∈ X := by
    by_contra! hn
    have hside (v : F.Vertex) (hv : v ∈ J) (h : v ∈ L ∪ R) : v ∈ φ.B :=
      (Finset.mem_union.mp (hUnion ▸ hv)).resolve_right (hn v h)
    obtain ⟨v,hv⟩ := hRne
    have hvB := hside v (hR hv) (Finset.mem_union_right _ hv)
    have hLsub : L ⊆ neighbors F φ.B v := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨hside u (hL hu) (Finset.mem_union_left _ hu),
        (Finset.mem_filter.mp ((hNR v hv).symm ▸ hu)).2⟩
    have hle := (Finset.card_le_card hLsub).trans (φ.residual_degree hm v hvB)
    have hpc : p = φ.b+1 := by simp [p,U]
    omega
  obtain ⟨v,hv,hvX⟩ := hex
  have hnon (Y Z : Finset F.Vertex) (n : F.Vertex) (hn : n ∈ Y) (hnX : n ∈ X)
      (hZ : Z ⊆ J) (hc : Z.card = p)
      (hNZ : ∀ u ∈ Z, neighbors F J u = Y) (hNn : neighbors F J n = Z) : Y ⊆ X := by
    have hZB : Z ⊆ φ.B := by
      intro u hu
      have h := (Finset.mem_filter.mp (hNn.symm ▸ hu)).2
      exact (Finset.mem_union.mp (hUnion ▸ hZ hu)).resolve_right
        (fun hx => φ.cls_independent _ n hnX u hx h)
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
    intro w hw
    by_contra hwX
    have hwJ := (Finset.mem_filter.mp ((hNZ u hu).symm ▸ hw)).1
    have hwB := (Finset.mem_union.mp (hUnion ▸ hwJ)).resolve_right hwX
    have hNZ' : Z ⊆ neighbors F φ.B w := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨hZB hz,
        (Finset.mem_filter.mp ((hNZ z hz).symm ▸ hw)).2.symm⟩
    have hle := (Finset.card_le_card hNZ').trans (φ.residual_degree hm w hwB)
    have hpc : p = φ.b+1 := by simp [p,U]
    omega
  obtain ⟨T,hTc,hTX,hTQ⟩ : ∃ T : Finset F.Vertex, T.card = p ∧ T ⊆ X ∧ T ⊆ L ∪ R := by
    rcases Finset.mem_union.mp hv with hv | hv
    · exact ⟨L,hLc,hnon L R v hv hvX hR hRc hNR (hNL v hv),Finset.subset_union_left⟩
    · exact ⟨R,hRc,hnon R L v hv hvX hL hLc hNL (hNR v hv),Finset.subset_union_right⟩
  let I := H.outsideComponent C
  let G := H.induced I
  have hH : H.order = p*s := φ.closedSide_order hm hU hUs
  have hsub : L ∪ R ⊆ J := Finset.union_subset hL hR
  let emb : H.Vertex ↪ F.Vertex := ⟨Subtype.val,Subtype.val_injective⟩
  have hmap : I.map emb = J \ (L ∪ R) := by
    ext w
    constructor
    · rintro hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
      exact Finset.mem_sdiff.mpr ⟨v.property,fun h =>
        (Finset.mem_filter.mp hv).2 ((hmem v).mpr h)⟩
    · intro hw
      obtain ⟨hwJ,hw⟩ := Finset.mem_sdiff.mp hw
      exact Finset.mem_map.mpr ⟨⟨w,hwJ⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,fun h => hw ((hmem _).mp h)⟩,rfl⟩
  have hJ : J.card = p*s := (Fintype.card_coe J).symm.trans hH
  have hQ : (L ∪ R).card = 2*p := by rw [Finset.card_union_of_disjoint hLR,hLc,hRc]; omega
  have hG : G.order = p*(s-2) := by
    change Fintype.card I = _
    rw [Fintype.card_coe,← Finset.card_map emb,hmap,Finset.card_sdiff_of_subset hsub,hQ,hJ]
    rw [Nat.mul_sub_left_distrib,Nat.mul_comm p 2]
  obtain ⟨g,hg⟩ := hUcol
  have hsum := G.sum_colorClassSize g
  simp_rw [hg] at hsum
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at hsum
  have ht : t = s-2 := Nat.eq_of_mul_eq_mul_left (by exact lt_of_lt_of_le (by decide : 0 < 3) hp) (hsum.trans hG)
  let f' := H.inducedColoring f I
  have hcf := (show G.UniformNoNear p t from ⟨⟨g,hg⟩,hN⟩).rigid_odd
    (H.induced_degree_bound hdegH) hp ho f' a
  let j : {u : G.Vertex // f' u = a} → ↥(X \ T) := fun u =>
    ⟨u.val.val.val,Finset.mem_sdiff.mpr ⟨(hf u.val.val).mp u.property,
      fun h => (Finset.mem_filter.mp u.val.property).2 ((hmem u.val.val).mpr (hTQ h))⟩⟩
  have hj : Function.Injective j := fun _ _ h =>
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun v : ↥(X \ T) => v.val) h)))
  have hc := Fintype.card_le_of_injective j hj
  change colorClassSize f' a ≤ Fintype.card ↥(X \ T) at hc
  rw [Fintype.card_coe,Finset.card_sdiff_of_subset hTX,hXc,hTc,hcf,ht] at hc
  have hle := Finset.card_le_card hTX
  rw [hTc,hXc] at hle
  omega

end AccessiblePair
end
end ChenLihWu.Certificate
