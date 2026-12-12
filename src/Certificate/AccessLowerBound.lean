module

public import Certificate.BadResidual
public import Certificate.CountTwoColors

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

variable {F : FiniteGraph} {k s : ℕ}

def Almost.soloNeighbors (φ : Almost F k s) (c : Fin k) (x : F.Vertex) : Finset F.Vertex :=
  φ.B.filter (fun y => neighbors F (φ.cls c) y = {x})

theorem solo_neighbor_iff {φ : Almost F k s} {c : Fin k} {x y : F.Vertex} :
    y ∈ φ.soloNeighbors c x ↔ y ∈ φ.B ∧ neighbors F (φ.cls c) y = {x} :=
  Finset.mem_filter

private theorem Almost.promote_two_solos (φ : Almost F k s) (hm : Minimal k s F)
    (x y z : F.Vertex) (hy : y ∈ φ.soloNeighbors φ.small x)
    (hz : z ∈ φ.soloNeighbors φ.small x) (hyz : y ≠ z)
    (hmiss : ¬ F.graph.Adj y z) (hgood : (F.induced (φ.B.erase y)).Equitable φ.b) :
    ∃ ψ : Almost F k s, 2 ≤ ψ.a ∧ (F.induced ψ.B).graph.Colorable ψ.b := by
  obtain ⟨hyB,hyN⟩ := solo_neighbor_iff.mp hy
  obtain ⟨hzB,hzN⟩ := solo_neighbor_iff.mp hz
  obtain ⟨θ,hu,hs,hclasses⟩ := φ.recolor_residual_fixed_classes y hyB hgood
  have hsmall : θ.cls θ.small = φ.cls φ.small := by
    rw [hs]
    exact hclasses _ φ.small_accessible
  have hx : x ∈ θ.cls θ.small := by
    rw [hsmall]
    exact (Finset.mem_filter.mp (hyN.symm ▸ Finset.mem_singleton_self x)).1
  have hsolo (v : F.Vertex) (hv : v ∈ θ.cls θ.small) (ha : F.graph.Adj θ.uncolored v) : v = x :=
    Finset.mem_singleton.mp (hyN ▸ Finset.mem_filter.mpr ⟨hsmall ▸ hv, hu ▸ ha⟩)
  have hzx : F.graph.Adj z x :=
    (Finset.mem_filter.mp (hzN.symm ▸ Finset.mem_singleton_self x)).2
  have hz_ne : z ≠ θ.uncolored := by rw [hu]; exact hyz.symm
  let i := θ.totalColor z
  have hzθ : z ∈ θ.cls i := by simpa [Almost.cls,fiber] using θ.color_eq_some_total hz_ne
  have hi : i ≠ θ.small := by
    intro he
    exact (Finset.mem_sdiff.mp hzB).2 (φ.cls_sub_A _ φ.small_accessible (hsmall ▸ (he ▸ hzθ)))
  let ψ := θ.exchange x θ.small hx hsolo
  have hzψ : z ∈ ψ.cls i := (θ.exchange_class_of_other x θ.small i hx hi hsolo).symm ▸ hzθ
  have hsψ : ψ.cls ψ.small = insert y ((φ.cls φ.small).erase x) := by
    exact (θ.exchange_class x θ.small hx hsolo).trans (by rw [hu,hsmall])
  have hzmiss : ∀ v ∈ ψ.cls ψ.small, ¬ F.graph.Adj z v := by
    intro v hv ha
    rw [hsψ] at hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hmiss ha.symm
    · exact (Finset.mem_erase.mp hv).1
        (Finset.mem_singleton.mp (hzN ▸ Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hv,ha⟩))
  have hiψ : i ≠ ψ.small := hi
  have hzacc : i ∈ ψ.accessible := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Relation.ReflTransGen.single ⟨hiψ,z,hzψ,hzmiss⟩⟩
  have haψ : 2 ≤ ψ.a := by
    have h := Finset.card_le_card (Finset.insert_subset hzacc
      (Finset.singleton_subset_iff.mpr ψ.small_accessible))
    simpa [Almost.a,hiψ] using h
  by_cases h : ∃ d, ∀ v ∈ ψ.cls d, ¬ F.graph.Adj ψ.uncolored v
  · obtain ⟨d,hd⟩ := h
    exact ⟨ψ,haψ,ψ.residual_colorable_of_miss hm d hd⟩
  · push Not at h
    have hun := ψ.unique_neighbors_if_sees_all hm h i z hzψ hzx.symm
    let σ := ψ.exchange z i hzψ hun
    have hσ : σ.cls σ.small = ψ.cls ψ.small := ψ.exchange_class_of_other z i ψ.small hzψ hiψ.symm hun
    have hpos : 0 < s := by
      have hn : 0 < F.order := Fintype.card_pos_iff.mpr ⟨x⟩
      rw [hm.order_eq] at hn
      exact Nat.pos_of_ne_zero fun h => by simp [h] at hn
    exact (hm.bad (σ.complete hpos (hσ.symm ▸ hzmiss))).elim

theorem almost_clique_excluded (hm : Minimal k s F) (hk : 4 ≤ k)
    {Q D : Finset F.Vertex} (hD : D.card ≤ 2)
    (hcard : k ≤ Q.card)
    (hadj : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → x ∉ D ∨ y ∉ D → F.graph.Adj x y) : False := by
  classical
  obtain ⟨T,hT,hTc⟩ := Finset.exists_subset_card_eq hcard
  by_cases hcl : Clique F T
  · exact hm.no_palette_clique T hTc hcl
  unfold Clique at hcl
  push Not at hcl
  obtain ⟨u,hu,v,hv,hne,hno⟩ := hcl
  have huD : u ∈ D := by
    by_contra h
    exact hno (hadj u (hT hu) v (hT hv) hne (Or.inl h))
  have hvD : v ∈ D := by
    by_contra h
    exact hno (hadj u (hT hu) v (hT hv) hne (Or.inr h))
  have hEq : D = {u,v} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset huD (Finset.singleton_subset_iff.mpr hvD)) (by simpa [hne] using hD)).symm
  let C := T.erase u
  have hvC : v ∈ C := Finset.mem_erase.mpr ⟨hne.symm,hv⟩
  have huC : u ∉ C := Finset.notMem_erase _ _
  have hCcard : C.card + 1 = k := (Finset.card_erase_add_one hu).trans hTc
  have hCcl : Clique F C := by
    intro x hx y hy hne
    apply hadj x (hT (Finset.mem_of_mem_erase hx)) y (hT (Finset.mem_of_mem_erase hy)) hne
    rw [hEq]
    have hxu := (Finset.mem_erase.mp hx).1
    have hyu := (Finset.mem_erase.mp hy).1
    by_cases hxv : x = v
    · exact Or.inr (fun h => (Finset.mem_insert.mp h).elim hyu
        (fun h => hne (hxv.trans (Finset.mem_singleton.mp h).symm)))
    · exact Or.inl (fun h => (Finset.mem_insert.mp h).elim hxu
        (fun h => hxv (Finset.mem_singleton.mp h)))
  have hcount := hm.clique_attachment hk C hCcl hCcard u huC
  have hsub : C.erase v ⊆ neighbors F C u := by
    intro z hz
    have he := Finset.mem_erase.mp hz
    have hzD : z ∉ D := by
      rw [hEq]
      simp [he.1,(Finset.mem_erase.mp he.2).1]
    exact Finset.mem_filter.mpr ⟨he.2,hadj u (hT hu) z (hT (Finset.mem_of_mem_erase he.2))
      (Finset.mem_erase.mp he.2).1.symm (Or.inr hzD)⟩
  have h' := (Finset.card_le_card hsub).trans hcount
  rw [Finset.card_erase_of_mem hvC] at h'
  omega

private theorem Almost.large_solo_class_one (φ : Almost F k s) (hm : Minimal k s F)
    (ha : φ.a = 1) : ∃ x ∈ φ.cls φ.small, φ.b ≤ (φ.soloNeighbors φ.small x).card := by
  classical
  let X := φ.cls φ.small
  have hXc : X.card = s - 1 := by simpa [X, Almost.cls] using φ.sizes φ.small
  have hbk : k = φ.b + 1 := by have := φ.a_add_b; omega
  have hcount := solo_neighbor_count (X := X) (B := φ.B)
    (fun y hy => φ.residual_sees hm y hy φ.small φ.small_accessible)
  by_contra! hn
  have upper (x : F.Vertex) (hx : x ∈ X) :
      (neighbors F φ.B x).card + (φ.soloNeighbors φ.small x).card ≤ 2 * φ.b := by
    have hdeg := (count_neighbors_mono (Finset.subset_univ φ.B) x).trans (hm.admissible.degree_bound x)
    have hsolo := hn x hx
    omega
  have htotal := hcount.trans (Finset.sum_le_sum upper)
  rw [φ.B_card, Finset.sum_const, nsmul_eq_mul] at htotal
  have hbound := htotal.trans (Nat.mul_le_mul_right _ (by omega : X.card ≤ s))
  have hstrict : 2 * (φ.b * s + 1) = s * (2 * φ.b) + 2 := by ring
  omega

private theorem Almost.a_eq_one_partition (φ : Almost F k s) (ha : φ.a = 1) :
    φ.A = φ.cls φ.small := by
  have he : φ.accessible = {φ.small} := (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr φ.small_accessible) (by simpa [Almost.a] using ha.le)).symm
  ext v
  simp [Almost.A,Almost.cls,fiber,he]

/-- The first accessibility bound, using the bad-neighbor repair when
the heavy solo set has no usable independent pair. -/
theorem Minimal.two_accessible_with_colorable_residual (hm : Minimal k s F) (hk : 4 ≤ k) :
    ∃ φ : Almost F k s, 2 ≤ φ.a ∧ (F.induced φ.B).graph.Colorable φ.b := by
  classical
  obtain ⟨φ,hcolor⟩ := hm.almost_with_colorable_residual
  by_contra! hn
  have ha : φ.a = 1 := by
    have hlo := Finset.card_pos.mpr ⟨_,φ.small_accessible⟩
    change 0 < φ.a at hlo
    by_contra h
    exact hn φ (by omega) hcolor
  have hb : 3 ≤ φ.b := by have := φ.a_add_b; omega
  obtain ⟨x,hx,hxc⟩ := φ.large_solo_class_one hm ha
  let Y := φ.soloNeighbors φ.small x
  let D := Y ∩ φ.badVertices
  have hYX : Y ⊆ φ.B := fun _ hy => (solo_neighbor_iff.mp hy).1
  have hXY (y : F.Vertex) (hy : y ∈ Y) : F.graph.Adj x y := by
    have hyN := (solo_neighbor_iff.mp hy).2
    exact ((Finset.mem_filter.mp (hyN.symm ▸ Finset.mem_singleton_self x)).2).symm
  have hBD : D.card ≤ 2 := by
    by_contra! hbD
    obtain ⟨u,hu,v,hv,w,hw,huv,huw,hvw⟩ := Finset.two_lt_card.mp hbD
    have huY := (Finset.mem_inter.mp hu).1
    have hvY := (Finset.mem_inter.mp hv).1
    have hwY := (Finset.mem_inter.mp hw).1
    have huBad := (Finset.mem_inter.mp hu).2
    have hvBad := (Finset.mem_inter.mp hv).2
    have hwBad := (Finset.mem_inter.mp hw).2
    obtain ⟨K⟩ := φ.bad_residual_core hm hb hcolor ⟨u,huBad⟩
    let C := φ.cls φ.small
    have hA := φ.a_eq_one_partition ha
    have hxB : x ∉ φ.B := fun h => (Finset.mem_sdiff.mp h).2 (hA.symm ▸ hx)
    have hdeg : (neighbors F φ.B x).card ≤ φ.b+1 := by
      have h := (count_neighbors_mono (Finset.subset_univ φ.B) x).trans (hm.admissible.degree_bound x)
      have := φ.a_add_b
      omega
    have hg := K.replace_bad_pair hm hb hcolor hxB huBad hvBad hwBad huv huw hvw
      (hXY u huY) (hXY v hvY) (hXY w hwY) hdeg
    let X := insert u (insert v (C.erase x))
    let J := insert x (φ.B \ {u,v})
    have hCI : Independent F C := φ.cls_independent _
    have huv' : ¬ F.graph.Adj u v := by
      obtain ⟨f⟩ := hcolor
      let g : (F.induced K.core).graph.Coloring (Fin φ.b) := f.comp
        ⟨fun z => ⟨z.val,(Finset.mem_sdiff.mp z.property).1⟩,fun ha => ha⟩
      exact fun ha => g.valid (show (F.induced K.core).graph.Adj ⟨u,K.bad_sub huBad⟩ ⟨v,K.bad_sub hvBad⟩ from ha)
        (K.core_mono hm hb g _ _ huBad hvBad)
    have hn (y : F.Vertex) (hy : y ∈ Y) : ∀ z ∈ C.erase x, ¬ F.graph.Adj y z := by
      intro z hz ha
      exact (Finset.mem_erase.mp hz).1 (Finset.mem_singleton.mp ((solo_neighbor_iff.mp hy).2 ▸
        Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hz,ha⟩))
    have hXi : Independent F X := by
      apply independent_insert (independent_insert
        (fun u hu v hv => hCI u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
        (hn v hvY))
      intro z hz
      exact (Finset.mem_insert.mp hz).elim (fun h => h.symm ▸ huv') (hn u huY z)
    have huC : u ∉ C := fun h => (Finset.mem_sdiff.mp (hYX huY)).2 (hA.symm ▸ h)
    have hvC : v ∉ C := fun h => (Finset.mem_sdiff.mp (hYX hvY)).2 (hA.symm ▸ h)
    have hXc : X.card = s := by
      have hl := Finset.card_pos.mpr ⟨x,hx⟩
      have hc : C.card = s-1 := by simpa [C,Almost.cls] using φ.sizes φ.small
      change (insert u (insert v (C.erase x))).card = _
      rw [Finset.card_insert_of_notMem (by simp [huv,huC]),
        Finset.card_insert_of_notMem (by simp [hvC]),Finset.card_erase_of_mem hx,hc]
      change 0 < C.card at hl
      omega
    have hJc : J.card = φ.b*s := by
      change (insert x (φ.B \ {u,v})).card = _
      rw [Finset.card_insert_of_notMem (fun h => hxB (Finset.mem_sdiff.mp h).1),
        Finset.card_sdiff_of_subset (Finset.insert_subset (hYX huY) (Finset.singleton_subset_iff.mpr (hYX hvY))),
        φ.B_card,Finset.card_insert_of_notMem (by simpa using huv),Finset.card_singleton]
      have h := Finset.card_le_card (Finset.insert_subset (hYX huY)
        (Finset.singleton_subset_iff.mpr (hYX hvY)))
      simp [huv,φ.B_card] at h
      omega
    have hcover : X ∪ J = Finset.univ := by
      have hU : C ∪ φ.B = Finset.univ := by
        change φ.cls φ.small ∪ φ.B = Finset.univ
        rw [← hA,Almost.B]
        simp
      rw [← hU]
      ext z
      by_cases hz : z = x
      · have hxc : x ∈ C := hx
        simp [J,hz,hxc]
      by_cases hzu : z = u
      · simp [X,hzu,hYX huY]
      by_cases hzv : z = v
      · simp [X,hzv,hYX hvY]
      · simp [X,J,hz,hzu,hzv]
    have hdis : Disjoint X J := by
      apply Finset.disjoint_left.mpr
      intro z hz hzJ
      simp only [X,Finset.mem_insert,Finset.mem_erase] at hz
      simp only [J,Finset.mem_insert,Finset.mem_sdiff,Finset.mem_singleton,not_or] at hzJ
      rcases hz with rfl | rfl | hz <;> rcases hzJ with hzJ | hzJ
      · exact hxB (hzJ ▸ hYX huY)
      · exact hzJ.2.1 rfl
      · exact hxB (hzJ ▸ hYX hvY)
      · exact hzJ.2.2 rfl
      · exact hz.1 hzJ
      · exact (Finset.mem_sdiff.mp hzJ.1).2 (hA.symm ▸ hz.2)
    have hpalette : 1 + φ.b = k := by have := φ.a_add_b; omega
    exact hm.bad (equitable_of_partition hcover hdis hpalette (by simpa using hXc) hJc
      hXi.equitable_one hg)
  apply almost_clique_excluded hm hk (Q := insert x Y) hBD
  · have hx_not : x ∉ Y := fun h => (Finset.mem_sdiff.mp (hYX h)).2 (φ.cls_sub_A _ φ.small_accessible hx)
    rw [Finset.card_insert_of_notMem hx_not]
    change φ.b ≤ Y.card at hxc
    have := φ.a_add_b
    omega
  · intro y hy z hz hne hD
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hXY z ((Finset.mem_insert.mp hz).resolve_left hne.symm)
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (hXY y hy).symm
    have hgood (y : F.Vertex) (hy : y ∈ Y) (hn : y ∉ D) :
        (F.induced (φ.B.erase y)).Equitable φ.b := by
      by_contra h
      exact hn (Finset.mem_inter.mpr ⟨hy,Finset.mem_filter.mpr ⟨hYX hy,h⟩⟩)
    by_contra hno
    have he : ∃ ψ : Almost F k s, 2 ≤ ψ.a ∧ (F.induced ψ.B).graph.Colorable ψ.b :=
      hD.elim (fun h => φ.promote_two_solos hm x y z hy hz hne hno (hgood y hy h))
        (fun h => φ.promote_two_solos hm x z y hz hy hne.symm (fun ha => hno ha.symm) (hgood z hz h))
    obtain ⟨ψ,ha,hcol⟩ := he
    exact hn ψ ha hcol

end
end ChenLihWu.Certificate
