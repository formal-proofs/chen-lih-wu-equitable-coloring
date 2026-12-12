module

public import Certificate.ResidualPartition

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

variable {F : FiniteGraph} {k s : ℕ}

theorem Minimal.equitable_induced_smaller (hm : Minimal k s F) {X : Finset F.Vertex}
    (hX : X.card ≤ k*(s-1)) : (F.induced X).Equitable k := by
  classical
  let H := F.induced X
  have hk : 0 < k := by have := hm.palette_ge; omega
  let p := (k-X.card % k) % k
  have hp : p < k := Nat.mod_lt _ hk
  have hn : k ∣ X.card+p := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod]
    have hm := Nat.mod_lt X.card hk
    by_cases hz : X.card % k = 0
    · simp [p,hz]
    · have hp' : k-X.card % k < k := by omega
      simp only [p,Nat.mod_eq_of_lt hp']
      rw [Nat.add_sub_of_le (Nat.le_of_lt hm),Nat.mod_self]
  obtain ⟨t,ht⟩ := hn
  let J := H.sum (.clique p)
  have ho : H.order + p = k*t := by change Fintype.card X + p = _; rw [Fintype.card_coe]; exact ht
  have hJ : J.order = k*t := by
    simpa only [← Nat.card_eq_fintype_card,J,FiniteGraph.order,FiniteGraph.sum,
      FiniteGraph.clique,Nat.card_sum,Nat.card_fin,Fintype.card_fin] using ho
  have hs : t < s := by
    by_contra! h
    have hh := Nat.mul_le_mul_left k h
    have hsk : 0 < s := by
      by_contra! h'
      have hs0 : s = 0 := by omega
      have hord := hm.order_eq
      rw [hs0,Nat.mul_zero] at hord
      exact hm.bad (by
        let : IsEmpty F.Vertex := Fintype.card_eq_zero_iff.mp hord
        exact ⟨SimpleGraph.Coloring.mk (fun v => isEmptyElim v) (fun {v} => isEmptyElim v),
          fun _ _ => by simp [colorClassSize]⟩)
    have he : k*(s-1)+k = k*s := by rw [← Nat.mul_succ]; congr 1; omega
    omega
  apply restrict_clique_padding H ho
  by_contra h
  exact hm.order_min t hs _ ⟨J,Admissible.sum (Admissible.induced hm.admissible X)
    (Admissible.clique p hp),hJ,rfl,h⟩

private theorem perm_between_finsets {α : Type} [Fintype α] {S T : Finset α} (h : S.card = T.card) :
    ∃ e : Equiv.Perm α, ∀ a, e a ∈ T ↔ a ∈ S := by
  classical
  let e₁ : ↥S ≃ ↥T := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,h])
  let e₂ : {a // a ∉ S} ≃ {a // a ∉ T} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,Fintype.card_coe,Fintype.card_coe,h])
  let e := (Equiv.sumCompl (· ∈ S)).symm.trans
    ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨e,?_⟩
  intro a
  by_cases ha : a ∈ S
  · have h : e a ∈ T := by
      simp only [e,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos ha]
      exact (e₁ ⟨a,ha⟩).property
    simp [ha,h]
  · have h : e a ∉ T := by
      simp only [e,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_neg ha]
      exact (e₂ ⟨a,ha⟩).property
    simp [ha,h]

/-- Equitable component colorings can be joined by matching larger classes
on one side with smaller classes on the other. -/
theorem equitable_component_union (hk : 0 < k) {X Y : Finset F.Vertex}
    (hd : Disjoint X Y) (hcover : X ∪ Y = Finset.univ) (ho : F.order = k*s)
    (hn : ∀ x ∈ X, ∀ y ∈ Y, ¬ F.graph.Adj x y)
    (hX : (F.induced X).Equitable k) (hY : (F.induced Y).Equitable k) : F.Equitable k := by
  classical
  obtain ⟨f,hf⟩ := hX
  obtain ⟨g,hg⟩ := hY
  let a := X.card / k
  let b := Y.card / k
  let r := X.card % k
  let t := Y.card % k
  have hA : (F.induced X).order = k*a+r := by
    change Fintype.card X = _
    rw [Fintype.card_coe]
    exact (Nat.mod_add_div X.card k).symm.trans (Nat.add_comm _ _)
  have hB : (F.induced Y).order = k*b+t := by
    change Fintype.card Y = _
    rw [Fintype.card_coe]
    exact (Nat.mod_add_div Y.card k).symm.trans (Nat.add_comm _ _)
  have hrt : r < k ∧ t < k := ⟨Nat.mod_lt _ hk,Nat.mod_lt _ hk⟩
  obtain ⟨L,hLc,hL⟩ := equitable_profile hf hrt.1 hA
  obtain ⟨R,hRc,hR⟩ := equitable_profile hg hrt.2 hB
  have hsum : k*(a+b)+(r+t) = k*s := by
    have hc : X.card + Y.card = k*s := by
      rw [← Finset.card_union_of_disjoint hd,hcover,Finset.card_univ]
      exact ho
    change Fintype.card X = _ at hA
    change Fintype.card Y = _ at hB
    rw [Fintype.card_coe] at hA hB
    rw [Nat.mul_add]
    omega
  have hdiv : k ∣ r+t := by
    have he := Nat.dvd_sub (k.dvd_mul_right s) (k.dvd_mul_right (a+b))
    rwa [← hsum,Nat.add_sub_cancel_left] at he
  obtain ⟨j,hj⟩ := hdiv
  have hj' : j ≤ 1 := by
    by_contra! hb
    have hm := Nat.mul_le_mul_left k (show 2 ≤ j by omega)
    rw [Nat.mul_two] at hm
    omega
  have hcases : r+t = 0 ∨ r+t = k := by
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with h | h <;> simp [hj,h]
  have hequitable : (F.induced (X ∪ Y)).Equitable k := by
    rcases hcases with h0 | h1
    · obtain ⟨h,hh⟩ := color_union hd hn f g
      have hL0 : L = ∅ := Finset.card_eq_zero.mp (by omega)
      have hR0 : R = ∅ := Finset.card_eq_zero.mp (by omega)
      have hsz (i : Fin k) : colorClassSize h i = a+b := by rw [hh,hL,hR]; simp [hL0,hR0]
      exact ⟨h,fun i j => by rw [hsz,hsz]; omega⟩
    · let L' := Finset.univ \ L
      have heq : R.card = L'.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
        omega
      obtain ⟨e,he⟩ := perm_between_finsets heq
      let g' := (F.induced Y).graph.recolorOfEquiv e g
      obtain ⟨h,hh⟩ := color_union hd hn f g'
      have hsz (i : Fin k) : colorClassSize h i = a+b+1 := by
        have he' : e.symm i ∈ R ↔ i ∉ L := by simpa [L'] using (he (e.symm i)).symm
        rw [hh,hL,colorClassSize_relabel,hR]
        by_cases hi : i ∈ L <;> simp [hi,he'] <;> omega
      exact ⟨h,fun i j => by rw [hsz,hsz]; omega⟩
  rw [hcover] at hequitable
  let e : (F.induced Finset.univ).graph ≃g F.graph := ⟨{
    toFun := Subtype.val
    invFun := fun v => ⟨v,Finset.mem_univ v⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl },Iff.rfl⟩
  exact FiniteGraph.equitable_of_iso e.symm hequitable

theorem Minimal.equitable_of_large_colored_component (hm : Minimal k s F)
    {X : Finset F.Vertex} (hX : k ≤ X.card) (hc : (F.induced X).Equitable k)
    (hclosed : ∀ x ∈ X, ∀ y ∉ X, ¬ F.graph.Adj x y) : False := by
  classical
  let Y := Finset.univ \ X
  have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
  rw [Finset.card_univ,show Fintype.card F.Vertex = k*s from hm.order_eq] at hadd
  have hy : Y.card ≤ k*(s-1) := by
    have hs : 1 ≤ s := by
      by_contra! h
      have hs : s = 0 := by omega
      rw [hs,Nat.mul_zero] at hadd
      have hk := hm.palette_ge
      omega
    have he : k*(s-1)+k = k*s := by rw [← Nat.mul_succ]; congr 1; omega
    change Y.card + X.card = _ at hadd
    omega
  have hd : Disjoint X Y := Finset.disjoint_sdiff
  have hcover : X ∪ Y = Finset.univ := by simp [Y]
  exact hm.bad (equitable_component_union (by have := hm.palette_ge; omega) hd hcover hm.order_eq
    (fun x hx y hy => hclosed x hx y (Finset.mem_sdiff.mp hy).2) hc (hm.equitable_induced_smaller hy))

end
end ChenLihWu.Certificate
