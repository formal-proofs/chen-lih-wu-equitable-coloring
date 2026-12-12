module

public import Certificate.CountWeights

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CountContext

variable {F : FiniteGraph} {k s : ℕ} {S : State F k s} (P : CountContext S)

set_option maxHeartbeats 900000 in
/-- Repeating the largest unmarked rows meets the uniform fractional weight. -/
theorem choose_repeat (f : Fin k → ℚ) :
    ∃ R ⊆ P.unmarked, R.card = P.repeats ∧
      (∑ c ∈ P.labels, P.weight c * f c) ≤ (∑ c ∈ P.labels, f c) + ∑ c ∈ R, f c := by
  classical
  have hN : 0 < (P.unmarked.card : ℚ) := by exact_mod_cast P.unmarked_pos
  have hle : P.repeats ≤ P.unmarked.card := by
    rw [P.unmarked_card,P.card_labels]
    have := P.residual_ge
    have := P.repeats_le
    omega
  let V := (P.unmarked).powersetCard P.repeats
  obtain ⟨R,hR,hmax⟩ := V.exists_max_image (fun X => ∑ c ∈ X, f c)
    (Finset.powersetCard_nonempty.mpr hle)
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hR
  let U := P.unmarked \ R
  have htop (u : Fin k) (hu : u ∈ U) (r : Fin k) (hr : r ∈ R) : f u ≤ f r := by
    obtain ⟨huA,huR⟩ := Finset.mem_sdiff.mp hu
    let R' := insert u (R.erase r)
    have hR' : R' ∈ V := by
      apply Finset.mem_powersetCard.mpr
      refine ⟨Finset.insert_subset_iff.mpr ⟨huA,(Finset.erase_subset _ _).trans hsub⟩,?_⟩
      change (insert u (R.erase r)).card = _
      rw [Finset.card_insert_of_notMem (fun h => huR (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hr]
      have := Finset.card_pos.mpr ⟨r,hr⟩
      omega
    have h' := hmax R' hR'
    change (∑ c ∈ insert u (R.erase r), f c) ≤ ∑ c ∈ R, f c at h'
    rw [Finset.sum_insert (fun h => huR (Finset.mem_of_mem_erase h)), ← Finset.sum_erase_add (f := f) R hr] at h'
    linarith
  have hcross : (P.repeats : ℚ) * (∑ u ∈ U, f u) ≤ (U.card : ℚ) * (∑ r ∈ R, f r) := by
    have h := Finset.sum_le_sum (s := R) (fun r hr =>
      Finset.sum_le_sum (s := U) (fun u hu => htop u hu r hr))
    simp only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,hcard] at h
    exact h
  have hsplit : (∑ u ∈ U, f u) + ∑ r ∈ R, f r = ∑ c ∈ P.unmarked, f c := by
    rw [← Finset.sum_union Finset.disjoint_sdiff.symm,Finset.sdiff_union_of_subset hsub]
  have hU : (U.card : ℚ) + P.repeats = P.unmarked.card := by exact_mod_cast
    (show U.card + P.repeats = P.unmarked.card from hcard ▸ Finset.card_sdiff_add_card_eq_card hsub)
  have hcomp : (P.repeats : ℚ) / P.unmarked.card * (∑ c ∈ P.unmarked, f c) ≤
      ∑ r ∈ R, f r := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hN).mpr
    rw [← hsplit,← hU,mul_add,mul_add]
    linarith only [hcross]
  refine ⟨R,hsub,hcard,?_⟩
  have h : (∑ c ∈ P.labels, P.weight c * f c) =
      (∑ c ∈ P.labels, f c) + (P.repeats : ℚ) / P.unmarked.card * ∑ c ∈ P.unmarked, f c := by
    have h₁ := Finset.sum_erase_add (f := fun c => P.weight c * f c) P.labels P.marked_mem
    have h₂ := Finset.sum_erase_add (f := f) P.labels P.marked_mem
    change ((∑ c ∈ P.unmarked, P.weight c * f c) + P.weight P.marked * f P.marked) = _ at h₁
    change ((∑ c ∈ P.unmarked, f c) + f P.marked) = _ at h₂
    have h₃ : (∑ c ∈ P.unmarked, P.weight c * f c) =
        (∑ c ∈ P.unmarked, f c) + (P.repeats : ℚ) / P.unmarked.card * ∑ c ∈ P.unmarked, f c := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c hc
      rw [weight,ite_eq_right (Finset.mem_erase.mp hc).1,add_mul,one_mul]
    rw [← h₁,← h₂,h₃,weight,ite_eq_left rfl,one_mul]
    ring
  rw [h]
  exact add_le_add_right hcomp _

/-- The map sends a repeated label to a color used twice and sends pairs of
other labels to the remaining colors. -/
structure Pairing (P : CountContext S) (R : Finset (Fin k)) where
  assign : Fin k → Fin S.φ.b
  weight_two : ∀ p, (∑ c ∈ P.labels.filter (fun c => assign c = p),
    (1 + if c ∈ R then 1 else 0 : ℕ)) = 2

set_option maxHeartbeats 1600000 in
theorem pairing_of_repeat {R : Finset (Fin k)} (hR : R ⊆ P.unmarked) (hcard : R.card = P.repeats) :
    Nonempty (Pairing P R) := by
  classical
  let A := P.labels \ R
  have hRsub : R ⊆ P.labels := hR.trans (Finset.erase_subset _ _)
  have hA : A.card = 2 * (S.φ.b - P.repeats) := by
    have hsplit : A.card + R.card = P.labels.card := Finset.card_sdiff_add_card_eq_card hRsub
    rw [hcard,P.card_labels] at hsplit
    have := P.repeats_le
    have := P.residual_ge
    omega
  let e : R ≃ Fin P.repeats := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_fin,hcard])
  let q : A ≃ Fin (S.φ.b-P.repeats) × Bool := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,hA,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm])
  let g : (Fin P.repeats ⊕ Fin (S.φ.b-P.repeats)) ≃ Fin S.φ.b := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    have := P.repeats_le
    have := P.residual_ge
    omega)
  let f (c : Fin k) : Fin S.φ.b := if hc : c ∈ R then g (.inl (e ⟨c,hc⟩))
    else if h : c ∈ A then g (.inr (q ⟨c,h⟩).1) else ⟨0,by have := P.residual_ge; omega⟩
  have fR (c : R) : f c.val = g (.inl (e c)) := dite_eq_left c.property
  have fA (c : A) : f c.val = g (.inr (q c).1) := by
    dsimp [f]
    rw [dite_eq_right (Finset.mem_sdiff.mp c.property).2,ite_eq_left c.property]
  refine ⟨⟨f,?_⟩⟩
  intro p
  have hp := g.apply_symm_apply p
  cases he : g.symm p with
  | inl i =>
    rw [he] at hp
    let c := e.symm i
    have hc : P.labels.filter (fun j => f j = p) = {c.val} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨hj,hjp⟩
        by_cases hjR : j ∈ R
        · have h := fR ⟨j,hjR⟩
          have hh := g.injective (h.symm.trans (hjp.trans hp.symm))
          exact congrArg Subtype.val (e.injective ((Sum.inl_injective hh).trans (e.apply_symm_apply i).symm))
        · have h := fA ⟨j,Finset.mem_sdiff.mpr ⟨hj,hjR⟩⟩
          have hh := g.injective (h.symm.trans (hjp.trans hp.symm))
          cases hh
      · rintro rfl
        exact ⟨hRsub c.property,(fR c).trans (by rw [show e c = i from e.apply_symm_apply i,hp])⟩
    rw [hc,Finset.sum_singleton,ite_eq_left c.property]
  | inr i =>
    rw [he] at hp
    let a := q.symm (i,false)
    let b := q.symm (i,true)
    have hab : a.val ≠ b.val := fun h => by
      have h' : (i,false) = (i,true) := (q.apply_symm_apply _).symm.trans
        ((congrArg q (Subtype.ext h)).trans (q.apply_symm_apply _))
      cases h'
    have hc : P.labels.filter (fun j => f j = p) = {a.val,b.val} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨hj,hjp⟩
        by_cases hjR : j ∈ R
        · have h := fR ⟨j,hjR⟩
          have hh := g.injective (h.symm.trans (hjp.trans hp.symm))
          cases hh
        · let c : A := ⟨j,Finset.mem_sdiff.mpr ⟨hj,hjR⟩⟩
          have h := fA c
          have h' : (q c).1 = i := Sum.inr_injective (g.injective (h.symm.trans (hjp.trans hp.symm)))
          cases hbool : (q c).2 with
          | false =>
            have ht : q c = q a := (Prod.ext h' hbool).trans (q.apply_symm_apply (i,false)).symm
            exact Or.inl (congrArg Subtype.val (q.injective ht))
          | true =>
            have ht : q c = q b := (Prod.ext h' hbool).trans (q.apply_symm_apply (i,true)).symm
            exact Or.inr (congrArg Subtype.val (q.injective ht))
      · rintro (rfl | rfl)
        · exact ⟨(Finset.mem_sdiff.mp a.property).1,(fA a).trans (by
            rw [show q a = (i,false) from q.apply_symm_apply _,hp])⟩
        · exact ⟨(Finset.mem_sdiff.mp b.property).1,(fA b).trans (by
            rw [show q b = (i,true) from q.apply_symm_apply _,hp])⟩
    have haR : a.val ∉ R := (Finset.mem_sdiff.mp a.property).2
    have hbR : b.val ∉ R := (Finset.mem_sdiff.mp b.property).2
    rw [hc,Finset.sum_insert (fun h => hab (Finset.mem_singleton.mp h)),Finset.sum_singleton,
      ite_eq_right haR,ite_eq_right hbR]

namespace Pairing

variable {P} {R : Finset (Fin k)} (E : Pairing P R)

def lists (x : F.Vertex) : Finset (Fin S.φ.b) :=
  Finset.univ \ (P.labels.filter (fun c => ¬ eligible S c x)).image E.assign

theorem degree_le_list (hm : Minimal k s F) {x : F.Vertex} (hx : x ∈ S.φ.B) :
    (neighbors F S.φ.B x).card ≤ (E.lists x).card := by
  have hc := P.ineligible_bound hm hx
  have hd := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ ((P.labels.filter (fun c => ¬ eligible S c x)).image E.assign))
  change (E.lists x).card + _ = _ at hd
  rw [Finset.card_univ,Fintype.card_fin] at hd
  have he := Finset.card_image_le (s := P.labels.filter (fun c => ¬ eligible S c x)) (f := E.assign)
  omega

theorem eligible_of_list {x : F.Vertex} {c : Fin k} (hc : c ∈ P.labels)
    (h : E.assign c ∈ E.lists x) : eligible S c x := by
  by_contra he
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨hc,he⟩,rfl⟩)

def singles (E : Pairing P R) (U : Finset F.Vertex) (f : F.Vertex → Fin S.φ.b) (c : Fin k) :=
  if c ∈ P.labels then U.filter (fun x => f x = E.assign c) else ∅

theorem singles_sum (hR : R ⊆ P.labels) (U : Finset F.Vertex) (f : F.Vertex → Fin S.φ.b) :
    (∑ c ∈ P.labels, (E.singles U f c).card) + (∑ c ∈ R, (E.singles U f c).card) = 2 * U.card := by
  classical
  have eqsum : (∑ c ∈ P.labels, (E.singles U f c).card) + (∑ c ∈ R, (E.singles U f c).card) =
      ∑ c ∈ P.labels, (1 + if c ∈ R then 1 else 0) * (E.singles U f c).card := by
    have hfilter : P.labels.filter (fun c => c ∈ R) = R := by
      ext c
      exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨hR h,h⟩⟩
    have hsum := congrArg (fun T : Finset (Fin k) => ∑ c ∈ T, (E.singles U f c).card) hfilter
    change (∑ c ∈ P.labels.filter (fun c => c ∈ R), (E.singles U f c).card) = _ at hsum
    rw [← hsum,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    by_cases he : c ∈ R <;> simp [he,two_mul]
  rw [eqsum]
  have hi (c : Fin k) (hc : c ∈ P.labels) : (E.singles U f c).card =
      ∑ x ∈ U, if f x = E.assign c then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter,singles,ite_eq_left hc]
    simp
  calc
    _ = ∑ c ∈ P.labels, ∑ x ∈ U,
        if f x = E.assign c then (1 + if c ∈ R then 1 else 0 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [hi c hc,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      split <;> simp_all
    _ = _ := by
      rw [Finset.sum_comm]
      calc
        _ = ∑ _x ∈ U, 2 := by
          apply Finset.sum_congr rfl
          intro x hx
          simp_rw [eq_comm (a := f x)]
          rw [← Finset.sum_filter,E.weight_two]
        _ = _ := by simp [Nat.mul_comm]

end Pairing

end CountContext

end
end ChenLihWu.Certificate
