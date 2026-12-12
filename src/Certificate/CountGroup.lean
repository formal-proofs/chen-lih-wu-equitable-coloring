module

public import Certificate.CountWeights

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CountContext

variable {F : FiniteGraph} {k s : ℕ} {S : State F k s} (P : CountContext S)

def eligibleIn (S : State F k s) (G : Finset F.Vertex) (c : Fin k) : Finset F.Vertex :=
  G.filter (eligible S c)

def soloChoice (S : State F k s) (G : Finset F.Vertex) (c : Fin k) : Finset F.Vertex :=
  if h : (eligibleIn S G c).Nonempty then {h.choose} else ∅

def proposalChoice (G : Finset F.Vertex) (c : Fin k) : Finset F.Vertex :=
  if (eligibleIn S G c).Nonempty ∨ c = P.marked ∨ P.repeats = 0 then ∅
  else G.filter (fun x => colorDegree S c x = 2 ∧ x ∉ P.forbidden c)

theorem soloChoice_eligible {G : Finset F.Vertex} {c : Fin k} {x : F.Vertex}
    (hx : x ∈ soloChoice S G c) : x ∈ G ∧ eligible S c x := by
  unfold soloChoice at hx
  split at hx
  · rename_i h
    exact Finset.mem_filter.mp (Finset.mem_singleton.mp hx |>.symm ▸ h.choose_spec)
  · exact (Finset.notMem_empty _ hx).elim

theorem proposalChoice_fields {G : Finset F.Vertex} {c : Fin k} {x : F.Vertex}
    (hx : x ∈ P.proposalChoice G c) :
    x ∈ G ∧ colorDegree S c x = 2 ∧ x ∉ P.forbidden c ∧ ¬ (eligibleIn S G c).Nonempty ∧
      c ≠ P.marked ∧ P.repeats ≠ 0 := by
  unfold proposalChoice at hx
  split at hx
  · exact (Finset.notMem_empty _ hx).elim
  · rename_i h
    obtain ⟨hx,hdeg,havoid⟩ := Finset.mem_filter.mp hx
    exact ⟨hx,hdeg,havoid,fun he => h (Or.inl he),fun he => h (Or.inr (Or.inl he)),
      fun he => h (Or.inr (Or.inr he))⟩

theorem soloChoice_card_le (G : Finset F.Vertex) (c : Fin k) :
    (soloChoice S G c).card ≤ 1 := by
  unfold soloChoice
  split <;> simp

def groupWeight (G : Finset F.Vertex) (c : Fin k) : ℚ :=
  P.weight c * ((soloChoice S G c).card + (P.proposalChoice G c).card / (2 * (S.φ.b : ℚ) - 1))

private def credit (G : Finset F.Vertex) (c : Fin k) (x : F.Vertex) : ℚ :=
  (2 - (colorDegree S c x : ℚ)) / G.card +
    if c ≠ P.marked ∧ x ∉ P.forbidden c then P.rate / P.unmarked.card else 0

private theorem rate_card_le {G : Finset F.Vertex} (hG : G.card ≤ S.φ.b - 2) :
    P.rate * G.card ≤ P.repeats := by
  by_cases hb : S.φ.b = 2
  · simp [rate,hb]
  have hbp : (2 : ℚ) < S.φ.b := by exact_mod_cast
    (show 2 < S.φ.b by have := P.residual_ge; omega)
  have hg : (G.card : ℚ) ≤ (S.φ.b : ℚ) - 2 := by
    have hg' : (G.card : ℚ) + 2 ≤ S.φ.b := by exact_mod_cast
      (show G.card + 2 ≤ S.φ.b by have := P.residual_ge; omega)
    linarith
  calc
    _ ≤ P.rate * ((S.φ.b : ℚ) - 2) := mul_le_mul_of_nonneg_left hg P.rate_nonneg
    _ = _ := by rw [rate,div_mul_cancel₀ _ (by linarith)]

set_option maxHeartbeats 1000000 in
private theorem sum_credit_class (hm : Minimal k s F) {G : Finset F.Vertex}
    (hnG : G.Nonempty) (hG : G ⊆ S.φ.B) (hsize : G.card ≤ S.φ.b - 2) {c : Fin k} (hc : c ∈ P.labels) :
    (∑ x ∈ G, P.credit G c x) ≤ P.groupWeight G c := by
  classical
  have hn : 0 < (G.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hnG
  have hN : 0 < (P.unmarked.card : ℚ) := by exact_mod_cast P.unmarked_pos
  have hP : 0 ≤ P.rate / P.unmarked.card := div_nonneg P.rate_nonneg hN.le
  have hrCard : P.rate * G.card ≤ P.repeats := P.rate_card_le hsize
  have hb2 : (2 : ℚ) ≤ S.φ.b := by exact_mod_cast P.residual_ge
  have hcard : (G.card : ℚ) ≤ P.unmarked.card := by
    have hrep := P.repeats_le
    have hn' := P.unmarked_card
    have ha := P.card_labels
    exact_mod_cast (show G.card ≤ P.unmarked.card by omega)
  by_cases he : (eligibleIn S G c).Nonempty
  · have hFirst : ∑ x ∈ G, (2 - (colorDegree S c x : ℚ)) / G.card ≤ 1 := by
      calc
        _ ≤ ∑ _x ∈ G, (1 : ℚ) / G.card := by
          apply Finset.sum_le_sum
          intro x hx
          have hp : (1 : ℚ) ≤ colorDegree S c x := by exact_mod_cast P.degree_pos hm hc (hG hx)
          exact div_le_div_of_nonneg_right (by linarith) hn.le
        _ = _ := by simp [hn.ne']
    have hSolo : P.groupWeight G c = P.weight c := by
      simp [groupWeight,soloChoice,proposalChoice,he]
    rw [hSolo]
    simp only [credit,Finset.sum_add_distrib]
    by_cases hmark : c = P.marked
    · simpa [hmark,weight] using hFirst
    · have hRest : ∑ x ∈ G, (if c ≠ P.marked ∧ x ∉ P.forbidden c then
          P.rate / (P.unmarked.card : ℚ) else 0) ≤ (P.repeats : ℚ) / P.unmarked.card := by
        calc
          _ ≤ ∑ _x ∈ G, P.rate / (P.unmarked.card : ℚ) := by
            apply Finset.sum_le_sum
            intro x hx
            split
            · exact le_rfl
            · exact hP
          _ = (P.rate * G.card) / P.unmarked.card := by
            simp only [Finset.sum_const,nsmul_eq_mul]
            ring
          _ ≤ _ := div_le_div_of_nonneg_right hrCard hN.le
      rw [weight,ite_eq_right hmark]
      linarith
  · have hSolo : (soloChoice S G c).card = 0 := by simp [soloChoice,he]
    rw [groupWeight,hSolo,Nat.cast_zero,zero_add]
    by_cases hmark : c = P.marked
    · have hProp : P.proposalChoice G c = ∅ := by simp [proposalChoice,hmark]
      rw [hProp,Finset.card_empty,Nat.cast_zero,zero_div,mul_zero]
      apply Finset.sum_nonpos
      intro x hx
      have hdeg := P.degree_pos hm hc (hG hx)
      have hne : colorDegree S c x ≠ 1 := fun hd => he ⟨x,Finset.mem_filter.mpr ⟨hx,hd⟩⟩
      have hdeg' : (2 : ℚ) ≤ colorDegree S c x := by exact_mod_cast
        (show 2 ≤ colorDegree S c x by omega)
      rw [credit,ite_eq_right (fun h => h.1 hmark),add_zero]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hn.le
    · have hprice : P.weight c * ((P.proposalChoice G c).card / (2 * (S.φ.b : ℚ) - 1)) =
          (P.proposalChoice G c).card / (P.unmarked.card : ℚ) := by
        calc
          _ = (P.proposalChoice G c).card * (P.weight c / (2 * (S.φ.b : ℚ) - 1)) := by ring
          _ = _ := by rw [P.weight_price hmark]; ring
      rw [hprice]
      have hsum : (∑ x ∈ G, if x ∈ P.proposalChoice G c then 1 / (P.unmarked.card : ℚ) else 0) =
          (P.proposalChoice G c).card / (P.unmarked.card : ℚ) := by
        have hsub : P.proposalChoice G c ⊆ G := fun x hx => (P.proposalChoice_fields hx).1
        rw [← Finset.sum_filter]
        rw [show G.filter (fun x => x ∈ P.proposalChoice G c) = P.proposalChoice G c by
          ext x; exact Finset.mem_filter.trans ⟨And.right,fun hx => ⟨hsub hx,hx⟩⟩]
        simp [div_eq_mul_inv]
      rw [← hsum]
      apply Finset.sum_le_sum
      intro x hx
      have hdeg := P.degree_pos hm hc (hG hx)
      have hne : colorDegree S c x ≠ 1 := fun hd => he ⟨x,Finset.mem_filter.mpr ⟨hx,hd⟩⟩
      have hdeg' : (2 : ℚ) ≤ colorDegree S c x := by exact_mod_cast
        (show 2 ≤ colorDegree S c x by omega)
      by_cases hxp : x ∈ P.proposalChoice G c
      · obtain ⟨_,hd,hz,_,_,_⟩ := P.proposalChoice_fields hxp
        rw [credit,ite_eq_left ⟨hmark,hz⟩,hd,ite_eq_left hxp]
        simp only [Nat.cast_ofNat,sub_self,zero_div,zero_add]
        exact div_le_div_of_nonneg_right P.rate_le_one hN.le
      · rw [ite_eq_right hxp]
        by_cases hz : x ∈ P.forbidden c
        · rw [credit,ite_eq_right (fun h => h.2 hz),add_zero]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) hn.le
        · by_cases ht : P.repeats = 0
          · simp only [credit,P.rate_zero ht,zero_div,ite_self,add_zero]
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) hn.le
          · have hd : colorDegree S c x ≠ 2 := fun h =>
              hxp (by simp [proposalChoice,he,hmark,ht,hz,h,hx])
            have hx3 : (3 : ℚ) ≤ colorDegree S c x := by exact_mod_cast
              (show 3 ≤ colorDegree S c x by omega)
            have hr : P.rate / (P.unmarked.card : ℚ) ≤ 1 / (G.card : ℚ) :=
              (div_le_div_of_nonneg_right P.rate_le_one hN.le).trans
                (div_le_div_of_nonneg_left (by decide : (0 : ℚ) ≤ 1) hn hcard)
            have hneg : (2 - (colorDegree S c x : ℚ)) / G.card ≤ -1 / G.card :=
              div_le_div_of_nonneg_right (by linarith) hn.le
            rw [neg_div] at hneg
            rw [credit,ite_eq_left ⟨hmark,hz⟩]
            linarith [hr,hneg]

set_option maxHeartbeats 800000 in
private theorem sum_credit_vertex (hm : Minimal k s F) {G : Finset F.Vertex}
    (hG : 0 < G.card) {x : F.Vertex} (hx : x ∈ S.φ.B)
    (d : ℕ) (hd : (neighbors F S.φ.B x).card = d) :
    ((S.φ.b : ℚ) - P.repeats + d) / G.card + P.rate * (1 - P.fraction x) ≤
      ∑ c ∈ P.labels, P.credit G c x := by
  classical
  have hN : 0 < (P.unmarked.card : ℚ) := by exact_mod_cast P.unmarked_pos
  have hbound := P.degree_sum hm hx
  rw [hd] at hbound
  have hbound' : (∑ c ∈ P.labels, (colorDegree S c x : ℚ)) + d ≤ P.labels.card + S.φ.b := by
    exact_mod_cast hbound
  have hbase : ((S.φ.b : ℚ) - P.repeats + d) / G.card ≤
      ∑ c ∈ P.labels, (2 - (colorDegree S c x : ℚ)) / G.card := by
    rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    exact div_le_div_of_nonneg_right (by linarith [P.labels_q]) (by positivity)
  let V := P.unmarked.filter (fun c => x ∈ P.forbidden c)
  let U := P.unmarked.filter (fun c => x ∉ P.forbidden c)
  have hUV : V.card + U.card = P.unmarked.card :=
    Finset.card_filter_add_card_filter_not _
  have hUV' : (V.card : ℚ) + U.card = P.unmarked.card := by exact_mod_cast hUV
  have he : P.labels.filter (fun c => c ≠ P.marked ∧ x ∉ P.forbidden c) = U := by
    ext c
    simp only [U,unmarked,Finset.mem_filter,Finset.mem_erase]
    tauto
  have hbonus :
      (∑ c ∈ P.labels, if c ≠ P.marked ∧ x ∉ P.forbidden c then
        P.rate / (P.unmarked.card : ℚ) else 0) = P.rate * (1 - P.fraction x) := by
    rw [← Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul]
    have hU' : (U.card : ℚ) = P.unmarked.card - V.card := by linarith
    change (U.card : ℚ) * (P.rate / P.unmarked.card) = P.rate * (1 - (V.card : ℚ) / P.unmarked.card)
    rw [hU']
    field_simp
  simp only [credit,Finset.sum_add_distrib]
  rw [hbonus]
  linarith

/-- A group of equally sized degrees supplies its share of the lower bound,
using one solo representative when possible and proposals otherwise. -/
theorem group_lower_bound (hm : Minimal k s F) (G : Finset F.Vertex) (hGn : G.Nonempty)
    (hG : G ⊆ S.φ.B) (hsize : G.card ≤ S.φ.b - 2)
    (d : ℕ) (hd : ∀ x ∈ G, (neighbors F S.φ.B x).card = d) :
    (d : ℚ) + G.card + 2 - P.rate * P.budget G ≤
      ∑ c ∈ P.labels, P.groupWeight G c := by
  classical
  have hGn' : 0 < G.card := Finset.card_pos.mpr hGn
  have hp : 0 < (G.card : ℚ) := by exact_mod_cast hGn'
  have hsum := Finset.sum_le_sum (s := P.labels) (fun c hc => P.sum_credit_class hm hGn hG hsize hc)
  rw [Finset.sum_comm] at hsum
  have hlower := Finset.sum_le_sum (s := G) (fun x hx => P.sum_credit_vertex hm hGn' (hG hx) d (hd x hx))
  have he : (∑ x ∈ G, (((S.φ.b : ℚ) - P.repeats + d) / G.card + P.rate * (1 - P.fraction x))) =
      (S.φ.b : ℚ) - P.repeats + d + P.rate * ((G.card : ℚ) - P.budget G) := by
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
      ← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [mul_div_cancel₀ _ hp.ne']
    rfl
  rw [he] at hlower
  have hb : 2 < S.φ.b := by omega
  have hb' : (2 : ℚ) < S.φ.b := by exact_mod_cast hb
  have hr : P.rate * ((S.φ.b : ℚ) - 2) = P.repeats := by
    unfold rate
    exact div_mul_cancel₀ _ (by linarith)
  have hGle : (G.card : ℚ) ≤ (S.φ.b : ℚ) - 2 := by
    have h : (G.card : ℚ) + 2 ≤ S.φ.b := by exact_mod_cast
      (show G.card + 2 ≤ S.φ.b by omega)
    linarith
  have hineq := mul_nonneg (sub_nonneg.mpr P.rate_le_one) (sub_nonneg.mpr hGle)
  nlinarith

end CountContext

end
end ChenLihWu.Certificate
