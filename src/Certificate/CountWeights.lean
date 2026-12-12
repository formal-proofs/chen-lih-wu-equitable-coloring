module

public import Certificate.ParitySwap
public import Certificate.AccessBasics
public import Certificate.Representatives

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

/-- The classes and forbidden sets used for one application of Lemma 7.2. -/
structure CountContext {F : FiniteGraph} {k s : ℕ} (S : State F k s) where
  labels : Finset (Fin k)
  marked : Fin k
  forbidden : Fin k → Finset F.Vertex
  repeats : ℕ
  cap : ℕ
  residual_ge : 2 ≤ S.φ.b
  repeats_le : repeats ≤ S.φ.b - 2
  accessible : labels ⊆ S.φ.accessible
  card_labels : labels.card = 2 * S.φ.b - repeats
  marked_mem : marked ∈ labels
  cap_bound : ∀ c ∈ labels, c ≠ marked → (forbidden c).card ≤ cap

namespace CountContext

variable {F : FiniteGraph} {k s : ℕ} {S : State F k s} (P : CountContext S)

def unmarked : Finset (Fin k) := P.labels.erase P.marked

def colorDegree (S : State F k s) (c : Fin k) (x : F.Vertex) : ℕ :=
  (neighbors F (S.φ.cls c) x).card

def eligible (S : State F k s) (c : Fin k) (x : F.Vertex) : Prop := colorDegree S c x = 1

def weight (c : Fin k) : ℚ :=
  if c = P.marked then 1 else 1 + (P.repeats : ℚ) / P.unmarked.card

def rate : ℚ := (P.repeats : ℚ) / ((S.φ.b : ℚ) - 2)

def lossRatio (S : State F k s) : ℚ := ((S.φ.b : ℚ) - 2) / ((S.φ.b : ℚ) - 1)

def fraction (x : F.Vertex) : ℚ :=
  ((P.unmarked.filter (fun c => x ∈ P.forbidden c)).card : ℚ) / P.unmarked.card

def budget (G : Finset F.Vertex) : ℚ := ∑ x ∈ G, P.fraction x

theorem labels_q : (P.labels.card : ℚ) = 2 * S.φ.b - P.repeats := by
  have h := P.repeats_le
  have hb := P.residual_ge
  have hc : (P.labels.card : ℚ) + P.repeats = 2*S.φ.b := by
    exact_mod_cast (show P.labels.card + P.repeats = 2*S.φ.b by rw [P.card_labels]; omega)
  linarith

theorem unmarked_card : P.unmarked.card = P.labels.card - 1 :=
  Finset.card_erase_of_mem P.marked_mem

theorem unmarked_pos : 0 < P.unmarked.card := by
  rw [P.unmarked_card,P.card_labels]
  have := P.repeats_le
  have := P.residual_ge
  omega

theorem unmarked_q : (P.unmarked.card : ℚ) = 2 * S.φ.b - P.repeats - 1 := by
  have hp := P.unmarked_pos
  have hn : P.unmarked.card + 1 = P.labels.card := by
    rw [P.unmarked_card]
    have := Finset.card_pos.mpr ⟨P.marked,P.marked_mem⟩
    omega
  have h : (P.unmarked.card : ℚ) + 1 = P.labels.card := by exact_mod_cast hn
  linarith [P.labels_q]

theorem rate_nonneg : 0 ≤ P.rate := by
  unfold rate
  apply div_nonneg (by positivity)
  have h := P.residual_ge
  have h' : (2 : ℚ) ≤ S.φ.b := by exact_mod_cast h
  linarith

theorem rate_le_one : P.rate ≤ 1 := by
  by_cases hb : S.φ.b = 2
  · simp [rate,hb]
  have hb' : (2 : ℚ) < S.φ.b := by
    exact_mod_cast (show 2 < S.φ.b by have := P.residual_ge; omega)
  apply (div_le_iff₀ (by linarith : (0 : ℚ) < (S.φ.b : ℚ)-2)).mpr
  have h : (P.repeats : ℚ) + 2 ≤ S.φ.b := by
    exact_mod_cast (show P.repeats + 2 ≤ S.φ.b by have := P.residual_ge; have := P.repeats_le; omega)
  linarith

theorem rate_zero (h : P.repeats = 0) : P.rate = 0 := by simp [rate,h]

theorem rate_mul_lossRatio :
    P.rate * lossRatio S = (P.repeats : ℚ) / ((S.φ.b : ℚ) - 1) := by
  by_cases hb : S.φ.b = 2
  · have ht : P.repeats = 0 := by have := P.repeats_le; omega
    simp [rate,lossRatio,ht]
  have hb' : (2 : ℚ) < S.φ.b := by exact_mod_cast
    (show 2 < S.φ.b by have := P.residual_ge; omega)
  unfold rate lossRatio
  field_simp [show (S.φ.b : ℚ) - 2 ≠ 0 by linarith,
    show (S.φ.b : ℚ) - 1 ≠ 0 by linarith]

theorem budget_nonneg (G : Finset F.Vertex) : 0 ≤ P.budget G := by
  apply Finset.sum_nonneg
  intro x hx
  unfold fraction
  positivity

theorem budget_le (G : Finset F.Vertex) : P.budget G ≤ P.cap := by
  classical
  have hN : 0 < (P.unmarked.card : ℚ) := by exact_mod_cast P.unmarked_pos
  let f (x : F.Vertex) (c : Fin k) : ℚ := if x ∈ P.forbidden c then 1 else 0
  have h (x : F.Vertex) : P.fraction x = (∑ c ∈ P.unmarked, f x c) / P.unmarked.card := by
    unfold fraction
    simp only [f,← Finset.sum_filter]
    simp
  simp only [budget,h,← Finset.sum_div]
  rw [Finset.sum_comm]
  apply (div_le_iff₀ hN).mpr
  calc
    _ ≤ ∑ c ∈ P.unmarked, (P.cap : ℚ) := by
      apply Finset.sum_le_sum
      intro c hc
      simp only [f,← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul,mul_one]
      exact_mod_cast (Finset.card_le_card (show G.filter (fun x => x ∈ P.forbidden c) ⊆ P.forbidden c from
        fun x hx => (Finset.mem_filter.mp hx).2)).trans
          (P.cap_bound c (Finset.mem_of_mem_erase hc) (Finset.mem_erase.mp hc).1)
    _ = _ := by simp [mul_comm]

theorem sum_weight : (∑ c ∈ P.labels, P.weight c) = 2 * S.φ.b := by
  have hN : (P.unmarked.card : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt P.unmarked_pos
  have hsplit := Finset.sum_erase_add (f := P.weight) P.labels P.marked_mem
  change (∑ c ∈ P.unmarked, P.weight c) + P.weight P.marked = _ at hsplit
  rw [← hsplit]
  rw [show P.weight P.marked = 1 from ite_eq_left rfl]
  have he : (∑ c ∈ P.unmarked, P.weight c) =
      ∑ _ ∈ P.unmarked, (1 + (P.repeats : ℚ) / P.unmarked.card) := by
    apply Finset.sum_congr rfl
    intro c hc
    exact ite_eq_right (Finset.mem_erase.mp hc).1
  rw [he]
  simp only [Finset.sum_const,nsmul_eq_mul]
  rw [mul_add, mul_one, mul_div_cancel₀ _ hN]
  linarith [P.unmarked_q]

theorem weight_price {c : Fin k} (hc : c ≠ P.marked) :
    P.weight c / (2 * (S.φ.b : ℚ) - 1) = 1 / P.unmarked.card := by
  have hn : 0 < (P.unmarked.card : ℚ) := by exact_mod_cast P.unmarked_pos
  have hb : (2 : ℚ) ≤ S.φ.b := by exact_mod_cast P.residual_ge
  rw [weight,ite_eq_right hc]
  field_simp [hn.ne',show 2 * (S.φ.b : ℚ) - 1 ≠ 0 by linarith]
  linarith [P.unmarked_q]

theorem degree_pos (hm : Minimal k s F) {c : Fin k} (hc : c ∈ P.labels)
    {x : F.Vertex} (hx : x ∈ S.φ.B) : 1 ≤ colorDegree S c x := by
  apply Finset.card_pos.mpr
  obtain ⟨v,hv,ha⟩ := S.φ.residual_sees hm x hx c (P.accessible hc)
  exact ⟨v,Finset.mem_filter.mpr ⟨hv,ha⟩⟩

theorem degree_sum (hm : Minimal k s F) {x : F.Vertex} (hx : x ∈ S.φ.B) :
    (∑ c ∈ P.labels, colorDegree S c x) + (neighbors F S.φ.B x).card ≤ P.labels.card + S.φ.b := by
  classical
  let A := S.φ.accessible
  let N (c : Fin k) := neighbors F (S.φ.cls c) x
  have hN : neighbors F S.φ.A x = A.biUnion N := by
    ext v
    change v ∈ S.φ.A.filter (F.graph.Adj x) ↔ v ∈ A.biUnion N
    rw [Finset.mem_filter,Finset.mem_biUnion]
    refine ⟨fun ⟨hv,h⟩ => ?_,fun ⟨c,hc,hv⟩ =>
      ⟨?_,(Finset.mem_filter.mp hv).2⟩⟩
    obtain ⟨c,hc,he⟩ := (Finset.mem_filter.mp hv).2
    have hcls : v ∈ S.φ.cls c := by simpa [Almost.cls,fiber] using he
    exact ⟨c,hc,Finset.mem_filter.mpr ⟨hcls,h⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,hc,by
      simpa [Almost.cls,fiber] using (Finset.mem_filter.mp hv).1⟩
  have hd : (A : Set (Fin k)).PairwiseDisjoint N := fun c _ d _ hne =>
    Finset.disjoint_left.mpr fun v hc hd => by
      have hc' : S.φ.color v = some c := by simpa [Almost.cls,fiber] using (Finset.mem_filter.mp hc).1
      have hd' : S.φ.color v = some d := by simpa [Almost.cls,fiber] using (Finset.mem_filter.mp hd).1
      exact hne (Option.some.inj (hc'.symm.trans hd'))
  let U := A \ P.labels
  have hU : U.card + P.labels.card = S.φ.a := Finset.card_sdiff_add_card_eq_card P.accessible
  have hu : U ∪ P.labels = A := Finset.sdiff_union_of_subset P.accessible
  have hs := S.φ.neighbor_partition x
  rw [hN,Finset.card_biUnion hd,← hu,Finset.sum_union Finset.disjoint_sdiff.symm] at hs
  have hlow : U.card ≤ ∑ c ∈ U, (N c).card := by
    calc
      U.card = ∑ _ ∈ U, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro c hc
        obtain ⟨v,hv,ha⟩ := S.φ.residual_sees hm x hx c (Finset.mem_sdiff.mp hc).1
        exact Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,ha⟩⟩
  have hdeg := hm.admissible.degree_bound x
  have hsum := S.φ.a_add_b
  change (∑ c ∈ U, (N c).card) + (∑ c ∈ P.labels, colorDegree S c x) +
    (neighbors F S.φ.B x).card = (neighbors F Finset.univ x).card at hs
  omega

theorem ineligible_bound (hm : Minimal k s F) {x : F.Vertex} (hx : x ∈ S.φ.B) :
    (P.labels.filter (fun c => ¬ eligible S c x)).card + (neighbors F S.φ.B x).card ≤ S.φ.b := by
  classical
  have h := P.degree_sum hm hx
  have hlo := Finset.sum_le_sum (s := P.labels)
    (f := fun c => 1 + if ¬ eligible S c x then 1 else 0)
    (g := fun c => colorDegree S c x) fun c hc => by
      have hp := P.degree_pos hm hc hx
      by_cases he : eligible S c x
      · simp [he,hp]
      · have hn : colorDegree S c x ≠ 1 := he
        simp [he]
        omega
  have hS : (∑ c ∈ P.labels, (1 + if ¬ eligible S c x then 1 else 0 : ℕ)) =
      P.labels.card + (P.labels.filter (fun c => ¬ eligible S c x)).card := by
    rw [Finset.sum_add_distrib]
    congr 1
    · simp
    · rw [← Finset.sum_filter]
      simp
  rw [hS] at hlo
  omega

end CountContext

end
end ChenLihWu.Certificate
