module

public import Certificate.CountAssembly
public import Certificate.CountPairs

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

/-- The actual representative choices for the weighted component count. -/
structure Counting {F : FiniteGraph} {k s : ℕ} (S : State F k s)
    (A₀ : Finset (Fin k)) (marked : Fin k) (Z : Fin k → Finset F.Vertex) (t h : ℕ) where
  data : ∀ c, Representatives F S.φ.b S.φ.B (S.φ.cls c)
  repeated : Finset (Fin k)
  repeated_sub : repeated ⊆ A₀.erase marked
  repeated_card : repeated.card = t
  marked_no_proposals : (data marked).proposals = ∅
  zero_no_proposals : t = 0 → ∀ c ∈ A₀, (data c).proposals = ∅
  avoid_forbidden : ∀ c ∈ A₀, c ≠ marked → Disjoint (data c).proposals (Z c)
  lower_bound : 2 * (S.φ.B.card : ℚ) - (t : ℚ) * h / (S.φ.b - 1 : ℚ) ≤
    (∑ c ∈ A₀, (data c).wp) + ∑ c ∈ repeated, (data c).wp

namespace CountContext

variable {F : FiniteGraph} {k s : ℕ} {S : State F k s} (P : CountContext S)

set_option maxHeartbeats 1600000 in
theorem counting (hm : Minimal k s F) (hTwo : S.φ.SparseTwo) :
    Nonempty (Counting S P.labels P.marked P.forbidden P.repeats P.cap) := by
  classical
  obtain ⟨Q⟩ := P.pack_all hm hTwo
  obtain ⟨R,hR,hRc,hW⟩ := P.choose_repeat (fun c => (Q.atClass c).wp)
  obtain ⟨E⟩ := P.pairing_of_repeat hR hRc
  let U := S.φ.B \ Q.covered
  obtain ⟨f,hf⟩ := Q.color E.lists (fun x hx => E.degree_le_list hm (Finset.mem_sdiff.mp hx).1)
  let J := E.singles U f
  have hJU (c : Fin k) : J c ⊆ U := by
    unfold J Pairing.singles
    split
    · exact Finset.filter_subset _ _
    · exact Finset.empty_subset _
  have hJ (c : Fin k) {x : F.Vertex} (hx : x ∈ J c) : f x = E.assign c ∧ eligible S c x := by
    unfold J Pairing.singles at hx
    split at hx
    · rename_i hc
      obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
      have hmem : E.assign c ∈ E.lists x := h ▸ hf.1 x hx
      exact ⟨h,E.eligible_of_list hc hmem⟩
    · exact (Finset.notMem_empty _ hx).elim
  let D₂ (c : Fin k) : Row S c :=
    Representatives.of_vertices (J c) ∅ ((hJU c).trans Finset.sdiff_subset) (Finset.empty_subset _)
      (fun _ hx => (hJ c hx).2)
      (fun x hx y hy ha => hf.2 x (hJU c hx) y (hJU c hy) ha
        ((hJ c hx).1.trans (hJ c hy).1.symm))
      (by simp) (by simp) (Misses.empty_left _)
  have hD₂ (c : Fin k) : (D₂ c).support = J c := by
    simp [D₂,Representatives.support,Representatives.of_vertices,Representatives.empty]
  have hD₂' (c : Fin k) : (D₂ c).contactsUsed = J c := by
    simp [D₂,Representatives.contactsUsed,Representatives.of_vertices,Representatives.empty]
  have hcombine (c : Fin k) := (Q.atClass c).combine (D₂ c) (by have := P.residual_ge; omega)
    (by rw [hD₂]; exact Finset.disjoint_sdiff.mono (Q.support c) (hJU c))
    (by rw [hD₂']; exact (Q.misses c).mono (Finset.Subset.refl _) (hJU c))
  choose D _ _ hDp hDw using hcombine
  have hprop (c : Fin k) : (D c).proposals = (Q.atClass c).proposals := by
    simpa [D₂,Representatives.of_vertices] using hDp c
  have hdifference (c : Fin k) : (D c).wp = (Q.atClass c).wp + (J c).card := by
    rw [hDw]
    simp [D₂,Representatives.of_vertices,Representatives.empty,Representatives.wp]
  refine ⟨⟨D,R,hR,hRc,?_,?_,?_,?_⟩⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rw [hprop] at hx
    exact (Q.allowed P.marked x hx).1 rfl
  · intro ht c hc
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rw [hprop] at hx
    exact (Q.allowed c x hx).2.1 ht
  · intro c hc h
    exact Finset.disjoint_left.mpr fun x hx hy => (Q.allowed c x (hprop c ▸ hx)).2.2 hy
  · have hJsum := E.singles_sum (hR.trans (Finset.erase_subset _ _)) U f
    have hJsum' : (∑ c ∈ P.labels, ((J c).card : ℚ)) + (∑ c ∈ R, ((J c).card : ℚ)) = 2 * U.card := by
      exact_mod_cast hJsum
    have hsplit : (U.card : ℚ) + Q.covered.card = S.φ.B.card := by
      exact_mod_cast (show U.card + Q.covered.card = S.φ.B.card from
        Finset.card_sdiff_add_card_eq_card Q.covered_sub)
    have hbudget := P.budget_le S.φ.B
    have hb : (1 : ℚ) < S.φ.b := by exact_mod_cast (show 1 < S.φ.b by have := P.residual_ge; omega)
    have hloss : P.rate * lossRatio S * P.budget S.φ.B ≤
        (P.repeats : ℚ) * P.cap / ((S.φ.b : ℚ) - 1) := by
      rw [P.rate_mul_lossRatio,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbudget (by positivity)) (by linarith)
    simp_rw [hdifference,Finset.sum_add_distrib]
    change P.weighted Q.atClass ≤ _ at hW
    linarith [Q.estimate]

end CountContext

/-- Lemma 7.2, applied to an extremal state with the two-color partition
chosen as in Lemma 3.6(ii). -/
theorem component_count {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (hb : 2 ≤ S.φ.b)
    (t h : ℕ) (ht : t ≤ S.φ.b - 2) (A₀ : Finset (Fin k))
    (hA : A₀ ⊆ S.φ.accessible) (hn : A₀.card = 2 * S.φ.b - t)
    (marked : Fin k) (hmA : marked ∈ A₀) (Z : Fin k → Finset F.Vertex)
    (hZ : ∀ c ∈ A₀, c ≠ marked → (Z c).card ≤ h) (hTwo : S.φ.SparseTwo) :
    Nonempty (Counting S A₀ marked Z t h) :=
  CountContext.counting ⟨A₀,marked,Z,t,h,hb,ht,hA,hn,hmA,hZ⟩ hm hTwo

end
end ChenLihWu.Certificate
