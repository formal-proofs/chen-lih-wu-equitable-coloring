module

public import Certificate.Obligations

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open scoped BigOperators

/-- The strict arithmetic gap in the last display of Section 7.3. -/
theorem final_arithmetic (b r s w : ℚ) (hb : 2 ≤ b) (hr : b < r)
    (hl : 2 * (b * s + 1) - (2 * b - r - 1) * (b + r + 1) / (b - 1) ≤ w)
    (hu : w ≤ 2 * b * (s - 2) + (b + r + 1)) : False := by
  have hd : 0 < b - 1 := by linarith
  have hq : 4 * b + 2 - (b + r + 1) ≤
      (2 * b - r - 1) * (b + r + 1) / (b - 1) := by nlinarith
  have hm := (le_div_iff₀ hd).mp hq
  have hp : 0 < (r - b) * (r - b + 3) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- Sum the class capacities in Lemma 7.2. Each repeated color is unmarked,
so only the marked color can contribute the extra weight `h`. -/
private theorem Counting.upper_bound {F : FiniteGraph} {k s t h : ℕ} {S : State F k s}
    {A : Finset (Fin k)} {m : Fin k} {Z : Fin k → Finset F.Vertex}
    (Q : Counting S A m Z t h) (hm : m ∈ A) (cap : ℚ)
    (hunmarked : ∀ c ∈ A.erase m, (Q.data c).wp ≤ cap)
    (hmarked : (Q.data m).wp ≤ cap + h) :
    (∑ c ∈ A, (Q.data c).wp) + (∑ c ∈ Q.repeated, (Q.data c).wp) ≤
      ((A.card : ℚ) + t) * cap + h := by
  let weight (c : Fin k) := (Q.data c).wp
  have sum_bound (D : Finset (Fin k)) (hD : D ⊆ A.erase m) :
      (∑ c ∈ D, weight c) ≤ (D.card : ℚ) * cap := by
    simpa only [nsmul_eq_mul] using
      D.sum_le_card_nsmul weight cap (fun c hc => hunmarked c (hD hc))
  have hrest := sum_bound (A.erase m) (Finset.Subset.refl _)
  have hrepeat := sum_bound Q.repeated Q.repeated_sub
  rw [Q.repeated_card] at hrepeat
  have hcard : ((A.erase m).card : ℚ) + 1 = A.card := by
    exact_mod_cast Finset.card_erase_add_one hm
  change (∑ c ∈ A, weight c) + (∑ c ∈ Q.repeated, weight c) ≤ _
  rw [← Finset.sum_erase_add A weight hm, ← hcard]
  change weight m ≤ cap + h at hmarked
  linarith only [hrest, hrepeat, hmarked]

/-- The branch `r ≥ 2b` uses no proposals or recoloring. -/
theorem exclude_large_family {F : FiniteGraph} {k s : ℕ} (hm : Minimal k s F)
    (S : State F k s) (R : SingleExit S) (hb : 2 ≤ S.φ.b)
    (hr : 2 * S.φ.b ≤ R.members.card) (hTwo : S.φ.SparseTwo) : False := by
  classical
  obtain ⟨A₀,hsub,hcard⟩ := Finset.exists_subset_card_eq hr
  have hpos : 0 < A₀.card := by omega
  obtain ⟨m,hmA⟩ := Finset.card_pos.mp hpos
  obtain ⟨Q⟩ := component_count hm S hb 0 0 (by omega) A₀
    (hsub.trans R.accessible) (by simpa using hcard) m hmA (fun _ => ∅) (by simp) hTwo
  have hclass (c : Fin k) (hc : c ∈ A₀) : (Q.data c).wp ≤ (s : ℚ) - 2 :=
    terminal_count_bound hm S R c (hsub hc) (Q.data c) rfl rfl rfl (Q.zero_no_proposals rfl c hc)
  have hu := Q.upper_bound hmA ((s : ℚ) - 2)
    (fun c hc => hclass c (Finset.mem_of_mem_erase hc)) (by simpa using hclass m hmA)
  have hl := Q.lower_bound
  simp only [Nat.cast_zero, zero_mul, zero_div, sub_zero, add_zero] at hl hu
  rw [hcard] at hu
  rw [S.φ.B_card] at hl
  push_cast at hl hu
  have hbq : (2 : ℚ) ≤ S.φ.b := by exact_mod_cast hb
  nlinarith

/-- Minimality of a family supplies a new marked color after moving its witness. -/
theorem outside_color {F : FiniteGraph} {k s : ℕ} {S U : State F k s}
    (R : SingleExit S) (R' : SingleExit U) (hu : U.φ.small ∈ R.members)
    (hr : R.members.card ≤ R'.members.card) :
    ∃ c ∈ R'.members, c ∉ R.members := by
  apply Finset.not_subset.mp
  intro hsub
  have heq := Finset.eq_of_subset_of_card_le hsub hr
  exact R'.small_notMem (heq.symm ▸ hu)

/-- Choose a single-exit family of minimum size among states with the same partition. -/
theorem least_family {F : FiniteGraph} {k s : ℕ} (S₀ : State F k s) :
    ∃ (S : State F k s) (R : SingleExit S), S₀.SamePartition S ∧
      ∀ (T : State F k s), S.SamePartition T → ∀ R' : SingleExit T,
        R.members.card ≤ R'.members.card := by
  classical
  have hex : ∃ n, ∃ S : State F k s, S₀.SamePartition S ∧
      ∃ R : SingleExit S, R.members.card = n := by
    obtain ⟨R⟩ := single_exit_exists S₀
    exact ⟨R.members.card,S₀,State.SamePartition.refl S₀,R,rfl⟩
  obtain ⟨S,hS,R,hn⟩ := Nat.find_spec hex
  refine ⟨S,R,hS,?_⟩
  intro T hT R'
  have h := Nat.find_min' hex ⟨T,hS.trans hT,R',rfl⟩
  simpa only [← hn] using h

/-- The small-family branch retains the actual representative choices across
both recolorings, pruning at most `d_B(z)` singleton representatives. -/
theorem exclude_small_family {F : FiniteGraph} {k s : ℕ} (hm : Minimal k s F)
    (S : State F k s) (R : SingleExit S) (hb : 2 ≤ S.φ.b)
    (hrlo : S.φ.b + 1 ≤ R.members.card) (hrhi : R.members.card < 2 * S.φ.b)
    (hmin : ∀ (T : State F k s), S.SamePartition T → ∀ R' : SingleExit T,
      R.members.card ≤ R'.members.card) (hTwo : S.φ.SparseTwo) : False := by
  classical
  let t := 2 * S.φ.b - R.members.card - 1
  let h := S.φ.b + R.members.card + 1
  have ht : t ≤ S.φ.b - 2 := by dsimp [t]; omega
  have ht_eq : (t : ℚ) = 2 * (S.φ.b : ℚ) - R.members.card - 1 := by
    have ht' : t + R.members.card + 1 = 2 * S.φ.b := by dsimp [t]; omega
    have hq : (t : ℚ) + R.members.card + 1 = 2 * S.φ.b := by exact_mod_cast ht'
    linarith
  have hh_eq : (h : ℚ) = (S.φ.b : ℚ) + R.members.card + 1 := by
    dsimp [h]
    push_cast
    rfl
  obtain ⟨T,U,z,hT,hU,hcls,husmall,hchange,hdeg⟩ := shift_exit_witness hm S R
  obtain ⟨R'⟩ := single_exit_exists U
  obtain ⟨m,hmR',hmR⟩ := outside_color R R' husmall (hmin U hU R')
  have hmacc : m ∈ T.φ.accessible := by
    rw [hT.1]
    rw [← hU.1]
    exact R'.accessible hmR'
  have hZ : ∃ Z : Fin k → Finset F.Vertex,
      (∀ c, (Z c).card ≤ h) ∧
      (t ≠ 0 → ∀ c ∈ R.members, ∀ {b : ℕ} {B C : Finset F.Vertex}
        (D : Representatives F b B C), b = S.φ.b → B = S.φ.B → C = S.φ.cls c →
        Disjoint D.proposals (Z c) → D.wp ≤ (s : ℚ) - 2) := by
    by_cases hz : t = 0
    · exact ⟨fun _ => ∅, by simp, fun ht => (ht hz).elim⟩
    · have hb3 : 3 ≤ S.φ.b := by omega
      have hr : R.members.card ≤ 2 * S.φ.b - 2 := by dsimp [t] at hz; omega
      obtain ⟨Z,hcard,hupper⟩ := terminal_proposal_bound hm S R hb3 hr
      exact ⟨Z,hcard,fun _ => hupper⟩
  obtain ⟨Z,hZcard,hZupper⟩ := hZ
  let A₀ := insert m R.members
  have hAcard : A₀.card = 2 * T.φ.b - t := by
    have : A₀.card = R.members.card + 1 := Finset.card_insert_of_notMem hmR
    rw [this, hT.b_eq]
    dsimp [t]
    omega
  have hAsub : A₀ ⊆ T.φ.accessible := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hmacc
    · rw [hT.1]; exact R.accessible hc
  obtain ⟨Q⟩ := component_count hm T (by simpa [hT.b_eq] using hb) t h
    (by simpa [hT.b_eq] using ht) A₀ hAsub hAcard m (Finset.mem_insert_self _ _)
    Z (fun c _ _ => hZcard c) (hT.sparseTwo hTwo)
  have hmember (c : Fin k) (hc : c ∈ R.members) : (Q.data c).wp ≤ (s : ℚ) - 2 := by
    have hcA : c ∈ A₀ := Finset.mem_insert_of_mem hc
    have hcm : c ≠ m := by intro he; exact hmR (he ▸ hc)
    by_cases hz : t = 0
    · exact terminal_count_bound hm S R c hc (Q.data c) hT.b_eq hT.B_eq (hcls c hc)
        (Q.zero_no_proposals hz c hcA)
    · exact hZupper hz c hc (Q.data c) hT.b_eq hT.B_eq (hcls c hc)
        (Q.avoid_forbidden c hcA hcm)
  let P := (Q.data m).prune z (U.φ.cls m) (hchange m hmR) Q.marked_no_proposals
  have hP : P.wp ≤ (s : ℚ) - 2 := by
    apply terminal_count_bound hm U R' m hmR' P
    · exact hT.b_eq.trans hU.b_eq.symm
    · exact hT.B_eq.trans hU.B_eq.symm
    · rfl
    · rfl
  have hmarked : (Q.data m).wp ≤ (s : ℚ) - 2 + h := by
    have hloss := (Q.data m).wp_le_prune_add z (U.φ.cls m) (hchange m hmR)
      Q.marked_no_proposals
    have hdegq : ((neighbors F T.φ.B z).card : ℚ) ≤ h := by
      rw [hT.B_eq]
      exact_mod_cast hdeg
    change (Q.data m).wp ≤ P.wp + _ at hloss
    linarith
  have hupper := Q.upper_bound (Finset.mem_insert_self m R.members) ((s : ℚ) - 2)
    (by simpa only [A₀, Finset.erase_insert hmR] using hmember) hmarked
  have hw : (A₀.card : ℚ) + t = 2 * (S.φ.b : ℚ) := by
    have hw' : A₀.card + t = 2 * S.φ.b := by rw [hAcard, hT.b_eq]; omega
    exact_mod_cast hw'
  let w := (∑ c ∈ A₀, (Q.data c).wp) + ∑ c ∈ Q.repeated, (Q.data c).wp
  have hu : w ≤ 2 * (S.φ.b : ℚ) * ((s : ℚ) - 2) + ((S.φ.b : ℚ) + R.members.card + 1) := by
    simpa only [hw, hh_eq] using hupper
  have hl : 2 * ((S.φ.b : ℚ) * s + 1) -
      (2 * (S.φ.b : ℚ) - R.members.card - 1) *
        ((S.φ.b : ℚ) + R.members.card + 1) / ((S.φ.b : ℚ) - 1) ≤ w := by
    have hl := Q.lower_bound
    change 2 * (T.φ.B.card : ℚ) - (t : ℚ) * h / (T.φ.b - 1 : ℚ) ≤ w at hl
    have hcard : T.φ.B.card = S.φ.b * s + 1 := by rw [hT.B_eq, S.φ.B_card]
    rw [hcard, hT.b_eq] at hl
    push_cast at hl
    simpa only [ht_eq,hh_eq] using hl
  exact final_arithmetic S.φ.b R.members.card s w (by exact_mod_cast hb)
    (by exact_mod_cast (show S.φ.b < R.members.card by omega)) hl hu

theorem no_minimal_counterexample {F : FiniteGraph} {k s : ℕ} (hm : Minimal k s F) :
    False := by
  obtain ⟨S₀,hTwo₀⟩ := extremal_setup hm
  obtain ⟨S,R,hPart,hmin⟩ := least_family S₀
  have hTwo := hPart.sparseTwo hTwo₀
  have hb := residual_at_least_two hm S
  have hr := single_exit_size hm S R hb
  by_cases hlarge : 2 * S.φ.b ≤ R.members.card
  · exact exclude_large_family hm S R hb hlarge hTwo
  · exact exclude_small_family hm S R hb hr (by omega) hmin hTwo

end
end ChenLihWu.Certificate
