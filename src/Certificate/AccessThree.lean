module

public import Certificate.PairExchangeCases

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace AccessiblePair

variable {F : FiniteGraph} {k s : ℕ} {φ ψ : Almost F k s}
  (P : AccessiblePair φ) (Q : AccessiblePair ψ)

def contributors (w : F.Vertex) : Finset F.Vertex :=
  (φ.cls P.full).filter (fun x => P.Special x ∧ F.graph.Adj x w)

theorem recv_le {w : F.Vertex} (ha : ψ.A = φ.A) :
    (P.contributors w).card ≤ (neighbors F ψ.A w).card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx,_,ha'⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨ha.symm ▸ φ.cls_sub_A _ P.full_accessible hx,ha'.symm⟩

theorem recipient_contradiction (hm : Minimal k s F) (hk : 4 ≤ k)
    (hmax : ∀ θ : Almost F k s, θ.a ≤ 2) (hb : 2 ≤ φ.b)
    (hproper : (F.induced φ.B).graph.Colorable φ.b) (hA : ψ.A = φ.A)
    (hB : ψ.B = φ.B) (hb' : ψ.b = φ.b)
    (hopposite : φ.cls φ.small ⊆ ψ.cls Q.full)
    {w : F.Vertex} (hw : w ∈ φ.cls φ.small) (hw' : w ∈ ψ.cls Q.full)
    (hrecv : (P.contributors w).Nonempty)
    (hbig : 4*(φ.b : ℤ) < Q.charge w+2*(P.contributors w).card) : False := by
  classical
  let R := P.contributors w
  have hown (x : F.Vertex) (hx : x ∈ R) :
      x ∈ φ.cls P.full ∧ P.Special x ∧ neighbors F φ.A x = {w} := by
    obtain ⟨hx,hs,ha⟩ := Finset.mem_filter.mp hx
    obtain ⟨v,hv,hN⟩ := P.special_neighbor hm hmax hb hx hs
    have hw' : w ∈ neighbors F φ.A x := Finset.mem_filter.mpr
      ⟨φ.cls_sub_A _ φ.small_accessible hw,ha⟩
    have he := Finset.mem_singleton.mp (hN ▸ hw')
    exact ⟨hx,hs,he.symm ▸ hN⟩
  obtain ⟨x,hxR⟩ := hrecv
  obtain ⟨hx,hs,hnx⟩ := hown x hxR
  have hlo := P.special_neighbor_degree hm hk hmax hb hx hw hs hnx
  have hd := φ.neighbor_partition w
  have htotal := hm.admissible.degree_bound w
  have hkb := φ.a_add_b
  have ha := P.a_eq
  have hcount := P.recv_le (ψ := ψ) (w := w) hA
  rw [hA] at hcount
  have hf := Q.charge_formula hw'
  have hproper' : (F.induced ψ.B).graph.Colorable ψ.b := by rw [hB,hb']; exact hproper
  have hS := Q.solos_le hm hk hmax (hb'.symm ▸ hb) hproper' hw'
  have hN : (ψ.soloNeighbors Q.full w).card ≤ (neighbors F ψ.B w).card := Finset.card_le_card
    (fun y hy => Finset.mem_filter.mpr ⟨(solo_neighbor_iff.mp hy).1,ψ.solo_adj hy⟩)
  rw [hB] at hf hN
  rw [hb'] at hS
  change 4*(φ.b : ℤ) < Q.charge w+2*R.card at hbig
  change R.card ≤ _ at hcount
  have hp : 0 < R.card := Finset.card_pos.mpr ⟨x,hxR⟩
  by_cases h1 : R.card = 1
  · have hsW : (ψ.soloNeighbors Q.full w).card = ψ.b := by omega
    have hbW : (ψ.soloNeighbors Q.full w ∩ ψ.badVertices).card ≤ 1 := by omega
    obtain ⟨y,hy,hyG⟩ := Q.choose_good_solo (hb'.symm ▸ hb) hsW hbW
    have hyB : y ∈ φ.B := hB ▸ (solo_neighbor_iff.mp hy).1
    have hyG' : (F.induced (φ.B.erase y)).Equitable φ.b := by simpa [hB,hb'] using hyG
    have hxs : x ∈ ψ.cls ψ.small := by
      have hxA : x ∈ ψ.A := hA.symm ▸ φ.cls_sub_A _ P.full_accessible hx
      rw [Q.A_eq] at hxA
      apply (Finset.mem_union.mp hxA).resolve_right
      intro h
      exact ψ.cls_independent _ w hw' x h
        ((Finset.mem_filter.mp (hnx.symm ▸ Finset.mem_singleton_self w)).2).symm
    have hxy := Q.contact_misses_solos hm hk hmax hw' hxs
      ((Finset.mem_filter.mp (hnx.symm ▸ Finset.mem_singleton_self w)).2) hsW hbW hy
    have hym (v : F.Vertex) (hv : v ∈ (φ.cls φ.small).erase w) : ¬ F.graph.Adj y v := by
      exact ψ.solo_misses hy (Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hv).1,hopposite (Finset.mem_of_mem_erase hv)⟩)
    exact P.repair_one hmax hb hx hw hs hnx hyB hyG' hym hxy
  by_cases h2 : R.card = 2
  · obtain ⟨z,hzR,hzx⟩ := Finset.exists_mem_ne (s := R) (by omega : 1 < R.card) x
    obtain ⟨hz,_,hnz⟩ := hown z hzR
    have hdw : (neighbors F φ.A w).card = 2 := by omega
    exact P.repair_two hm hk hmax hb hproper hx hz hw hzx.symm hs hnx hnz hdw
  · obtain ⟨z,hzR,hzx⟩ := Finset.exists_mem_ne (s := R) (by omega : 1 < R.card) x
    obtain ⟨hz,hs',hnz⟩ := hown z hzR
    exact P.repair_three hm hmax hb hx hz hw hzx.symm hs hs' hnx hnz

def specialVertices : Finset F.Vertex := (φ.cls P.full).filter (fun x => P.Special x)

def net (w : F.Vertex) : ℤ :=
  P.charge w - (if P.Special w then 2 else 0) + 2*(Q.contributors w).card

theorem net_le (hm : Minimal k s F) (hk : 4 ≤ k)
    (hmax : ∀ θ : Almost F k s, θ.a ≤ 2) (hb : 2 ≤ φ.b)
    (hproper : (F.induced φ.B).graph.Colorable φ.b) (hA : φ.A = ψ.A)
    (hB : φ.B = ψ.B) (hb' : φ.b = ψ.b)
    {w : F.Vertex} (hw : w ∈ ψ.cls ψ.small) (hw' : w ∈ φ.cls P.full)
    (ho : ψ.cls ψ.small ⊆ φ.cls P.full) :
    P.net Q w ≤ 4*(φ.b : ℤ) := by
  by_contra! hc
  have hr : (Q.contributors w).Nonempty := by
    by_contra hr
    have hz : (Q.contributors w).card = 0 := by simp [Finset.not_nonempty_iff_eq_empty.mp hr]
    by_cases hs : P.Special w
    · have h := P.special_charge_le hw' hs
      simp only [net,ite_eq_left hs,hz,Nat.cast_zero,mul_zero,add_zero] at hc
      omega
    · simp only [net,ite_eq_right hs,hz,Nat.cast_zero,mul_zero,add_zero,sub_zero] at hc
      exact hs (P.charge_large_special hm hk hmax hb hproper hw' hc)
  have hbψ : 2 ≤ ψ.b := hb' ▸ hb
  have hproperψ : (F.induced ψ.B).graph.Colorable ψ.b := by rw [← hB,← hb']; exact hproper
  apply Q.recipient_contradiction P hm hk hmax hbψ hproperψ hA hB hb' ho hw hw' hr
  rw [← hb']
  unfold net at hc
  split at hc <;> omega

theorem sum_contributors (hm : Minimal k s F)
    (hmax : ∀ θ : Almost F k s, θ.a ≤ 2) (hb : 2 ≤ φ.b)
    {u : F.Vertex} (hside : (ψ.cls Q.full).erase u = φ.cls φ.small) :
    ∑ w ∈ (ψ.cls Q.full).erase u, ((P.contributors w).card : ℤ) = P.specialVertices.card := by
  classical
  have hterm (w : F.Vertex) : ((P.contributors w).card : ℤ) =
      ∑ x ∈ P.specialVertices, if F.graph.Adj x w then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Int.mul_one]
    have h : P.specialVertices.filter (fun x => F.graph.Adj x w) = P.contributors w := by
      ext x
      simp [contributors,specialVertices,and_assoc]
    rw [h]
  rw [Finset.sum_congr rfl (fun w _ => hterm w),hside,Finset.sum_comm]
  have h1 (x : F.Vertex) (hx : x ∈ P.specialVertices) :
      (∑ w ∈ φ.cls φ.small, if F.graph.Adj x w then (1 : ℤ) else 0) = 1 := by
    obtain ⟨hx,hs⟩ := Finset.mem_filter.mp hx
    obtain ⟨v,hv,hN⟩ := P.special_neighbor hm hmax hb hx hs
    have h : (φ.cls φ.small).filter (F.graph.Adj x) = {v} := by
      ext w
      rw [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · intro ⟨hw,ha⟩
        have hn : w ∈ neighbors F φ.A x := Finset.mem_filter.mpr
          ⟨φ.cls_sub_A _ φ.small_accessible hw,ha⟩
        exact Finset.mem_singleton.mp (hN ▸ hn)
      · intro he
        subst w
        exact ⟨hv,(Finset.mem_filter.mp (hN.symm ▸ Finset.mem_singleton_self v)).2⟩
    rw [← Finset.sum_filter,h,Finset.sum_singleton]
  rw [Finset.sum_congr rfl h1,Finset.sum_const,nsmul_eq_mul,Int.mul_one]

theorem movable_charge (hm : Minimal k s F)
    (hmax : ∀ θ : Almost F k s, θ.a ≤ 2) (hb : 2 ≤ φ.b)
    {u : F.Vertex} (hu : u ∈ φ.cls P.full)
    (hum : ∀ v ∈ φ.cls φ.small, ¬ F.graph.Adj u v) :
    P.charge u ≤ 2*(k : ℤ) ∧ u ∉ P.specialVertices := by
  have hno : φ.soloNeighbors P.full u = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨v,hv,h⟩ := P.solo_owner_sees_small hm hmax hu hy
    exact hum v hv h
  have hf := P.charge_formula hu
  rw [hno,Finset.empty_inter,Finset.card_empty] at hf
  have hbound := (count_neighbors_mono (Finset.subset_univ φ.B) u).trans (hm.admissible.degree_bound u)
  refine ⟨by omega,fun h => ?_⟩
  have h' := (Finset.mem_filter.mp h).2.2.1
  rw [hno,Finset.card_empty] at h'
  omega

theorem net_sum (hm : Minimal k s F) (hmax : ∀ θ : Almost F k s, θ.a ≤ 2)
    (hb : 2 ≤ ψ.b) {u : F.Vertex} (hu : u ∈ φ.cls P.full) (hns : u ∉ P.specialVertices)
    (hside : (φ.cls P.full).erase u = ψ.cls ψ.small) :
    ∑ w ∈ (φ.cls P.full).erase u, P.net Q w =
      (∑ w ∈ φ.cls P.full, P.charge w) - P.charge u -
        2*P.specialVertices.card + 2*Q.specialVertices.card := by
  classical
  have h := Finset.sum_erase_add (s := φ.cls P.full) P.charge hu
  have hS : ((φ.cls P.full).erase u).filter (fun x => P.Special x) = P.specialVertices := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_erase,specialVertices]
    exact ⟨fun ⟨hv,hs⟩ => ⟨hv.2,hs⟩,
      fun ⟨hv,hs⟩ => ⟨⟨fun he => hns (Finset.mem_filter.mpr ⟨he ▸ hv,he ▸ hs⟩),hv⟩,hs⟩⟩
  simp only [net,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.sum_filter,hS,Finset.sum_const]
  rw [Q.sum_contributors P hm hmax hb hside]
  simp only [nsmul_eq_mul]
  omega

include P in
theorem le_two_impossible (hm : Minimal k s F) (hk : 4 ≤ k)
    (hmax : ∀ θ : Almost F k s, θ.a ≤ 2) (hproper : (F.induced φ.B).graph.Colorable φ.b) : False := by
  classical
  obtain ⟨u,hu,hum⟩ := P.arc.2
  have hkb := φ.a_add_b
  have ha := P.a_eq
  have hb : 2 ≤ φ.b := by omega
  obtain ⟨θ,Q,hA,hB,hb',_,hsmall,hfull⟩ := P.flipped hmax hu hum
  have hbθ : 2 ≤ θ.b := hb'.symm ▸ hb
  have hproperθ : (F.induced θ.B).graph.Colorable θ.b := by rw [hB,hb']; exact hproper
  have huθ : u ∈ θ.cls Q.full := hfull.symm ▸ Finset.mem_insert_self _ _
  have humθ (v : F.Vertex) (hv : v ∈ θ.cls θ.small) : ¬ F.graph.Adj u v :=
    φ.cls_independent _ u hu v (Finset.mem_of_mem_erase (hsmall ▸ hv))
  obtain ⟨huB,huS⟩ := P.movable_charge hm hmax hb hu hum
  obtain ⟨huBθ,huSθ⟩ := Q.movable_charge hm hmax hbθ huθ humθ
  have hside : (θ.cls Q.full).erase u = φ.cls φ.small := by
    rw [hfull,Finset.erase_insert (fun h => Finset.disjoint_left.mp P.disjoint_classes h hu)]
  have horig : (φ.cls P.full).erase u = θ.cls θ.small := hsmall.symm
  have h1 (w : F.Vertex) (hw : w ∈ (φ.cls P.full).erase u) :
      P.net Q w ≤ 4*(φ.b : ℤ) := P.net_le Q hm hk hmax hb hproper hA.symm hB.symm hb'.symm
    (horig ▸ hw) (Finset.mem_of_mem_erase hw) (horig.symm ▸ Finset.erase_subset _ _)
  have h2 (w : F.Vertex) (hw : w ∈ (θ.cls Q.full).erase u) :
      Q.net P w ≤ 4*(φ.b : ℤ) := by
    rw [← hb']
    exact Q.net_le P hm hk hmax hbθ hproperθ hA hB hb' (hside ▸ hw) (Finset.mem_of_mem_erase hw)
      (hside.symm ▸ Finset.erase_subset _ _)
  have hs1 := Finset.sum_le_sum h1
  have hs2 := Finset.sum_le_sum h2
  rw [P.net_sum Q hm hmax hbθ hu huS horig] at hs1
  rw [Q.net_sum P hm hmax hb huθ huSθ hside] at hs2
  have hcharge := P.charge_sum_lower hm
  have hchargeθ := Q.charge_sum_lower hm
  have hbad := φ.bad_card_le_four hm hb hproper
  have hbad' : θ.badVertices = φ.badVertices := by simp [Almost.badVertices,hB,hb']
  have hbadStrict : (θ.badVertices.card : ℤ) + φ.badVertices.card < 4*(φ.b : ℤ) := by
    rw [hbad']
    by_cases h : φ.b = 2
    · simp [φ.bad_empty_two hm h hproper,h]
    · omega
  have hspos : 0 < s := by
    have h := Finset.card_pos.mpr ⟨u,hu⟩
    rw [P.full_card] at h
    exact h
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hu,P.full_card] at hs1
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem huθ,Q.full_card] at hs2
  rw [hB,φ.B_card] at hchargeθ
  rw [φ.B_card] at hcharge
  push_cast at hcharge hchargeθ hs1 hs2
  rw [Nat.cast_sub (show 1 ≤ s by omega)] at hs1 hs2
  push_cast at hs1 hs2
  nlinarith

end AccessiblePair

theorem Minimal.three_accessible (hm : Minimal k s F) (hk : 4 ≤ k) :
    ∃ φ : Almost F k s, 3 ≤ φ.a := by
  by_contra! h
  have hmax (φ : Almost F k s) : φ.a ≤ 2 := by have := h φ; omega
  obtain ⟨φ,ha,hproper⟩ := hm.two_accessible_with_colorable_residual hk
  obtain ⟨P⟩ := AccessiblePair.exists_of_card (show φ.a = 2 by have := hmax φ; omega)
  exact P.le_two_impossible hm hk hmax hproper

end
end ChenLihWu.Certificate
