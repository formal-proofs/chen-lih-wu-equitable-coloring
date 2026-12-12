module

public import Certificate.OneMatching

@[expose] public section

namespace ChenLihWu.Certificate.State

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

variable {F : FiniteGraph} {k s : ℕ}

/-- For one residual color, a small class of light vertices gives a Hall
defect. Exchanging that defect with its neighborhood fills the class. -/
private theorem light_small_impossible_one (hm : Minimal k s F) (S : State F k s)
    (hb : S.φ.b = 1)
    (hlight : ∀ x ∈ S.φ.cls S.φ.small, (neighbors F S.φ.B x).card ≤ S.φ.b + 1) : False := by
  let C := S.φ.cls S.φ.small
  have hC : C.card = s - 1 := by simpa [C,Almost.cls] using S.φ.sizes S.φ.small
  have hB : S.φ.B.card = s + 1 := by simpa [hb] using S.φ.B_card
  have hno : ¬ Nonempty (NeighborMatching F S.φ.B C) := by
    rintro ⟨M⟩
    have h := M.card_le
    omega
  obtain ⟨U,hUB,hcard,htwo⟩ := minimal_hall_defect S.φ.B C hno
  let N := contacts F C U
  have hNC : N ⊆ C := fun _ hn => (mem_contacts.mp hn).1
  have hNL : N ⊆ S.φ.light S.φ.small := fun v hv =>
    Finset.mem_filter.mpr ⟨hNC hv,hlight v (hNC hv)⟩
  have hJ := one_defect_complement hm S S.φ.small hb U N hUB hNL htwo
  have hBIndependent := residual_one_independent hm S hb
  apply hm.bad
  apply complete_small_replacement hm S S (SamePartition.refl S) hb U N hUB hNC hcard.symm
    (fun u hu v hv => hBIndependent u (hUB hu) v (hUB hv)) ?_ hJ
  intro u hu v hv ha
  exact (Finset.mem_sdiff.mp hv).2 (mem_contacts.mpr ⟨(Finset.mem_sdiff.mp hv).1,u,hu,ha⟩)

/-- For at least two residual colors, the excess on the residual side
forces a saturated tree. It has an owner because each residual vertex
sees the small class. Tree contact then contradicts using the whole class
as the owner set. -/
private theorem light_small_impossible_of_tree_contact (hm : Minimal k s F) (S : State F k s)
    (hcontact : S.TreeContact)
    (hlight : ∀ x ∈ S.φ.cls S.φ.small, (neighbors F S.φ.B x).card ≤ S.φ.b + 1) : False := by
  let U := S.φ.cls S.φ.small
  let B := S.φ.B
  let P := positiveComponents F U B S.φ.b
  have hUA : U ⊆ S.φ.A := S.φ.cls_sub_A _ S.φ.small_accessible
  have hUB : Disjoint U B := Finset.disjoint_left.mpr (fun u hu hB =>
    (Finset.mem_sdiff.mp hB).2 (hUA hu))
  have hbudget : B.card ≤ S.φ.b * U.card + P.card :=
    positiveComponents_budget U B S.φ.b hUB hlight
  have hB : B.card = S.φ.b * s + 1 := S.φ.B_card
  have hU : U.card ≤ s := by
    have h : U.card = s - 1 := by simpa [U,Almost.cls] using S.φ.sizes S.φ.small
    omega
  have hle := Nat.mul_le_mul_left S.φ.b hU
  obtain ⟨C,hC⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  have ⟨htree,hsupp,hsaturated⟩ := component_tree_of_balance U B S.φ.b hUB hlight C
    (Finset.mem_filter.mp hC).2
  let T : ExchangeTree S := {
    U := U
    accessible := hUA
    independent := S.φ.cls_independent S.φ.small
    degree_bound := hlight
    component := C
    supported := hsupp
    tree := htree
    saturated := hsaturated }
  obtain ⟨v,hv⟩ := C.nonempty_supp
  have howner : ∃ u ∈ T.U, u ∈ T.component.supp := by
    rcases Finset.mem_union.mp (hsupp v hv) with hvU | hvB
    · exact ⟨v,hvU,hv⟩
    · obtain ⟨u,hu,ha⟩ := S.φ.residual_sees hm v hvB S.φ.small S.φ.small_accessible
      have hcross : (F.graph.between (U : Set F.Vertex) B).Adj v u :=
        ⟨ha,Or.inr ⟨hvB,hu⟩⟩
      exact ⟨u,hu,C.mem_supp_of_adj_mem_supp hv hcross⟩
  obtain ⟨_,_,_,x,hx,hn,_⟩ := hcontact T howner S (SamePartition.refl S) (Finset.Subset.refl U)
  exact hn hx

/-- Puncture the terminal class at its unique non-light vertex, or at any
movable vertex if all vertices are light. Each palette case rules out the
resulting all-light small class. -/
theorem two_nonlight_of_contact (hm : Minimal k s F) (S : State F k s)
    (hmove : MovePreservation (F := F) (k := k) (s := s))
    (hcontact : ∀ (T : State F k s), 2 ≤ T.φ.b → T.TreeContact)
    (c : Fin k) (hc : S.φ.Terminal c) : 2 ≤ (S.φ.nonlight c).card := by
  by_contra hn
  have hcard : (S.φ.nonlight c).card ≤ 1 := by omega
  have hex : ∃ x ∈ S.φ.movable c, ∀ v ∈ S.φ.nonlight c, v = x := by
    by_cases hne : (S.φ.nonlight c).Nonempty
    · obtain ⟨x,hx⟩ := hne
      exact ⟨x,S.φ.nonlight_sub_movable hm c hc.1 hx,
        fun v hv => Finset.card_le_one.mp hcard v hv x hx⟩
    · obtain ⟨x,hx⟩ := S.φ.movable_nonempty c hc
      exact ⟨x,hx,fun v hv => (hne ⟨v,hv⟩).elim⟩
  obtain ⟨x,hx,hunique⟩ := hex
  obtain ⟨T,hT,hsmall,hcls⟩ := expose_puncture hmove S c hc x hx
  have hlight (v : F.Vertex) (hv : v ∈ T.φ.cls T.φ.small) :
      (neighbors F T.φ.B v).card ≤ T.φ.b + 1 := by
    rw [hsmall,hcls] at hv
    rw [hT.B_eq,hT.b_eq]
    by_contra hn
    exact (Finset.mem_erase.mp hv).1 (hunique v
      (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hv).2,by omega⟩))
  by_cases hb : T.φ.b = 1
  · exact light_small_impossible_one hm T hb hlight
  · have hpos := T.residual_pos
    exact light_small_impossible_of_tree_contact hm T (hcontact T (by omega)) hlight

end
end ChenLihWu.Certificate.State
