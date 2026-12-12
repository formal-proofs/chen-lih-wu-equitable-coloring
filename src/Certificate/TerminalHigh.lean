module

public import Certificate.ProposalBound
public import Certificate.AccessibleFill
public import Certificate.ExchangeComponents

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open scoped BigOperators
open Relation

namespace Almost

variable {F : FiniteGraph} {k s : ℕ}

/-- Vertices witnessing a move into another accessible class. -/
def movable (φ : Almost F k s) (c : Fin k) : Finset F.Vertex :=
  (φ.cls c).filter (fun x => ∃ d ∈ φ.accessible, d ≠ c ∧
    ∀ y ∈ φ.cls d, ¬ F.graph.Adj x y)

def immovable (φ : Almost F k s) (c : Fin k) : Finset F.Vertex :=
  φ.cls c \ φ.movable c

/-- Seeing every other accessible color leaves at most `b+1` residual
neighbors. This pigeonhole argument uses actual neighboring color fibers. -/
theorem immovable_degree (φ : Almost F k s) (hm : Minimal k s F)
    (c : Fin k) (hc : c ∈ φ.accessible) (x : F.Vertex) (hx : x ∈ φ.immovable c) :
    (neighbors F φ.B x).card ≤ φ.b + 1 := by
  classical
  let J := φ.accessible.erase c
  have hsee (d : Fin k) (hd : d ∈ J) : ∃ y ∈ φ.cls d, F.graph.Adj x y := by
    by_contra hn
    push Not at hn
    have hdc := (Finset.mem_erase.mp hd).1
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hx).1,d,(Finset.mem_erase.mp hd).2,hdc,hn⟩)
  have hbudget := φ.residual_degree_add_seen_le hm x J (Finset.erase_subset _ _) hsee
  have hJ : J.card + 1 = φ.a := Finset.card_erase_add_one hc
  have hab := φ.a_add_b
  omega

theorem nonlight_sub_movable (φ : Almost F k s) (hm : Minimal k s F)
    (c : Fin k) (hc : c ∈ φ.accessible) : φ.nonlight c ⊆ φ.movable c := by
  intro x hx
  have hxc := (Finset.mem_filter.mp hx).1
  by_contra hn
  have hd := φ.immovable_degree hm c hc x (Finset.mem_sdiff.mpr ⟨hxc,hn⟩)
  have := (Finset.mem_filter.mp hx).2
  omega

theorem movable_nonempty (φ : Almost F k s) (c : Fin k) (hc : φ.Terminal c) :
    (φ.movable c).Nonempty := by
  have hp := (Finset.mem_filter.mp hc.1).2
  obtain ⟨d,_,hcd,hdpath⟩ := Directed.first_avoiding_source φ.Arc hp hc.2.1
  obtain ⟨x,hx,hmiss⟩ := hcd.2
  have hdacc : d ∈ φ.accessible := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ReflTransGen.mono (fun _ _ h => h.2.2) _ _ hdpath⟩
  exact ⟨x,Finset.mem_filter.mpr ⟨hx,d,hdacc,hcd.1.symm,hmiss⟩⟩

end Almost

/-- A tree component of the incidence graph in Corollary 4.3. All owner
degrees attain the bound. The generic component lemmas construct this object
from positive shore excess; none of its fields is a new axiom. -/
structure ExchangeTree {F : FiniteGraph} {k s : ℕ} (S : State F k s) where
  U : Finset F.Vertex
  accessible : U ⊆ S.φ.A
  independent : Independent F U
  degree_bound : ∀ u ∈ U, (neighbors F S.φ.B u).card ≤ S.φ.b + 1
  component : (F.graph.between (U : Set F.Vertex) S.φ.B).ConnectedComponent
  supported : ∀ v ∈ component.supp, v ∈ U ∪ S.φ.B
  tree : component.toSimpleGraph.IsTree
  saturated : ∀ u ∈ U, u ∈ component.supp →
    (neighbors F S.φ.B u).card = S.φ.b + 1

namespace State

variable {F : FiniteGraph} {k s : ℕ}

/-- The nonempty-contact conclusion of manuscript Corollary 4.3, for an
actual tree and a recoloring on the same accessible/residual partition. -/
def TreeContact (S : State F k s) : Prop :=
  ∀ (T : ExchangeTree S), (∃ u ∈ T.U, u ∈ T.component.supp) →
    ∀ (ψ : State F k s), S.SamePartition ψ →
    T.U ⊆ ψ.φ.cls ψ.φ.small →
    ∃ y ∈ S.φ.B, y ∈ T.component.supp ∧
      ∃ v ∈ ψ.φ.cls ψ.φ.small, v ∉ T.U ∧ F.graph.Adj y v

/-- Terminality lets any movable vertex depart first, with its original
class becoming exactly the punctured small class. -/
theorem expose_puncture (hmove : MovePreservation (F := F) (k := k) (s := s))
    (S : State F k s) (c : Fin k) (hc : S.φ.Terminal c)
    (x : F.Vertex) (hx : x ∈ S.φ.movable c) :
    ∃ T : State F k s, S.SamePartition T ∧ T.φ.small = c ∧
      T.φ.cls c = (S.φ.cls c).erase x := by
  obtain ⟨hx,d,hd,hdc,hmiss⟩ := Finset.mem_filter.mp hx
  have hp := hc.2.2 d hd hdc
  have hpath : ReflTransGen (fun i j => i ∉ ({c} : Finset (Fin k)) ∧
      j ∉ ({c} : Finset (Fin k)) ∧ S.φ.Arc i j) d S.φ.small := by
    exact ReflTransGen.mono (fun i j h => ⟨by simpa using h.1,
      by simpa using h.2.1,h.2.2⟩) _ _ hp
  obtain ⟨T,hT,hsmall,hsub,hfixed⟩ := S.expose hmove {c} d (by simpa using hdc) hpath
  have hTc := hfixed c (Finset.mem_singleton_self _)
  have hxT : x ∈ T.φ.cls c := hTc.symm ▸ hx
  have hcT : c ≠ T.φ.small := by rw [hsmall]; exact hdc.symm
  have hmissT : ∀ y ∈ T.φ.cls T.φ.small, ¬ F.graph.Adj x y := by
    rw [hsmall]
    exact fun y hy => hmiss y (hsub hy)
  let U := T.move c x hcT hxT hmissT (hmove T c x hcT hxT hmissT)
  refine ⟨U,hT.trans (T.move_same c x hcT hxT hmissT _),rfl,?_⟩
  change (T.φ.move c x hcT hxT hmissT).cls c = _
  rw [T.φ.move_cls c x hcT hxT hmissT c,ite_eq_left rfl,hTc]

/-- The contact statement also holds for an isolated residual vertex. -/
theorem tree_contact_including_isolated (hm : Minimal k s F) (S : State F k s)
    (hcontact : S.TreeContact) (T : ExchangeTree S) (ψ : State F k s)
    (hψ : S.SamePartition ψ) (hsmallU : T.U ⊆ ψ.φ.cls ψ.φ.small) :
    ∃ y ∈ S.φ.B, y ∈ T.component.supp ∧
      ∃ v ∈ ψ.φ.cls ψ.φ.small, v ∉ T.U ∧ F.graph.Adj y v := by
  by_cases howner : ∃ u ∈ T.U, u ∈ T.component.supp
  · exact hcontact T howner ψ hψ hsmallU
  · obtain ⟨y,hyT⟩ := T.component.nonempty_supp
    have hyB : y ∈ S.φ.B := by
      rcases Finset.mem_union.mp (T.supported y hyT) with hyU | hyB
      · exact (howner ⟨y,hyU,hyT⟩).elim
      · exact hyB
    have hyψ : y ∈ ψ.φ.B := hψ.B_eq.symm ▸ hyB
    obtain ⟨v,hv,ha⟩ := ψ.φ.residual_sees hm y hyψ ψ.φ.small ψ.φ.small_accessible
    have hvU : v ∉ T.U := by
      intro hvU
      have hcut : (F.graph.between (T.U : Set F.Vertex) S.φ.B).Adj y v :=
        ⟨ha,Or.inr ⟨hyB,hvU⟩⟩
      exact howner ⟨v,hvU,T.component.mem_supp_of_adj_mem_supp hyT hcut⟩
    exact ⟨y,hyB,hyT,v,hv,hvU,ha⟩

/-- Exposing each possible departing vertex forces two distinct movable
vertices to see every saturated incidence tree. -/
theorem tree_two_movable (hm : Minimal k s F) (S : State F k s)
    (hmove : MovePreservation (F := F) (k := k) (s := s)) (hcontact : S.TreeContact)
    (c : Fin k) (hc : S.φ.Terminal c) (T : ExchangeTree S)
    (hU : T.U = S.φ.immovable c) :
    2 ≤ (componentOwners _ T.component S.φ.B (S.φ.movable c)).card := by
  classical
  let W := componentOwners _ T.component S.φ.B (S.φ.movable c)
  change 2 ≤ W.card
  by_contra hn
  have hcard : W.card ≤ 1 := by omega
  have hex : ∃ x ∈ S.φ.movable c, ∀ v ∈ W, v = x := by
    by_cases hw : W.Nonempty
    · obtain ⟨x,hx⟩ := hw
      exact ⟨x,(Finset.mem_filter.mp hx).1,
        fun v hv => Finset.card_le_one.mp hcard v hv x hx⟩
    · obtain ⟨x,hx⟩ := S.φ.movable_nonempty c hc
      exact ⟨x,hx,fun v hv => (hw ⟨v,hv⟩).elim⟩
  obtain ⟨x,hx,hunique⟩ := hex
  obtain ⟨ψ,hψ,hsmall,hcls⟩ := S.expose_puncture hmove c hc x hx
  have hsmallU : T.U ⊆ ψ.φ.cls ψ.φ.small := by
    rw [hsmall,hcls,hU]
    intro u hu
    have hue : u ≠ x := by
      intro he
      subst u
      exact (Finset.mem_sdiff.mp hu).2 hx
    exact Finset.mem_erase.mpr ⟨hue,(Finset.mem_sdiff.mp hu).1⟩
  obtain ⟨y,hy,hyT,v,hv,hvU,ha⟩ := S.tree_contact_including_isolated hm hcontact T ψ hψ hsmallU
  rw [hsmall,hcls] at hv
  have hvC := (Finset.mem_erase.mp hv).2
  have hvM : v ∈ S.φ.movable c := by
    by_contra hvn
    apply hvU
    rw [hU]
    exact Finset.mem_sdiff.mpr ⟨hvC,hvn⟩
  have hvW : v ∈ W := Finset.mem_filter.mpr ⟨hvM,y,
    Finset.mem_filter.mpr ⟨hy,hyT⟩,ha.symm⟩
  exact (Finset.mem_erase.mp hv).1 (hunique v hvW)

/-- Lemma 4.5(i) follows by counting saturated tree components. The
component count, tree characterization and edge charging are all proved. -/
theorem movable_excess_of_contact (hm : Minimal k s F) (S : State F k s)
    (hmove : MovePreservation (F := F) (k := k) (s := s)) (hcontact : S.TreeContact)
    (c : Fin k) (hc : S.φ.Terminal c) :
    2 * S.φ.b * (S.φ.movable c).card + 2 ≤
      ∑ x ∈ S.φ.movable c, (neighbors F S.φ.B x).card := by
  classical
  let U := S.φ.immovable c
  let M := S.φ.movable c
  let B := S.φ.B
  let G := F.graph.between (U : Set F.Vertex) B
  let P := positiveComponents F U B S.φ.b
  have hUsub : U ⊆ S.φ.cls c := Finset.sdiff_subset
  have hUA : U ⊆ S.φ.A := hUsub.trans (S.φ.cls_sub_A c hc.1)
  have hUB : Disjoint U B := by
    apply Finset.disjoint_left.mpr
    intro u hu hb
    exact (Finset.mem_sdiff.mp hb).2 (hUA hu)
  have hdeg : ∀ u ∈ U, (neighbors F B u).card ≤ S.φ.b + 1 := by
    exact fun u hu => S.φ.immovable_degree hm c hc.1 u hu
  have hbudget := positiveComponents_budget U B S.φ.b hUB hdeg
  have htwo : ∀ C ∈ P, 2 ≤ (componentOwners G C B M).card := by
    intro C hC
    have hchar := component_tree_of_balance U B S.φ.b hUB hdeg C
      (Finset.mem_filter.mp hC).2
    let T : ExchangeTree S := {
      U := U
      accessible := hUA
      independent := fun u hu v hv => S.φ.cls_independent c u (hUsub hu) v (hUsub hv)
      degree_bound := hdeg
      component := C
      supported := hchar.2.1
      tree := hchar.1
      saturated := hchar.2.2 }
    exact tree_two_movable hm S hmove hcontact c hc T rfl
  have hlower : 2 * P.card ≤ ∑ C ∈ P, (componentOwners G C B M).card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum htwo
  have hcharge := sum_componentOwners_le G P B M
  have hpart : U.card + M.card = s := by
    have hM : S.φ.movable c ⊆ S.φ.cls c := Finset.filter_subset _ _
    have h := Finset.card_sdiff_add_card_eq_card hM
    have hfull : (S.φ.cls c).card = s := by simpa [Almost.cls,hc.2.1] using S.φ.sizes c
    exact h.trans hfull
  have hBcard : B.card = S.φ.b * s + 1 := S.φ.B_card
  have hcount : S.φ.b * M.card + 1 ≤ P.card := by
    change B.card ≤ S.φ.b * U.card + P.card at hbudget
    have hB' : B.card = S.φ.b * (U.card + M.card) + 1 :=
      hBcard.trans (congrArg (fun n : ℕ => S.φ.b * n + 1) hpart.symm)
    nlinarith
  calc
    2 * S.φ.b * M.card + 2 = 2 * (S.φ.b * M.card + 1) := by ring
    _ ≤ 2 * P.card := Nat.mul_le_mul_left _ hcount
    _ ≤ _ := hlower.trans hcharge

/-- The finite deduction in Lemma 6.3(ii), from the tree-excess bound and
the already recorded two-non-light statement. -/
theorem two_high_of_excess (hm : Minimal k s F) (S : State F k s)
    (R : SingleExit S) (c : Fin k) (hc : c ∈ R.members)
    (hb : 3 ≤ S.φ.b) (hr : R.members.card ≤ 2 * S.φ.b - 2)
    (htwo : 2 ≤ (S.φ.nonlight c).card)
    (hexcess : 2 * S.φ.b * (S.φ.movable c).card + 2 ≤
      ∑ x ∈ S.φ.movable c, (neighbors F S.φ.B x).card) :
    2 ≤ (S.φ.high c).card := by
  classical
  let M := S.φ.movable c
  let d := fun v => (neighbors F S.φ.B v).card
  change 2 * S.φ.b * M.card + 2 ≤ ∑ v ∈ M, d v at hexcess
  have hmov := S.φ.nonlight_sub_movable hm c (R.accessible hc)
  by_contra hn
  have hcard : (S.φ.high c).card ≤ 1 := by omega
  by_cases hh : (S.φ.high c).Nonempty
  · obtain ⟨q,hq⟩ := hh
    have hqC := (Finset.mem_filter.mp hq).1
    have hqM : q ∈ M := hmov (Finset.mem_filter.mpr ⟨hqC,by
      have := (Finset.mem_filter.mp hq).2
      omega⟩)
    have hnotHigh {v : F.Vertex} (hv : v ≠ q) : v ∉ S.φ.high c := by
      intro h
      exact hv (Finset.card_le_one.mp hcard v h q hq)
    have hex : ∃ x ∈ S.φ.nonlight c, x ≠ q := by
      by_contra he
      push Not at he
      have hs : S.φ.nonlight c ⊆ {q} := by intro x hx; simpa using he x hx
      have hn := Finset.card_le_card hs
      simp only [Finset.card_singleton] at hn
      omega
    obtain ⟨x,hx,hxq⟩ := hex
    have hxM : x ∈ M := hmov hx
    have hxdeg : d x = S.φ.b + 2 := by
      have hxlo := (Finset.mem_filter.mp hx).2
      have hxhi : d x ≤ S.φ.b + 2 := by
        by_contra h
        exact hnotHigh hxq (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,by
          change S.φ.b + 2 < d x
          omega⟩)
      change S.φ.b + 1 < d x at hxlo
      omega
    have hqdeg : d q + 1 ≤ 3 * S.φ.b := by
      have hd := SingleExit.member_degree hm S R c hc q hqC
      change d q ≤ S.φ.b + R.members.card + 1 at hd
      omega
    let N := (M.erase q).erase x
    have hxE : x ∈ M.erase q := Finset.mem_erase.mpr ⟨hxq,hxM⟩
    have hsize : N.card + 2 = M.card := by
      have h₁ := Finset.card_erase_of_mem hqM
      have h₂ := Finset.card_erase_of_mem hxE
      change (M.erase q).card = M.card - 1 at h₁
      change ((M.erase q).erase x).card = (M.erase q).card - 1 at h₂
      have hpos₁ : 0 < M.card := Finset.card_pos.mpr ⟨q,hqM⟩
      have hpos₂ : 0 < (M.erase q).card := Finset.card_pos.mpr ⟨x,hxE⟩
      change ((M.erase q).erase x).card + 2 = M.card
      omega
    have hupper : ∑ v ∈ N, d v ≤ 2 * S.φ.b * N.card := by
      have hp (v : F.Vertex) (hv : v ∈ N) : d v ≤ 2 * S.φ.b := by
        have hvE := (Finset.mem_erase.mp hv).2
        have hvq := (Finset.mem_erase.mp hvE).1
        have hvM := (Finset.mem_erase.mp hvE).2
        have hvC := (Finset.mem_filter.mp hvM).1
        have hle : d v ≤ S.φ.b + 2 := by
          by_contra h
          exact hnotHigh hvq (Finset.mem_filter.mpr ⟨hvC,by
            change S.φ.b + 2 < d v
            omega⟩)
        omega
      simpa [Nat.mul_comm] using Finset.sum_le_sum hp
    have hsum₁ := Finset.sum_erase_add M d hqM
    have hsum₂ := Finset.sum_erase_add (M.erase q) d hxE
    change (∑ v ∈ N, d v) + d x = ∑ v ∈ M.erase q, d v at hsum₂
    change 2 * S.φ.b * M.card + 2 ≤ ∑ v ∈ M, d v at hexcess
    rw [← hsize] at hexcess
    nlinarith
  · have hp (v : F.Vertex) (hv : v ∈ M) : d v ≤ 2 * S.φ.b := by
      have hvC := (Finset.mem_filter.mp hv).1
      have hle : d v ≤ S.φ.b + 2 := by
        by_contra h
        exact hh ⟨v,Finset.mem_filter.mpr ⟨hvC,by
          change S.φ.b + 2 < d v
          omega⟩⟩
      omega
    have hupper : ∑ v ∈ M, d v ≤ 2 * S.φ.b * M.card := by
      simpa [Nat.mul_comm] using Finset.sum_le_sum hp
    omega

end State

end
end ChenLihWu.Certificate
