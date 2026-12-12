module

public import Certificate.PairReturn

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open Relation ChenLihWu.Certificate.Directed
open scoped BigOperators

namespace Almost

variable {F : FiniteGraph} {k s : ℕ}

/-- Other accessible colors in which a vertex has no neighbor. -/
private def missedColors (φ : Almost F k s) (c : Fin k) (x : F.Vertex) : Finset (Fin k) :=
  (φ.accessible.erase c).filter (fun j => ∀ y ∈ φ.cls j, ¬ F.graph.Adj x y)

private theorem mem_missedColors (φ : Almost F k s) {c j : Fin k} {x : F.Vertex} :
    j ∈ φ.missedColors c x ↔
      j ≠ c ∧ j ∈ φ.accessible ∧ ∀ y ∈ φ.cls j, ¬ F.graph.Adj x y := by
  simp [missedColors,and_assoc]

private theorem residual_degree_le_missedColors (φ : Almost F k s) (hm : Minimal k s F)
    (c : Fin k) (hc : c ∈ φ.accessible) (x : F.Vertex) :
    (neighbors F φ.B x).card ≤ φ.b + 1 + (φ.missedColors c x).card := by
  classical
  let J := φ.accessible.erase c
  let M := φ.missedColors c x
  have hMJ : M ⊆ J := Finset.filter_subset _ _
  have hsee (j : Fin k) (hj : j ∈ J \ M) : ∃ y ∈ φ.cls j, F.graph.Adj x y := by
    by_contra! h
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1,h⟩)
  have hA := φ.residual_degree_add_seen_le hm x (J \ M)
    (Finset.sdiff_subset.trans (Finset.erase_subset _ _)) hsee
  have hsum := Finset.card_sdiff_add_card_eq_card hMJ
  have hJ : J.card + 1 = φ.a :=
    Finset.card_erase_add_one hc
  have hab := φ.a_add_b
  change _ ≤ φ.b + 1 + M.card
  omega

end Almost

namespace SingleExit

variable {F : FiniteGraph} {k s : ℕ} {S : State F k s}

private theorem missedColors_subset (R : SingleExit S) {c : Fin k} (hc : c ∈ R.members)
    {x : F.Vertex} (hx : x ∈ S.φ.cls c) :
    S.φ.missedColors c x ⊆ insert R.exit R.members := by
  intro j hj
  obtain ⟨hjc,hja,hmiss⟩ := S.φ.mem_missedColors.mp hj
  by_cases hjR : j ∈ R.members
  · exact Finset.mem_insert_of_mem hjR
  · rw [R.unique_exit c hc j hja hjR ⟨hjc.symm,x,hx,hmiss⟩]
    exact Finset.mem_insert_self _ _

end SingleExit

namespace State

variable {F : FiniteGraph} {k s : ℕ}

/-- The positive excess in Lemma 4.5(i) yields a movable vertex with at
least `2b+1` residual neighbors. -/
private theorem exists_large_residual_degree (S : State F k s) (hm : Minimal k s F)
    (hmove : MovePreservation (F := F) (k := k) (s := s)) (hcontact : S.TreeContact)
    (c : Fin k) (hc : S.φ.Terminal c) :
    ∃ x ∈ S.φ.cls c, 2 * S.φ.b < (neighbors F S.φ.B x).card := by
  by_contra! h
  have hlo := S.movable_excess_of_contact hm hmove hcontact c hc
  have hhi : (∑ x ∈ S.φ.movable c, (neighbors F S.φ.B x).card) ≤
      ∑ _x ∈ S.φ.movable c, 2 * S.φ.b :=
    Finset.sum_le_sum (fun x hx => h x (Finset.mem_filter.mp hx).1)
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm (S.φ.movable c).card] at hhi
  omega

/-- A cut with one outside target after deletion of `c` has at least
`b-1` members, by the missed-color count of Lemma 4.5(ii). -/
private theorem one_target_card (S : State F k s) (hm : Minimal k s F) (R : SingleExit S)
    (hdegree : ∀ p ∈ R.members, ∃ x ∈ S.φ.cls p, 2 * S.φ.b < (neighbors F S.φ.B x).card)
    (c : Fin k) (X : Finset (Fin k)) (hXD : X ⊆ R.members.erase c) (hXn : X.Nonempty)
    (hXone : (outsideTargets S.φ.Arc (insert R.exit (R.members.erase c)) X).card = 1) :
    S.φ.b - 1 ≤ X.card := by
  classical
  obtain ⟨p,hpX⟩ := hXn
  have hp := Finset.mem_of_mem_erase (hXD hpX)
  obtain ⟨x,hxp,hdeg⟩ := hdegree p hp
  have hmiss := S.φ.residual_degree_le_missedColors hm p (R.accessible hp) x
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp hXone
  have hsub : S.φ.missedColors p x ⊆ insert c (insert y (X.erase p)) := by
    intro j hj
    obtain ⟨hjp,_,hmj⟩ := S.φ.mem_missedColors.mp hj
    by_cases hjX : j ∈ X
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hjp,hjX⟩))
    by_cases hjc : j = c
    · exact hjc.symm ▸ Finset.mem_insert_self _ _
    have hjU : j ∈ insert R.exit (R.members.erase c) := by
      rcases Finset.mem_insert.mp (R.missedColors_subset hp hxp hj) with rfl | hjR
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hjc,hjR⟩)
    have hjout : j ∈ outsideTargets S.φ.Arc (insert R.exit (R.members.erase c)) X :=
      mem_outsideTargets.mpr ⟨Finset.mem_sdiff.mpr ⟨hjU,hjX⟩,p,hpX,hjp.symm,x,hxp,hmj⟩
    rw [hy] at hjout
    exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hjout)))
  have hcard := Finset.card_le_card hsub
  have hc := Finset.card_insert_le c (insert y (X.erase p))
  have hy := Finset.card_insert_le y (X.erase p)
  have herase := Finset.card_erase_add_one hpX
  omega

/-- Lemma 6.7's common witness for all high pairs. Keep the same incoming
arc into the terminal color in each application of the Hall route theorem. -/
theorem common_pair_return_of_contact (hm : Minimal k s F) (S : State F k s)
    (hmove : MovePreservation (F := F) (k := k) (s := s)) (hcontact : S.TreeContact)
    (R : SingleExit S) (c : Fin k) (hc : c ∈ R.members)
    (hb : 3 ≤ S.φ.b) (hr : R.members.card ≤ 2 * S.φ.b - 2) :
    ∃ d ∈ R.members, ∃ w ∈ S.φ.cls d,
      ∀ x₁ ∈ S.φ.high c, ∀ x₂ ∈ S.φ.high c, x₁ ≠ x₂ → S.PairReturn c x₁ x₂ w := by
  classical
  let D := R.members.erase c
  let V := insert R.exit (insert c D)
  have hV : V = insert R.exit R.members := by
    simp only [V,D,Finset.insert_erase hc]
  have hcD : c ∉ insert R.exit D := by
    have hce : c ≠ R.exit := fun h => R.exit_notMem (h ▸ hc)
    simp [D,hce]
  have hdegree : ∀ p ∈ R.members, ∃ x ∈ S.φ.cls p, 2 * S.φ.b < (neighbors F S.φ.B x).card :=
    fun p hp => S.exists_large_residual_degree hm hmove hcontact p (R.terminal p hp)
  have hDcard : D.card + 1 = R.members.card := Finset.card_erase_add_one hc
  have hD : D.Nonempty := by
    obtain ⟨x,hx,hdeg⟩ := hdegree c hc
    have hup := R.member_degree hm S c hc x hx
    exact Finset.card_pos.mp (by omega)
  have hcut (X : Finset (Fin k)) (hXD : X ⊆ D) (hXn : X.Nonempty) :
      2 ≤ (outsideTargets S.φ.Arc V X).card := by
    obtain ⟨y,hy,z,hz,hyz,hay,haz⟩ := R.two_outside_targets c hc X hXD hXn
    rw [hV]
    exact Finset.one_lt_card.mpr
      ⟨y,mem_outsideTargets.mpr ⟨hy,hay⟩,z,mem_outsideTargets.mpr ⟨hz,haz⟩,hyz⟩
  obtain ⟨d,hd,harc,hretained⟩ := Directed.exists_retained_incoming S.φ.Arc D R.exit c
    hcD hD (S.φ.b - 1) (by omega) hcut (S.one_target_card hm R hdegree c)
  obtain ⟨hdc,w,hw,hmw⟩ := harc
  refine ⟨d,Finset.mem_of_mem_erase hd,w,hw,?_⟩
  intro x₁ hn₁ x₂ hn₂ hne
  obtain ⟨hx₁,hdeg₁⟩ := Finset.mem_filter.mp hn₁
  obtain ⟨hx₂,hdeg₂⟩ := Finset.mem_filter.mp hn₂
  have hl₁ := S.φ.residual_degree_le_missedColors hm c (R.accessible hc) x₁
  have hl₂ := S.φ.residual_degree_le_missedColors hm c (R.accessible hc) x₂
  obtain ⟨j₁,hj₁⟩ := Finset.card_pos.mp
    (show 0 < (S.φ.missedColors c x₁).card by omega)
  obtain ⟨a,ha,b,hb',hab⟩ := Finset.one_lt_card.mp
    (show 1 < (S.φ.missedColors c x₂).card by omega)
  have hsecond : ∃ j₂ ∈ S.φ.missedColors c x₂, j₁ ≠ j₂ := by
    by_cases he : j₁ = a
    · exact ⟨b,hb',he.trans_ne hab⟩
    · exact ⟨a,ha,he⟩
  obtain ⟨j₂,hj₂,hj⟩ := hsecond
  have hj₁V : j₁ ∈ V := hV.symm ▸ R.missedColors_subset hc hx₁ hj₁
  have hj₂V : j₂ ∈ V := hV.symm ▸ R.missedColors_subset hc hx₂ hj₂
  obtain ⟨hj₁c,_,hm₁⟩ := S.φ.mem_missedColors.mp hj₁
  obtain ⟨hj₂c,_,hm₂⟩ := S.φ.mem_missedColors.mp hj₂
  let r := retainIncoming S.φ.Arc c d
  obtain ⟨P,Q,hPQ,hP,hQ,hcP,heQ,hpaths⟩ :=
    two_routes r D R.exit c j₁ j₂ hj hj₁V hj₂V hretained
  change P ⊆ V at hP
  change Q ⊆ V at hQ
  rw [hV] at hP hQ
  have hPR : P ⊆ R.members := fun a ha =>
    (Finset.mem_insert.mp (hP ha)).resolve_left (fun he => Finset.disjoint_left.mp hPQ (he ▸ ha) heQ)
  have execute {x y : F.Vertex} {jE jT : Fin k}
      (hx : x ∈ S.φ.cls c) (hy : y ∈ S.φ.cls c) (hxy : x ≠ y)
      (hmx : ∀ v ∈ S.φ.cls jE, ¬ F.graph.Adj x v)
      (hmy : ∀ v ∈ S.φ.cls jT, ¬ F.graph.Adj y v)
      (hjTc : jT ≠ c) (hjT : jT ∈ P) (hjE : jE ∈ Q)
      (hT : ReflTransGen (Inside r P) jT c) (hE : ReflTransGen (Inside r Q) jE R.exit) :
      S.PairReturn c x y w := by
    obtain ⟨v,_,hpref,hvc⟩ := last_avoiding_target _ hT hjTc
    have hvd : v = d := hvc.2.2.2.resolve_left (fun h => h rfl)
    subst v
    have hE' : ReflTransGen (Inside S.φ.Arc Q) jE R.exit :=
      ReflTransGen.mono (fun _ _ h => ⟨h.1,h.2.1,h.2.2.1⟩) _ _ hE
    have hpref' : ReflTransGen (Avoid (Inside S.φ.Arc P) c) jT d :=
      ReflTransGen.mono (fun _ _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩) _ _ hpref
    exact S.pair_return_disjoint_witness hmove R hc hx hy hxy hmx hmy hjTc
      P Q hPQ hPR hQ hcP hjE hjT hvc.1 hdc hw hmw hE' hpref'
  rcases hpaths with ⟨hj₁P,hj₂Q,hT,hE⟩ | ⟨hj₂P,hj₁Q,hT,hE⟩
  · exact swap_pair_return (execute hx₂ hx₁ hne.symm hm₂ hm₁ hj₁c hj₁P hj₂Q hT hE)
  · exact execute hx₁ hx₂ hne hm₁ hm₂ hj₂c hj₂P hj₁Q hT hE

end State

end
end ChenLihWu.Certificate
