module

public import Certificate.Moves
public import Certificate.DegreeBounds

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open Relation

namespace Almost

variable {F : FiniteGraph} {k s : ℕ}

/-- Shift the small class along a route that avoids the frozen colors `P`.
Any property preserved by a move outside `P` holds at the end of the shift. -/
theorem expose_preserving (φ : Almost F k s) (P : Finset (Fin k)) (c : Fin k)
    (hc : c ∉ P)
    (hpath : ReflTransGen (fun i j => i ∉ P ∧ j ∉ P ∧ φ.Arc i j) c φ.small)
    (I : Almost F k s → Prop) (hI : I φ)
    (hstep : ∀ (ψ : Almost F k s) (d : Fin k) (x : F.Vertex)
      (hd : d ≠ ψ.small) (hx : x ∈ ψ.cls d)
      (hmiss : ∀ y ∈ ψ.cls ψ.small, ¬ F.graph.Adj x y),
      d ∉ P → ψ.small ∉ P → I ψ → I (ψ.move d x hd hx hmiss)) :
    ∃ ψ : Almost F k s, ψ.small = c ∧ ψ.cls c ⊆ φ.cls c ∧
      (∀ d ∈ P, ψ.cls d = φ.cls d) ∧ I ψ := by
  by_cases hroot : c = φ.small
  · exact ⟨φ, hroot.symm, Finset.Subset.refl _, fun _ _ => rfl, hI⟩

  -- Freeze c while exposing the next color, so its original arc witness survives.
  obtain ⟨d, hdc, ⟨_, hdP, hcd⟩, htail⟩ :=
    Directed.first_avoiding_source _ hpath hroot
  have suffix : ReflTransGen (fun i j => i ∉ insert c P ∧ j ∉ insert c P ∧ φ.Arc i j)
      d φ.small :=
    ReflTransGen.mono (fun _ _ ⟨hi, hj, hiP, hjP, arc⟩ =>
      ⟨by simp [hi, hiP], by simp [hj, hjP], arc⟩) _ _ htail
  obtain ⟨θ, hsmall, hsub, hfixed, hθ⟩ :=
    expose_preserving φ (insert c P) d (by simp [hdc, hdP]) suffix I hI
      (fun ψ e x he hx hm heP hsP =>
        hstep ψ e x he hx hm (fun h => heP (Finset.mem_insert_of_mem h))
          (fun h => hsP (Finset.mem_insert_of_mem h)))

  -- Move the witness from c into d, which is now small.
  obtain ⟨hne, x, hx, hmiss⟩ := hcd
  have hclass := hfixed c (Finset.mem_insert_self _ _)
  have hcθ : c ≠ θ.small := hsmall.symm ▸ hne
  have hxθ : x ∈ θ.cls c := hclass.symm ▸ hx
  have hmθ : ∀ y ∈ θ.cls θ.small, ¬ F.graph.Adj x y := by
    rw [hsmall]
    exact fun y hy => hmiss y (hsub hy)
  refine ⟨θ.move c x hcθ hxθ hmθ, rfl, ?_, ?_,
    hstep θ c x hcθ hxθ hmθ hc (hsmall.symm ▸ hdP) hθ⟩
  · rw [θ.move_cls, ite_eq_left rfl, hclass]
    exact Finset.erase_subset _ _
  · intro a ha
    have hac : a ≠ c := fun he => hc (he ▸ ha)
    have has : a ≠ θ.small := fun he => hdP (he.trans hsmall ▸ ha)
    rw [θ.move_cls, ite_eq_right hac, ite_eq_right has]
    exact hfixed a (Finset.mem_insert_of_mem ha)
termination_by Pᶜ.card
decreasing_by
  rw [Finset.compl_insert]
  exact Finset.card_erase_lt_of_mem (Finset.mem_compl.mpr hc)

end Almost

namespace State

variable {F : FiniteGraph} {k s : ℕ}

/-- Only the accessibility part of a single move is left as mathematical input. -/
def MovePreservation : Prop :=
  ∀ (S : State F k s) (c : Fin k) (x : F.Vertex)
    (hc : c ≠ S.φ.small) (hx : x ∈ S.φ.cls c)
    (hm : ∀ y ∈ S.φ.cls S.φ.small, ¬ F.graph.Adj x y),
    (S.φ.move c x hc hx hm).accessible = S.φ.accessible

/-- A legal move transfers one vertex between the source and the small class.
Every other class and the partition stay fixed. -/
theorem move_with_classes (hmove : MovePreservation (F := F) (k := k) (s := s))
    (S : State F k s) {d : Fin k} {v : F.Vertex} (hd : d ≠ S.φ.small)
    (hv : v ∈ S.φ.cls d) (hm : ∀ z ∈ S.φ.cls S.φ.small, ¬ F.graph.Adj v z) :
    ∃ T : State F k s, S.SamePartition T ∧ T.φ.small = d ∧ T.φ.cls d = (S.φ.cls d).erase v ∧
      T.φ.cls S.φ.small = insert v (S.φ.cls S.φ.small) ∧
      ∀ c, c ≠ d → c ≠ S.φ.small → T.φ.cls c = S.φ.cls c := by
  let T := S.move d v hd hv hm (hmove S d v hd hv hm)
  refine ⟨T,S.move_same d v hd hv hm _,rfl,?_,?_,?_⟩
  · exact (S.φ.move_cls d v hd hv hm d).trans (ite_eq_left rfl)
  · change (S.φ.move d v hd hv hm).cls S.φ.small = _
    rw [S.φ.move_cls,ite_eq_right hd.symm,ite_eq_left rfl]
  · intro c hcd hcs
    change (S.φ.move d v hd hv hm).cls c = _
    rw [S.φ.move_cls,ite_eq_right hcd,ite_eq_right hcs]

/-- Expose a reachable color as small while preserving a move invariant.
Recursion freezes the source of each arc until its witness is moved. -/
theorem expose_with_invariant (hmove : MovePreservation (F := F) (k := k) (s := s))
    (S : State F k s) (P : Finset (Fin k)) (c : Fin k) (hc : c ∉ P)
    (hpath : ReflTransGen (fun i j => i ∉ P ∧ j ∉ P ∧ S.φ.Arc i j) c S.φ.small)
    (I : State F k s → Prop) (hI : I S)
    (hstep : ∀ (T : State F k s) (d : Fin k) (x : F.Vertex)
      (hd : d ≠ T.φ.small) (hx : x ∈ T.φ.cls d)
      (hmiss : ∀ y ∈ T.φ.cls T.φ.small, ¬ F.graph.Adj x y),
      d ∉ P → T.φ.small ∉ P → I T → I (T.move d x hd hx hmiss (hmove T d x hd hx hmiss))) :
    ∃ T : State F k s, S.SamePartition T ∧ T.φ.small = c ∧
      T.φ.cls c ⊆ S.φ.cls c ∧ (∀ d ∈ P, T.φ.cls d = S.φ.cls d) ∧ I T := by
  let lifted (φ : Almost F k s) : Prop :=
    ∃ T : State F k s, T.φ = φ ∧ S.SamePartition T ∧ I T
  have hS : lifted S.φ := ⟨S, rfl, SamePartition.refl S, hI⟩
  obtain ⟨ψ, hsmall, hsub, hfixed, T, rfl, hpartition, hTI⟩ :=
    S.φ.expose_preserving P c hc hpath lifted hS (by
      rintro φ d x hd hx hmiss hdP hsP ⟨T, rfl, hST, hIT⟩
      exact ⟨T.move d x hd hx hmiss (hmove T d x hd hx hmiss), rfl,
        hST.trans (T.move_same d x hd hx hmiss _), hstep T d x hd hx hmiss hdP hsP hIT⟩)
  exact ⟨T, hpartition, hsmall, hsub, hfixed, hTI⟩

/-- Freeze a family of colors while exposing a reachable color as small.
Recursion freezes the source of each next arc, so every chosen witness stays
in its original class until it is moved. -/
theorem expose (hmove : MovePreservation (F := F) (k := k) (s := s))
    (S : State F k s) (P : Finset (Fin k)) (c : Fin k) (hc : c ∉ P)
    (hpath : ReflTransGen (fun i j => i ∉ P ∧ j ∉ P ∧ S.φ.Arc i j) c S.φ.small) :
    ∃ T : State F k s, S.SamePartition T ∧ T.φ.small = c ∧
      T.φ.cls c ⊆ S.φ.cls c ∧ ∀ d ∈ P, T.φ.cls d = S.φ.cls d := by
  obtain ⟨T,hT,hs,hsu,hf,_⟩ := S.expose_with_invariant hmove P c hc hpath (fun _ => True)
    trivial (by intros; trivial)
  exact ⟨T,hT,hs,hsu,hf⟩

end State

namespace SingleExit

variable {F : FiniteGraph} {k s : ℕ} {S : State F k s}

theorem member_dominated (R : SingleExit S) (c : Fin k) (hc : c ∈ R.members) :
    c ∈ Directed.dominated S.φ.Arc S.φ.small R.exit := by
  apply (Directed.mem_dominated _).mpr
  refine ⟨(Finset.mem_filter.mp (R.accessible hc)).2,?_,?_⟩
  · intro he
    exact R.exit_notMem (he ▸ hc)
  · intro havoid
    obtain ⟨a,ha,d,hd,had,hdo⟩ := Directed.exit_on_route
      (Directed.Avoid S.φ.Arc R.exit) havoid hc R.small_notMem
    have hdacc : d ∈ S.φ.accessible := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,ReflTransGen.mono (fun _ _ h => h.2.2) _ _ hdo⟩
    exact had.2.1 (R.unique_exit a ha d hdacc hd had.2.2)

/-- The root can reach the small class without entering a single-exit family. -/
theorem exit_route (R : SingleExit S) :
    ReflTransGen (fun i j => i ∉ R.members ∧ j ∉ R.members ∧ S.φ.Arc i j)
      R.exit S.φ.small := by
  by_cases he : R.exit = S.φ.small
  · rw [he]
  have hpath : S.φ.Reach R.exit S.φ.small := (Finset.mem_filter.mp R.exit_accessible).2
  obtain ⟨d,hde,hed,hdpath⟩ := Directed.first_avoiding_source S.φ.Arc hpath he
  have hno : ∀ c ∈ R.members,
      ¬ ReflTransGen (Directed.Avoid S.φ.Arc R.exit) c S.φ.small := by
    intro c hc
    exact ((Directed.mem_dominated _).mp (R.member_dominated c hc)).2.2
  have hdout : d ∉ R.members := fun hd => hno d hd hdpath
  have hp := Directed.avoid_set_of_no_route (Directed.Avoid S.φ.Arc R.exit) hdpath hno
  exact (ReflTransGen.mono (fun _ _ h => ⟨h.1,h.2.1,h.2.2.2.2⟩) _ _ hp).head
    ⟨R.exit_notMem,hdout,hed⟩

/-- Expose the exit while freezing every family class. Among the exit and the
family colors, no class gains a vertex. -/
theorem expose_exit (R : SingleExit S) (hmove : State.MovePreservation (F := F) (k := k) (s := s)) :
    ∃ T : State F k s, S.SamePartition T ∧ T.φ.small = R.exit ∧
      (∀ d ∈ insert R.exit R.members, T.φ.cls d ⊆ S.φ.cls d) ∧
      ∀ d ∈ R.members, T.φ.cls d = S.φ.cls d := by
  obtain ⟨T,hT,hs,hsub,hfix⟩ := S.expose hmove R.members R.exit R.exit_notMem R.exit_route
  refine ⟨T,hT,hs,?_,hfix⟩
  intro d hd
  rcases Finset.mem_insert.mp hd with rfl | hd
  · exact hsub
  · exact (hfix _ hd).subset

end SingleExit

/-- Assemble the two physical recolorings; the degree bound is a separate
proved consequence of admissibility and the family's unique exit. -/
theorem shift_family {F : FiniteGraph} {k s : ℕ} (hm : Minimal k s F)
    (hmove : State.MovePreservation (F := F) (k := k) (s := s))
    (S : State F k s) (R : SingleExit S) :
    ∃ (T U : State F k s) (z : F.Vertex),
      S.SamePartition T ∧ S.SamePartition U ∧
      (∀ c ∈ R.members, T.φ.cls c = S.φ.cls c) ∧
      U.φ.small ∈ R.members ∧
      (∀ c, c ∉ R.members → U.φ.cls c = T.φ.cls c ∨
        U.φ.cls c = insert z (T.φ.cls c)) ∧
      (neighbors F S.φ.B z).card ≤ S.φ.b + R.members.card + 1 := by
  obtain ⟨T,hT,hsmall,hsub,hfixed⟩ := R.expose_exit hmove
  obtain ⟨c,hc,hce⟩ := R.has_exit
  obtain ⟨z,hz,hmiss⟩ := hce.2
  have hzT : z ∈ T.φ.cls c := (hfixed c hc).symm ▸ hz
  have hcT : c ≠ T.φ.small := by rw [hsmall]; exact hce.1
  have hmT : ∀ y ∈ T.φ.cls T.φ.small, ¬ F.graph.Adj z y := by
    rw [hsmall]
    exact fun y hy => hmiss y (hsub _ (Finset.mem_insert_self _ _) hy)
  obtain ⟨U,hTU,hUs,_,hUE,hUfixed⟩ := T.move_with_classes hmove hcT hzT hmT
  refine ⟨T,U,z,hT,hT.trans hTU,hfixed,hUs.symm ▸ hc,?_,R.member_degree hm S c hc z hz⟩
  intro d hd
  by_cases hds : d = T.φ.small
  · exact Or.inr (hds.symm ▸ hUE)
  · exact Or.inl (hUfixed d (fun h => hd (h.symm ▸ hc)) hds)

end
end ChenLihWu.Certificate
