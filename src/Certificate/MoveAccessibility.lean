module

public import Certificate.AccessibleFill

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open Relation

namespace Almost

variable {F : FiniteGraph} {k s : ℕ}

theorem move_fixed_exterior (φ : Almost F k s) (c x hc hx hm) :
    φ.FixedExterior (φ.move c x hc hx hm) := by
  refine ⟨rfl,?_⟩
  intro d hd
  have hdc : d ≠ c := by intro he; exact hd (he.symm ▸ φ.source_accessible c x hc hx hm)
  have hds : d ≠ φ.small := by intro he; exact hd (he.symm ▸ φ.small_accessible)
  rw [φ.move_cls c x hc hx hm d,ite_eq_right hdc,ite_eq_right hds]

theorem cls_sub_move (φ : Almost F k s) (c x hc hx hm) (d : Fin k) (hd : d ≠ c) :
    φ.cls d ⊆ (φ.move c x hc hx hm).cls d := by
  rw [φ.move_cls c x hc hx hm d,ite_eq_right hd]
  by_cases hs : d = φ.small
  · rw [ite_eq_left hs]
    exact Finset.subset_insert _ _
  · rw [ite_eq_right hs]

theorem old_small_accessible (φ : Almost F k s) (c x hc hx hm) :
    φ.small ∈ (φ.move c x hc hx hm).accessible := by
  let ψ := φ.move c x hc hx hm
  have hxcol : φ.color x = some c := by simpa [cls,fiber] using hx
  have hxψ : x ∈ ψ.cls φ.small := by
    change x ∈ (φ.move c x hc hx hm).cls φ.small
    rw [φ.move_cls c x hc hx hm φ.small,ite_eq_right (Ne.symm hc),ite_eq_left rfl]
    exact Finset.mem_insert_self _ _
  have hmiss : ∀ y ∈ ψ.cls c, ¬ F.graph.Adj x y := by
    intro y hy
    change y ∈ (φ.move c x hc hx hm).cls c at hy
    rw [φ.move_cls c x hc hx hm c,ite_eq_left rfl] at hy
    have hycol : φ.color y = some c := by
      simpa [cls,fiber] using Finset.mem_of_mem_erase hy
    exact fun h => φ.proper x y c h hxcol hycol
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ReflTransGen.single ⟨Ne.symm hc,x,hxψ,hmiss⟩⟩

end Almost

namespace State

variable {F : FiniteGraph} {k s : ℕ}

/-- The first inclusion in Lemma 5.5(i), using balanced residual recoloring
and raw path shifts, with no accessibility-preservation assumption. -/
theorem move_no_new (hm : Minimal k s F) (S : State F k s) (c : Fin k) (x : F.Vertex)
    (hc : c ≠ S.φ.small) (hx : x ∈ S.φ.cls c)
    (hmiss : ∀ y ∈ S.φ.cls S.φ.small, ¬ F.graph.Adj x y) :
    (S.φ.move c x hc hx hmiss).accessible ⊆ S.φ.accessible := by
  classical
  let ψ := S.φ.move c x hc hx hmiss
  have hca := S.φ.source_accessible c x hc hx hmiss
  have hframe : S.φ.FixedExterior ψ := S.φ.move_fixed_exterior c x hc hx hmiss
  have hsees (y : F.Vertex) (hy : y ∈ S.φ.B) (d : Fin k) (hd : d ∈ S.φ.accessible) :
      ∃ z ∈ ψ.cls d, F.graph.Adj y z := by
    by_cases hdc : d = c
    · subst d
      exact sees_fixed_small hm S ψ hframe hca y hy
    · obtain ⟨z,hz,hyz⟩ := S.φ.residual_sees hm y hy d hd
      exact ⟨z,S.φ.cls_sub_move c x hc hx hmiss d hdc hz,hyz⟩
  have hclosed (a d : Fin k) (hd : d ∈ S.φ.accessible) (had : ψ.Arc a d) :
      a ∈ S.φ.accessible := by
    by_contra ha
    obtain ⟨y,hy,hymiss⟩ := had.2
    rw [hframe.2 a ha] at hy
    have hycol : S.φ.color y = some a := by simpa [Almost.cls,fiber] using hy
    have hyB : y ∈ S.φ.B := by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro hyA
      obtain ⟨_,d,hd,hcol⟩ := Finset.mem_filter.mp hyA
      have he : a = d := Option.some.inj (hycol.symm.trans hcol)
      exact ha (he.symm ▸ hd)
    obtain ⟨z,hz,hyz⟩ := hsees y hyB d hd
    exact hymiss z hz hyz
  intro a ha
  have hp := (Finset.mem_filter.mp ha).2
  change ReflTransGen ψ.Arc a ψ.small at hp
  induction hp using ReflTransGen.head_induction_on with
  | refl => exact hca
  | @head a d had hpath ih =>
    exact hclosed a d (ih (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpath⟩)) had

end State

end
end ChenLihWu.Certificate
