module

public import Certificate.AccessBasics
public import Certificate.TerminalCount

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open scoped BigOperators

namespace Almost

variable {F : FiniteGraph} {k s : ℕ}

/-- The actual set `B_T` of manuscript Section 6.2: degree two into the
class, sufficiently large residual degree, and contact with an accessible
vertex outside the class that misses that class. -/
def exceptional (φ : Almost F k s) (c : Fin k) : Finset F.Vertex :=
  φ.B.filter (fun y => (neighbors F (φ.cls c) y).card = 2 ∧
    φ.b - 1 ≤ (neighbors F φ.B y).card ∧
      ∃ w ∈ φ.A \ φ.cls c, F.graph.Adj y w ∧
        ∀ v ∈ φ.cls c, ¬ F.graph.Adj w v)

theorem exceptional_sub_B (φ : Almost F k s) (c : Fin k) :
    φ.exceptional c ⊆ φ.B := Finset.filter_subset _ _

theorem light_card_add_two (φ : Almost F k s) (c : Fin k) (hc : c ≠ φ.small)
    (htwo : 2 ≤ (φ.nonlight c).card) : (φ.light c).card + 2 ≤ s := by
  have h := φ.light_card_bound c hc htwo
  have hq : ((φ.light c).card : ℚ) + 2 ≤ s := by linarith
  exact_mod_cast hq

end Almost

namespace State

variable {F : FiniteGraph} {k s : ℕ}

/-- The residual side is actually independent when `b=1`. The good
partition property colors the whole residual side with one color. -/
theorem residual_one_independent (hm : Minimal k s F) (S : State F k s)
    (hb : S.φ.b = 1) : Independent F S.φ.B := by
  have hcol : (F.induced S.φ.B).Equitable 1 := by
    rw [← hb]
    exact S.equitable_of_subset_residual hm (Finset.Subset.refl _)
  obtain ⟨col,_⟩ := hcol
  intro x hx y hy ha
  have hne := col.valid (show (F.induced S.φ.B).graph.Adj ⟨x,hx⟩ ⟨y,hy⟩ from ha)
  exact hne (Subsingleton.elim _ _)

end State

/-- The exact numerical contradiction in Lemma 6.9. The exceptional set
is the graph-defined `B_T`, and the matching retains its actual edges. -/
theorem exclude_residual_one {F : FiniteGraph} {k s : ℕ}
    (S : State F k s) (c : Fin k) (hc : c ≠ S.φ.small) (hb : S.φ.b = 1)
    (htwo : 2 ≤ (S.φ.nonlight c).card) (hbad : (S.φ.exceptional c).card ≤ 2)
    (M : NeighborMatching F (S.φ.B \ S.φ.exceptional c) (S.φ.light c)) : False := by
  have hB : S.φ.B.card = s + 1 := by simpa [hb] using S.φ.B_card
  have hsplit := Finset.card_sdiff_add_card_eq_card (S.φ.exceptional_sub_B c)
  rw [hB] at hsplit
  have hmatch := M.card_le
  have hcapacity := S.φ.light_card_add_two c hc htwo
  omega

end
end ChenLihWu.Certificate
