module

public import Certificate.AccessibleFill

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

namespace State

variable {F : FiniteGraph} {k s : ℕ}

/-- Replace `N` in a small accessible class by an independent residual
set `U` larger by one, and join the result to an equitable residual coloring. -/
theorem complete_small_replacement_of_equitable (hm : Minimal k s F) (S ψ : State F k s)
    (hψ : S.SamePartition ψ)
    (U N : Finset F.Vertex) (hUB : U ⊆ S.φ.B)
    (hN : N ⊆ ψ.φ.cls ψ.φ.small) (hcard : U.card = N.card + 1)
    (hI : Independent F U)
    (hmiss : ∀ u ∈ U, ∀ v ∈ ψ.φ.cls ψ.φ.small \ N, ¬ F.graph.Adj u v)
    (hJ : (F.induced ((S.φ.B \ U) ∪ N)).Equitable S.φ.b) : F.Equitable k := by
  have hclasses (v : F.Vertex) : v ∈ S.φ.A ↔ ∃ c ∈ S.φ.accessible, v ∈ ψ.φ.cls c := by
    rw [← hψ.2, ← hψ.1]
    simp [Almost.A, Almost.cls, fiber]
  exact complete_by_replacing_small hm S ψ.φ (hψ.1 ▸ ψ.φ.small_accessible) hclasses
    U N hUB hN hcard hI hmiss hJ

/-- For one residual color, an independent complement supplies its coloring. -/
theorem complete_small_replacement (hm : Minimal k s F) (S ψ : State F k s)
    (hψ : S.SamePartition ψ) (hb : S.φ.b = 1)
    (U N : Finset F.Vertex) (hUB : U ⊆ S.φ.B)
    (hN : N ⊆ ψ.φ.cls ψ.φ.small) (hcard : U.card = N.card + 1)
    (hI : Independent F U)
    (hmiss : ∀ u ∈ U, ∀ v ∈ ψ.φ.cls ψ.φ.small \ N, ¬ F.graph.Adj u v)
    (hJ : Independent F ((S.φ.B \ U) ∪ N)) : F.Equitable k := by
  apply complete_small_replacement_of_equitable hm S ψ hψ U N hUB hN hcard hI hmiss
  rw [hb]
  exact hJ.equitable_one

end State

end
end ChenLihWu.Certificate
