module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Finite graphs and equitable colorings

Definitions follow Cheng--Li--Sun--Wang, arXiv:2511.03957v1, Section 1
(proper and equitable coloring), Conjecture 1.1 (the exceptional connected
graphs), and Section 2.1 (maximum degree).  This is the fixed-`k` formulation
of Chen--Lih--Wu, *Equitable Coloring and the Maximum Degree*,
DOI `10.1006/eujc.1994.1047`, Section 1, p. 443, restricted to `k ≥ 3`.

Mathlib's `SimpleGraph` is undirected and loopless, and the `Fintype` binder
makes the vertex set finite.  `Connected` means nonempty and reachable between
every pair of vertices.  A Mathlib `Coloring` is intrinsically proper.
`Fin k` relabels the source's set of `k` colors without requiring each color
to be used.
-/

@[expose] public section

namespace ChenLihWu

/-- Maximum degree as in the source's Section 2.1.  Classical adjacency
decidability supplies the finite calculation and adds no graph hypothesis. -/
noncomputable def maximumDegree {V : Type} [Fintype V]
    (G : SimpleGraph V) : ℕ :=
  letI := Classical.decRel G.Adj
  G.maxDegree

/-- The complete graph `K_(k+1)`, up to graph isomorphism rather than a
particular labeling, as in Conjecture 1.1. -/
def IsCompleteGraph {V : Type} (k : ℕ) (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g SimpleGraph.completeGraph (Fin (k + 1)))

/-- The complete bipartite graph `K_(k,k)` from Conjecture 1.1, up to graph
isomorphism.  It is excluded below only when `k` is odd. -/
def IsCompleteBipartiteGraph {V : Type} (k : ℕ) (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g completeBipartiteGraph (Fin k) (Fin k))

/-- Cardinality of a color class, including zero for an unused color. -/
def colorClassSize {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (coloring : G.Coloring (Fin k)) (color : Fin k) : ℕ :=
  Fintype.card {vertex : V // coloring vertex = color}

/-- Any two color-class sizes differ by at most one (Section 1 of the
source).  The two inequalities express the absolute-difference condition
without truncated natural-number subtraction.  Including equal color indices
adds only the tautological comparison of a class with itself. -/
def IsEquitableColoring {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (coloring : G.Coloring (Fin k)) : Prop :=
  ∀ first second : Fin k,
    colorClassSize coloring first ≤ colorClassSize coloring second + 1 ∧
      colorClassSize coloring second ≤ colorClassSize coloring first + 1

/-- A proper coloring from a set of `k` colors with equitable class sizes.
Surjectivity is not required; empty color classes are included in all pairwise
comparisons, matching the source's coloring-from-a-set convention. -/
def HasEquitableColoring {V : Type} [Fintype V]
    (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ coloring : G.Coloring (Fin k), IsEquitableColoring coloring

/-- The complete `k ≥ 3` Chen--Lih--Wu conjecture.  Natural numbers at least
three represent exactly the source's integer range.  There is no graph-order
bound, divisibility assumption, or bipartite exclusion for even `k`.
The odd-cycle exception in the original 1994 formulation lies outside this
range when the maximum degree equals `k`. -/
def Conjecture : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.Connected →
        maximumDegree G ≤ k →
          ¬ IsCompleteGraph k G →
            (Odd k → ¬ IsCompleteBipartiteGraph k G) →
              HasEquitableColoring k G

end ChenLihWu
