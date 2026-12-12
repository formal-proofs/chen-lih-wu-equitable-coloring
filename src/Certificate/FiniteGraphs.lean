module

public import Comparator
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open scoped BigOperators

/-- A finite graph, retaining the vertex type rather than imposing a labeling. -/
structure FiniteGraph where
  Vertex : Type
  vertices : Fintype Vertex
  graph : SimpleGraph Vertex

attribute [instance] FiniteGraph.vertices

namespace FiniteGraph

def order (F : FiniteGraph) : ℕ := Fintype.card F.Vertex

noncomputable def edges (F : FiniteGraph) : ℕ := by
  classical
  exact F.graph.edgeFinset.card

def sum (F H : FiniteGraph) : FiniteGraph :=
  ⟨F.Vertex ⊕ H.Vertex, inferInstance, F.graph ⊕g H.graph⟩

def clique (p : ℕ) : FiniteGraph :=
  ⟨Fin p, inferInstance, SimpleGraph.completeGraph (Fin p)⟩

def induced (F : FiniteGraph) (S : Finset F.Vertex) : FiniteGraph :=
  ⟨{v // v ∈ S}, inferInstance, F.graph.induce {v | v ∈ S}⟩

/-- Restricting twice gives the same graph as restricting to the resulting set
of original vertices. The isomorphism forgets the intermediate subtype. -/
def inducedInducedIso (F : FiniteGraph) {J X : Finset F.Vertex} {T : Finset ↥J}
    (hsub : X ⊆ J) (hmem : ∀ v : J, v ∈ T ↔ v.val ∈ X) :
    ((F.induced J).induced T).graph ≃g (F.induced X).graph where
  toEquiv := (Equiv.subtypeEquivRight hmem).trans (Equiv.subtypeSubtypeEquivSubtype (fun hx => hsub hx))
  map_rel_iff' := Iff.rfl

/-- Separate two disjoint vertex sets with no edges between them into a graph sum. -/
def inducedUnionIso (F : FiniteGraph) {X Y Z : Set F.Vertex}
    (hcover : Z = X ∪ Y) (hdis : Disjoint X Y)
    (hn : ∀ x ∈ X, ∀ y ∈ Y, ¬ F.graph.Adj x y) :
    F.graph.induce Z ≃g (F.graph.induce X ⊕g F.graph.induce Y) := by
  subst Z
  refine (show (F.graph.induce X ⊕g F.graph.induce Y) ≃g F.graph.induce (X ∪ Y) from
    { toEquiv := (Equiv.Set.union hdis).symm, map_rel_iff' := ?_ }).symm
  rintro (u | u) (v | v)
  · rfl
  · exact iff_of_false (hn u u.property v v.property) Bool.false_ne_true
  · exact iff_of_false (fun h => hn v v.property u u.property h.symm) Bool.false_ne_true
  · rfl

def Equitable (F : FiniteGraph) (k : ℕ) : Prop := HasEquitableColoring k F.graph

end FiniteGraph

/-- The hereditary disjoint-union closure of the connected admissible inputs.
This constructive presentation avoids quotienting graphs by their components.
The clique generator is restricted to fewer than `k` vertices. -/
inductive Admissible (k : ℕ) : FiniteGraph → Prop
  | connected (F : FiniteGraph) (hc : F.graph.Connected)
      (hd : maximumDegree F.graph ≤ k)
      (hK : ¬ IsCompleteGraph k F.graph)
      (hB : Odd k → ¬ IsCompleteBipartiteGraph k F.graph) : Admissible k F
  | clique (p : ℕ) (hp : p < k) : Admissible k (FiniteGraph.clique p)
  | sum {F H : FiniteGraph} : Admissible k F → Admissible k H →
      Admissible k (F.sum H)
  | induced {F : FiniteGraph} (h : Admissible k F) (S : Finset F.Vertex) :
      Admissible k (F.induced S)

noncomputable def fiber {V : Type} [Fintype V] {α : Type} (f : V → α) (c : α) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun v => f v = c)

theorem mem_fiber {V α : Type} [Fintype V] (f : V → α) (c : α) (v : V) :
    v ∈ fiber f c ↔ f v = c := by
  simp [fiber]

theorem fiber_card {V : Type} [Fintype V] {α : Type} (f : V → α) (c : α) :
    (fiber f c).card = Nat.card {v : V // f v = c} := by
  classical
  rw [Nat.card_eq_fintype_card]
  simpa [fiber] using (Fintype.card_subtype (fun v => f v = c)).symm

theorem FiniteGraph.colorClassSize_eq_fiber {F : FiniteGraph} {p : ℕ}
    (f : F.graph.Coloring (Fin p)) (i : Fin p) : colorClassSize f i = (fiber f i).card := by
  simp only [colorClassSize, fiber_card, Nat.card_eq_fintype_card]

theorem sum_fiber_card {V α : Type} [Fintype V] [Fintype α] (f : V → α) :
    ∑ c : α, (fiber f c).card = Fintype.card V := by
  classical
  simpa [fiber] using
    (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := f) (by simp)).symm

/-- Equitability and a divisible order force every class to have the same size. -/
theorem equal_classes_of_divisible {V : Type} [Fintype V] {G : SimpleGraph V}
    {k s : ℕ} (c : G.Coloring (Fin k)) (hc : IsEquitableColoring c)
    (hn : Fintype.card V = k * s) (i : Fin k) : (fiber c i).card = s := by
  classical
  have hsum : ∑ j : Fin k, (fiber c j).card = k * s := (sum_fiber_card c).trans hn
  have hpair (j l : Fin k) : (fiber c j).card ≤ (fiber c l).card + 1 := by
    simpa only [fiber_card, colorClassSize, ← Nat.card_eq_fintype_card] using (hc j l).1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hj (j : Fin k) : (fiber c j).card ≤ s := by
      have := hpair j i
      omega
    have hs := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin k)))
      (f := fun j => (fiber c j).card) (g := fun _ => s)
      (fun j _ => hj j) ⟨i, Finset.mem_univ _, hlt⟩
    simpa [hsum] using hs
  · have hj (j : Fin k) : s ≤ (fiber c j).card := by
      have := hpair i j
      omega
    have hs := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin k)))
      (f := fun _ => s) (g := fun j => (fiber c j).card)
      (fun j _ => hj j) ⟨i, Finset.mem_univ _, hgt⟩
    simpa [hsum] using hs

/-- Restriction after padding by a clique: each color loses at most one vertex. -/
theorem restrict_clique_padding (F : FiniteGraph) {k p s : ℕ}
    (hn : F.order + p = k * s) (hc : (F.sum (.clique p)).Equitable k) :
    F.Equitable k := by
  classical
  obtain ⟨c, heq⟩ := hc
  let d : F.graph.Coloring (Fin k) := c.sumLeft
  have htotal (i : Fin k) : (fiber c i).card = s :=
    equal_classes_of_divisible c heq (by
      change Fintype.card (F.Vertex ⊕ Fin p) = k * s
      rw [Fintype.card_sum, Fintype.card_fin]
      exact hn) i
  have hsplit (i : Fin k) : (fiber c i).card =
      (fiber d i).card + (fiber c.sumRight i).card := by
    simp only [fiber_card]
    exact (Nat.card_congr (Equiv.subtypeSum (p := fun v => c v = i))).trans
      Nat.card_sum
  have hpad (i : Fin k) : (fiber c.sumRight i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra hxy
    have ha : (SimpleGraph.completeGraph (Fin p)).Adj x y := hxy
    have hn := c.sumRight.valid ha
    have hx' : c.sumRight x = i := by simpa [fiber] using hx
    have hy' : c.sumRight y = i := by simpa [fiber] using hy
    exact hn (hx'.trans hy'.symm)
  refine ⟨d, fun i j => ?_⟩
  have hi := htotal i
  have hj := htotal j
  have hsi := hsplit i
  have hsj := hsplit j
  have hpi := hpad i
  have hpj := hpad j
  change (colorClassSize d i ≤ colorClassSize d j + 1) ∧
    (colorClassSize d j ≤ colorClassSize d i + 1)
  simp only [colorClassSize, ← Nat.card_eq_fintype_card, ← fiber_card]
  omega

def Bad (k s e : ℕ) : Prop :=
  ∃ F : FiniteGraph, Admissible k F ∧ F.order = k * s ∧ F.edges = e ∧
    ¬ F.Equitable k

/-- Padding, including the case of an empty padding clique, is proved locally. -/
theorem bad_divisible {F : FiniteGraph} {k : ℕ} (hk : 0 < k)
    (ha : Admissible k F) (hb : ¬ F.Equitable k) : ∃ s e, Bad k s e := by
  let p := (k - F.order % k) % k
  have hp : p < k := Nat.mod_lt _ hk
  have hn : k ∣ F.order + p := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod]
    have hm := Nat.mod_lt F.order hk
    by_cases hz : F.order % k = 0
    · simp [p, hz]
    · have hp' : k - F.order % k < k := by omega
      simp only [p, Nat.mod_eq_of_lt hp']
      rw [Nat.add_sub_of_le (Nat.le_of_lt hm), Nat.mod_self]
  obtain ⟨s, hs⟩ := hn
  let H := F.sum (.clique p)
  refine ⟨s, H.edges, H, Admissible.sum ha (Admissible.clique p hp), ?_, rfl, ?_⟩
  · simpa only [← Nat.card_eq_fintype_card, H, FiniteGraph.order, FiniteGraph.sum,
      FiniteGraph.clique, Nat.card_sum, Nat.card_fin] using hs
  · intro hc
    exact hb (restrict_clique_padding F hs hc)

/-- Lexicographic minimality is over palette, divisible order, then edges. -/
structure Minimal (k s : ℕ) (F : FiniteGraph) : Prop where
  palette_ge : 3 ≤ k
  admissible : Admissible k F
  order_eq : F.order = k * s
  bad : ¬ F.Equitable k
  palette_min : ∀ j, 3 ≤ j → j < k → ∀ t e, ¬ Bad j t e
  order_min : ∀ t, t < s → ∀ e, ¬ Bad k t e
  edges_min : ∀ e, e < F.edges → ¬ Bad k s e

theorem minimal_exists (hex : ∃ k s e, 3 ≤ k ∧ Bad k s e) :
    ∃ (k s : ℕ) (F : FiniteGraph), Minimal k s F := by
  classical
  have hk : ∃ k, 3 ≤ k ∧ ∃ s e, Bad k s e := by
    obtain ⟨k,s,e,hk,h⟩ := hex
    exact ⟨k,hk,s,e,h⟩
  let k := Nat.find hk
  obtain ⟨hk3, hs⟩ := Nat.find_spec hk
  let s := Nat.find hs
  have he := Nat.find_spec hs
  let e := Nat.find he
  obtain ⟨F,ha,hn,hed,hb⟩ := Nat.find_spec he
  refine ⟨k,s,F,hk3,ha,hn,hb,?_,?_,?_⟩
  · intro j hj hjk t f h
    exact Nat.find_min hk hjk ⟨hj,t,f,h⟩
  · intro t hts f h
    exact Nat.find_min hs hts ⟨f,h⟩
  · intro f hfe h
    exact Nat.find_min he (by simpa [hed] using hfe) h

end
end ChenLihWu.Certificate
