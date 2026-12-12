module

public import Certificate.FiniteGraphs

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open scoped BigOperators

noncomputable def neighbors (F : FiniteGraph) (S : Finset F.Vertex) (v : F.Vertex) :
    Finset F.Vertex := by
  classical
  exact S.filter (F.graph.Adj v)

def Independent (F : FiniteGraph) (S : Finset F.Vertex) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ F.graph.Adj x y

theorem Independent.mono {F : FiniteGraph} {S T : Finset F.Vertex}
    (hT : Independent F T) (hst : S ⊆ T) : Independent F S :=
  fun x hx y hy => hT x (hst hx) y (hst hy)

theorem Independent.union {F : FiniteGraph} {L R : Finset F.Vertex} (hL : Independent F L) (hR : Independent F R)
    (hLR : ∀ v ∈ L, ∀ w ∈ R, ¬ F.graph.Adj v w) : Independent F (L ∪ R) := by
  intro v hv w hw ha
  rcases Finset.mem_union.mp hv with hv | hv <;> rcases Finset.mem_union.mp hw with hw | hw
  · exact hL v hv w hw ha
  · exact hLR v hv w hw ha
  · exact hLR w hw v hv ha.symm
  · exact hR v hv w hw ha

theorem independent_insert {F : FiniteGraph} {S : Finset F.Vertex} {x : F.Vertex}
    (hS : Independent F S) (hx : ∀ v ∈ S, ¬ F.graph.Adj x v) :
    Independent F (insert x S) := by
  intro u hu v hv ha
  rcases Finset.mem_insert.mp hu with hu | hu
  · subst u
    rcases Finset.mem_insert.mp hv with hv | hv
    · exact ha.ne hv.symm
    · exact hx v hv ha
  · rcases Finset.mem_insert.mp hv with hv | hv
    · exact hx u hu (hv ▸ ha.symm)
    · exact hS u hu v hv ha

def Clique (F : FiniteGraph) (S : Finset F.Vertex) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → F.graph.Adj x y

/-- Section 2.1: exactly one uncolored vertex and one small class. -/
structure Almost (F : FiniteGraph) (k s : ℕ) where
  color : F.Vertex → Option (Fin k)
  uncolored : F.Vertex
  small : Fin k
  uncolored_iff : ∀ v, color v = none ↔ v = uncolored
  proper : ∀ x y c, F.graph.Adj x y → color x = some c → color y = some c → False
  sizes : ∀ c, (fiber color (some c)).card = if c = small then s - 1 else s

namespace Almost

variable {F : FiniteGraph} {k s : ℕ}

noncomputable def cls (φ : Almost F k s) (c : Fin k) := fiber φ.color (some c)

theorem cls_independent (φ : Almost F k s) (c : Fin k) : Independent F (φ.cls c) := by
  intro x hx y hy ha
  exact φ.proper x y c ha (by simpa [cls,fiber] using hx) (by simpa [cls,fiber] using hy)

theorem classes_eq_of_mem (φ : Almost F k s) {c d : Fin k} {x : F.Vertex}
    (hc : x ∈ φ.cls c) (hd : x ∈ φ.cls d) : c = d := by
  have h₁ : φ.color x = some c := by simpa [cls,fiber] using hc
  have h₂ : φ.color x = some d := by simpa [cls,fiber] using hd
  exact Option.some.inj (h₁.symm.trans h₂)

def Arc (φ : Almost F k s) (c d : Fin k) : Prop :=
  c ≠ d ∧ ∃ x ∈ φ.cls c, ∀ y ∈ φ.cls d, ¬ F.graph.Adj x y

def Reach (φ : Almost F k s) := Relation.ReflTransGen φ.Arc

noncomputable def accessible (φ : Almost F k s) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun c => φ.Reach c φ.small)

noncomputable def a (φ : Almost F k s) := φ.accessible.card
noncomputable def b (φ : Almost F k s) := k - φ.a

noncomputable def A (φ : Almost F k s) : Finset F.Vertex := by
  classical
  exact Finset.univ.filter (fun v => ∃ c ∈ φ.accessible, φ.color v = some c)

noncomputable def B (φ : Almost F k s) : Finset F.Vertex := by
  classical
  exact Finset.univ \ φ.A

theorem small_accessible (φ : Almost F k s) : φ.small ∈ φ.accessible := by
  classical
  simp only [accessible, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Relation.ReflTransGen.refl

theorem a_add_b (φ : Almost F k s) : φ.a + φ.b = k := by
  have h : φ.a ≤ k := by
    simpa [a] using Finset.card_le_card (Finset.subset_univ φ.accessible)
  dsimp [b]
  omega

/-- The residual cardinality used in Section 7.3 is bookkeeping, not an axiom. -/
theorem B_card (φ : Almost F k s) : φ.B.card = φ.b * s + 1 := by
  classical
  let I := Finset.univ \ φ.accessible
  have hcls : ∀ c ∈ I, (φ.cls c).card = s := by
    intro c hc
    have hc' : c ≠ φ.small := by
      intro he
      have := (Finset.mem_sdiff.mp hc).2
      exact this (he ▸ φ.small_accessible)
    simpa [cls, hc'] using φ.sizes c
  have hdis : (I : Set (Fin k)).PairwiseDisjoint φ.cls := by
    intro c _ d _ hcd
    apply Finset.disjoint_left.mpr
    intro x hxc hxd
    have hc : φ.color x = some c := by simpa [cls, fiber] using hxc
    have hd : φ.color x = some d := by simpa [cls, fiber] using hxd
    exact hcd (Option.some.inj (hc.symm.trans hd))
  have hnone : φ.color φ.uncolored = none := (φ.uncolored_iff _).mpr rfl
  have hnot : φ.uncolored ∉ I.biUnion φ.cls := by
    simp [cls, fiber, hnone]
  have hB : φ.B = insert φ.uncolored (I.biUnion φ.cls) := by
    ext v
    simp only [B, A, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
      true_and, Finset.mem_insert, Finset.mem_biUnion, cls, fiber]
    cases hv : φ.color v with
    | none =>
      have h := (φ.uncolored_iff v).mp hv
      simp [h]
    | some c =>
      have hne : v ≠ φ.uncolored := by
        intro he
        have := he ▸ hv
        simp [hnone] at this
      simp [I, hne]
  rw [hB, Finset.card_insert_of_notMem hnot, Finset.card_biUnion hdis]
  have hi : I.card = φ.b := by
    dsimp [I, b, a]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  rw [Finset.sum_const_nat hcls, hi]

def Terminal (φ : Almost F k s) (c : Fin k) : Prop :=
  c ∈ φ.accessible ∧ c ≠ φ.small ∧
    ∀ d ∈ φ.accessible, d ≠ c →
      Relation.ReflTransGen (fun i j => i ≠ c ∧ j ≠ c ∧ φ.Arc i j) d φ.small

def Extremal (φ : Almost F k s) : Prop :=
  (∀ ψ : Almost F k s, ψ.a ≤ φ.a) ∧
  (∀ ψ : Almost F k s, ψ.a = φ.a → (F.induced φ.A).edges ≤ (F.induced ψ.A).edges) ∧
  (∀ ψ : Almost F k s, ψ.a = φ.a → (F.induced φ.A).edges = (F.induced ψ.A).edges →
    (F.induced φ.B).edges ≤ (F.induced ψ.B).edges)

/-- The extension conclusion of Lemma 3.6 in its explicitly sufficient form. -/
def GoodPartition (φ : Almost F k s) : Prop :=
  ∀ S : Finset F.Vertex,
    (∀ v ∈ S, (neighbors F S v).card ≤ φ.b) →
    (∀ v ∈ S, v ∉ φ.B → (neighbors F S v).card < φ.b) →
    (F.induced S).Equitable φ.b

end Almost

/-- The one-color argument only needs maximal accessibility. With two or
more residual colors, the neighborhood argument uses both edge minima
and at least three accessible colors. -/
structure State (F : FiniteGraph) (k s : ℕ) where
  φ : Almost F k s
  maximal : ∀ ψ : Almost F k s, ψ.a ≤ φ.a
  accessible_ge : 2 ≤ φ.a
  residual_pos : 1 ≤ φ.b
  good : φ.GoodPartition
  remaining_extremal : 2 ≤ φ.b → φ.Extremal ∧ 3 ≤ φ.a

namespace State

variable {F : FiniteGraph} {k s : ℕ}

def ofExtremal (φ : Almost F k s) (h : φ.Extremal) (ha : 3 ≤ φ.a)
    (hb : 1 ≤ φ.b) (hg : φ.GoodPartition) : State F k s :=
  ⟨φ,h.1,(by omega),hb,hg,fun _ => ⟨h,ha⟩⟩

def SamePartition (S T : State F k s) : Prop :=
  T.φ.accessible = S.φ.accessible ∧ T.φ.A = S.φ.A

theorem SamePartition.refl (S : State F k s) : S.SamePartition S := ⟨rfl,rfl⟩

theorem SamePartition.trans {S T U : State F k s}
    (h : S.SamePartition T) (h' : T.SamePartition U) : S.SamePartition U :=
  ⟨h'.1.trans h.1, h'.2.trans h.2⟩

theorem SamePartition.b_eq {S T : State F k s} (h : S.SamePartition T) :
    T.φ.b = S.φ.b := by simp [Almost.b, Almost.a, h.1]

theorem SamePartition.B_eq {S T : State F k s} (h : S.SamePartition T) :
    T.φ.B = S.φ.B := by simp [Almost.B, h.2]

end State

/-- Section 6.1, including actual paths inside the family. -/
structure SingleExit {F : FiniteGraph} {k s : ℕ} (S : State F k s) where
  members : Finset (Fin k)
  exit : Fin k
  nonempty : members.Nonempty
  accessible : members ⊆ S.φ.accessible
  small_notMem : S.φ.small ∉ members
  exit_accessible : exit ∈ S.φ.accessible
  exit_notMem : exit ∉ members
  terminal : ∀ c ∈ members, S.φ.Terminal c
  strong : ∀ c ∈ members, ∀ d ∈ members,
    Relation.ReflTransGen (fun i j => i ∈ members ∧ j ∈ members ∧ S.φ.Arc i j) c d
  has_exit : ∃ c ∈ members, S.φ.Arc c exit
  unique_exit : ∀ c ∈ members, ∀ d ∈ S.φ.accessible,
    d ∉ members → S.φ.Arc c d → d = exit

end
end ChenLihWu.Certificate
