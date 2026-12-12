module

public import Certificate.TerminalHigh

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open scoped BigOperators

/-- The first neighbor on a simple path from an owner to its root. In a
tree this is the usual parent; the definition retains the actual path. -/
def ParentAt {V : Type} (G : SimpleGraph V) (root owner parent : V) : Prop :=
  ∃ h : G.Adj owner parent, ∃ p : G.Walk parent root, (SimpleGraph.Walk.cons h p).IsPath

theorem ParentAt.adj {V : Type} {G : SimpleGraph V} {r u p : V}
    (h : ParentAt G r u p) : G.Adj u p := h.choose

/-- A path between distinct residual roots passes an owner with different
parents toward those roots. Only connectivity and bipartiteness are needed. -/
theorem distinct_roots_parents {V : Type} {G : SimpleGraph V} {U B : Set V}
    (hconn : G.Connected) (hbi : G.IsBipartiteWith U B)
    (r₁ r₂ : V) (hr₁ : r₁ ∈ B) (hr₂ : r₂ ∈ B) (hne : r₁ ≠ r₂) :
    ∃ u ∈ U, ∃ p q, ParentAt G r₁ u p ∧ ParentAt G r₂ u q ∧ p ≠ q := by
  obtain ⟨path,hpath⟩ := hconn.exists_isPath r₁ r₂
  cases path with
  | nil => exact (hne rfl).elim
  | @cons _ u _ h tail =>
    have hu : u ∈ U := hbi.symm.mem_of_mem_adj hr₁ h
    cases tail with
    | nil => exact (Set.disjoint_left.mp hbi.disjoint hu hr₂).elim
    | @cons _ q _ hq rest =>
      have havoid : r₁ ∉ (SimpleGraph.Walk.cons hq rest).support :=
        (SimpleGraph.Walk.cons_isPath_iff h _).mp hpath |>.2
      have hqp : q ≠ r₁ := by
        intro he
        have hmem : q ∈ (SimpleGraph.Walk.cons hq rest).support :=
          List.mem_cons_of_mem _ rest.start_mem_support
        exact havoid (he ▸ hmem)
      refine ⟨u,hu,r₁,q,?_,⟨hq,rest,hpath.of_cons⟩,hqp.symm⟩
      refine ⟨h.symm,SimpleGraph.Walk.nil,?_⟩
      exact SimpleGraph.Walk.IsPath.nil.cons (by simpa using h.ne.symm)

namespace State

variable {F : FiniteGraph} {k s : ℕ}

/-- The two neighborhood consequences of manuscript Lemma 4.1(ii) needed
for Corollary 4.3: few full-degree residual neighbors, and uniqueness of a
`b`-clique on any `b+1` residual neighbors. -/
def ResidualNeighborhoodCliques (S : State F k s) : Prop :=
  ∀ u ∈ S.φ.A,
    ((neighbors F S.φ.B u).filter (fun y => (neighbors F S.φ.B y).card = S.φ.b)).card ≤
        S.φ.b - 1 ∧
    ∀ X ⊆ neighbors F S.φ.B u, X.card = S.φ.b + 1 →
      ∀ Q ⊆ X, Q.card = S.φ.b → Clique F Q →
        ∀ R ⊆ X, R.card = S.φ.b → Clique F R → Q = R

end State

namespace ExchangeTree

variable {F : FiniteGraph} {k s : ℕ} {S : State F k s}

def RootedCliques (T : ExchangeTree S) (r : T.component) : Prop :=
  ∀ u p : T.component, u.val ∈ T.U → ParentAt T.component.toSimpleGraph r u p →
    Clique F ((neighbors F S.φ.B u.val).erase p.val)

theorem owners_disjoint (T : ExchangeTree S) : Disjoint T.U S.φ.B := by
  apply Finset.disjoint_left.mpr
  intro u hu hb
  exact (Finset.mem_sdiff.mp hb).2 (T.accessible hu)

theorem residual_of_owner_adj {T : ExchangeTree S} {v w : T.component}
    (hv : v.val ∈ T.U) (ha : T.component.toSimpleGraph.Adj v w) : w.val ∈ S.φ.B :=
  (F.graph.between_isBipartiteWith (Finset.disjoint_coe.mpr T.owners_disjoint)).mem_of_mem_adj hv ha

theorem owner_of_residual_adj {T : ExchangeTree S} {v w : T.component}
    (hv : v.val ∈ S.φ.B) (ha : T.component.toSimpleGraph.Adj v w) : w.val ∈ T.U :=
  (F.graph.between_isBipartiteWith (Finset.disjoint_coe.mpr T.owners_disjoint)).symm.mem_of_mem_adj hv ha

theorem parent_neighbor (T : ExchangeTree S) {r u p : T.component}
    (hu : u.val ∈ T.U) (hparent : ParentAt T.component.toSimpleGraph r u p) :
    p.val ∈ neighbors F S.φ.B u.val :=
  Finset.mem_filter.mpr ⟨residual_of_owner_adj hu hparent.adj, hparent.adj.1⟩

/-- Two rooted child-clique structures cannot have different residual
roots when each owner neighborhood contains at most one `b`-clique. -/
theorem root_unique (T : ExchangeTree S) (hstructure : S.ResidualNeighborhoodCliques)
    (r₁ r₂ : T.component) (hr₁ : r₁.val ∈ S.φ.B) (hr₂ : r₂.val ∈ S.φ.B)
    (h₁ : T.RootedCliques r₁) (h₂ : T.RootedCliques r₂) : r₁ = r₂ := by
  by_contra hne
  have hbi := component_bipartite T.U S.φ.B T.owners_disjoint T.component
  obtain ⟨u,hu,p,q,hp,hq,hpq⟩ := distinct_roots_parents T.component.connected_toSimpleGraph hbi
    r₁ r₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr₁⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr₂⟩) hne
  have huU : u.val ∈ T.U := (Finset.mem_filter.mp hu).2
  have hpN := T.parent_neighbor huU hp
  have hqN := T.parent_neighbor huU hq
  have hcard := T.saturated u.val huU u.property
  have hpCard : ((neighbors F S.φ.B u.val).erase p.val).card = S.φ.b := by
    rw [Finset.card_erase_of_mem hpN,hcard]
    omega
  have hqCard : ((neighbors F S.φ.B u.val).erase q.val).card = S.φ.b := by
    rw [Finset.card_erase_of_mem hqN,hcard]
    omega
  have he := (hstructure u.val (T.accessible huU)).2 (neighbors F S.φ.B u.val)
    (Finset.Subset.refl _) hcard _ (Finset.erase_subset _ _) hpCard (h₁ u p huU hp)
    _ (Finset.erase_subset _ _) hqCard (h₂ u q huU hq)
  apply hpq
  apply Subtype.ext
  by_contra hpq'
  have hpqmem : p.val ∈ (neighbors F S.φ.B u.val).erase q.val :=
    Finset.mem_erase.mpr ⟨hpq',hpN⟩
  have hbad : p.val ∈ (neighbors F S.φ.B u.val).erase p.val := he.symm ▸ hpqmem
  exact (Finset.mem_erase.mp hbad).1 rfl

end ExchangeTree

namespace State

variable {F : FiniteGraph} {k s : ℕ}

/-- Manuscript Lemma 4.2. If a root of residual degree below `b` is the
only possible contact with the small class outside the owners, each owner's
children form a residual clique. -/
def RootedTreeExchange (S : State F k s) : Prop :=
  ∀ (T : ExchangeTree S) (ψ : State F k s), S.SamePartition ψ →
    T.U ⊆ ψ.φ.cls ψ.φ.small →
    ∀ r : T.component, r.val ∈ S.φ.B → (neighbors F S.φ.B r.val).card < S.φ.b →
      (∀ y ∈ S.φ.B, y ∈ T.component.supp →
        ∀ v ∈ ψ.φ.cls ψ.φ.small, v ∉ T.U → F.graph.Adj y v → y = r.val) →
      T.RootedCliques r

/-- Saturation and the full-degree neighbor bound supply two distinct
residual roots of degree below `b` in every nontrivial incidence tree. -/
theorem two_low_roots (hm : Minimal k s F) (S : State F k s)
    (hb : 2 ≤ S.φ.b) (hstructure : S.ResidualNeighborhoodCliques)
    (T : ExchangeTree S) (howner : ∃ u ∈ T.U, u ∈ T.component.supp) :
    ∃ r₁ r₂ : T.component, r₁.val ∈ S.φ.B ∧ r₂.val ∈ S.φ.B ∧
      (neighbors F S.φ.B r₁.val).card < S.φ.b ∧
      (neighbors F S.φ.B r₂.val).card < S.φ.b ∧ r₁ ≠ r₂ := by
  classical
  obtain ⟨u,hu,huT⟩ := howner
  let N := neighbors F S.φ.B u
  let full := N.filter (fun y => (neighbors F S.φ.B y).card = S.φ.b)
  let low := N.filter (fun y => (neighbors F S.φ.B y).card < S.φ.b)
  have hfull : full.card ≤ S.φ.b - 1 := (hstructure u (T.accessible hu)).1
  have hN : N.card = S.φ.b + 1 := T.saturated u hu huT
  have hcomp : N.filter (fun y => ¬ (neighbors F S.φ.B y).card = S.φ.b) = low := by
    ext y
    simp only [low,Finset.mem_filter]
    constructor
    · rintro ⟨hy,hne⟩
      have hle := S.φ.residual_degree hm y (Finset.mem_filter.mp hy).1
      exact ⟨hy,by omega⟩
    · exact fun ⟨hy,hlt⟩ => ⟨hy,by omega⟩
  have hsplit : full.card + low.card = N.card := by
    have h := Finset.card_filter_add_card_filter_not (s := N)
      (fun y => (neighbors F S.φ.B y).card = S.φ.b)
    rw [hcomp] at h
    exact h
  have hlow : 1 < low.card := by omega
  obtain ⟨r₁,hr₁,r₂,hr₂,hne⟩ := Finset.one_lt_card.mp hlow
  have hroot (r : F.Vertex) (hr : r ∈ low) : r ∈ S.φ.B ∧ r ∈ T.component.supp := by
    have hrN := (Finset.mem_filter.mp hr).1
    have hrB := (Finset.mem_filter.mp hrN).1
    have hcut : (F.graph.between (T.U : Set F.Vertex) S.φ.B).Adj u r :=
      ⟨(Finset.mem_filter.mp hrN).2,Or.inl ⟨hu,hrB⟩⟩
    exact ⟨hrB,T.component.mem_supp_of_adj_mem_supp huT hcut⟩
  refine ⟨⟨r₁,(hroot r₁ hr₁).2⟩,⟨r₂,(hroot r₂ hr₂).2⟩,
    (hroot r₁ hr₁).1,(hroot r₂ hr₂).1,
    (Finset.mem_filter.mp hr₁).2,(Finset.mem_filter.mp hr₂).2,?_⟩
  exact fun he => hne (congrArg Subtype.val he)

/-- Corollary 4.3's nonempty-contact conclusion follows from Lemmas 4.1(ii)
and 4.2. The root count and the entire uniqueness argument are proved. -/
theorem tree_contact_of_roots (hm : Minimal k s F) (S : State F k s)
    (hb : 2 ≤ S.φ.b) (hstructure : S.ResidualNeighborhoodCliques)
    (hexchange : S.RootedTreeExchange) : S.TreeContact := by
  classical
  intro T howner ψ hψ hsmall
  by_contra hn
  have hnone : ∀ y ∈ S.φ.B, y ∈ T.component.supp →
      ∀ v ∈ ψ.φ.cls ψ.φ.small, v ∉ T.U → ¬ F.graph.Adj y v := by
    intro y hy hyT v hv hvU ha
    exact hn ⟨y,hy,hyT,v,hv,hvU,ha⟩
  obtain ⟨r₁,r₂,hr₁,hr₂,hd₁,hd₂,hne⟩ := two_low_roots hm S hb hstructure T howner
  have h₁ : T.RootedCliques r₁ := hexchange T ψ hψ hsmall r₁ hr₁ hd₁
    (fun y hy hyT v hv hvU ha => (hnone y hy hyT v hv hvU ha).elim)
  have h₂ : T.RootedCliques r₂ := hexchange T ψ hψ hsmall r₂ hr₂ hd₂
    (fun y hy hyT v hv hvU ha => (hnone y hy hyT v hv hvU ha).elim)
  exact hne (T.root_unique hstructure r₁ r₂ hr₁ hr₂ h₁ h₂)

end State

end
end ChenLihWu.Certificate
