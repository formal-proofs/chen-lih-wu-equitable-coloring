module

public import Certificate.ResidualCliques

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

namespace ParentAt

variable {V : Type} {G : SimpleGraph V} {r v p q : V}

theorem unique (ht : G.IsTree) (hp : ParentAt G r v p) (hq : ParentAt G r v q) : p = q := by
  obtain ⟨hap,wp,hwp⟩ := hp
  obtain ⟨haq,wq,hwq⟩ := hq
  have he := (ht.existsUnique_path v r).unique hwp hwq
  simpa using congrArg SimpleGraph.Walk.snd he

theorem exists_parent (hconn : G.Connected) (hv : v ≠ r) : ∃ p, ParentAt G r v p := by
  obtain ⟨w,hw⟩ := hconn.exists_isPath v r
  cases w with
  | nil => exact (hv rfl).elim
  | @cons _ p _ ha t => exact ⟨p,ha,t,hw⟩

theorem dist_eq_add_one (ht : G.IsTree) (hp : ParentAt G r v p) :
    G.dist r v = G.dist r p + 1 := by
  obtain ⟨ha,w,hw⟩ := hp
  have hlen {x : V} (q : G.Walk x r) (hq : q.IsPath) : q.length = G.dist x r := by
    obtain ⟨q',hq',hl⟩ := ht.connected.exists_path_of_dist x r
    exact (congrArg SimpleGraph.Walk.length ((ht.existsUnique_path x r).unique hq hq')).trans hl
  have h := hlen (.cons ha w) hw
  rw [SimpleGraph.Walk.length_cons,hlen w hw.of_cons] at h
  rw [G.dist_comm (u := r) (v := v),G.dist_comm (u := r) (v := p)]
  exact h.symm

theorem of_dist_eq_add_one (ht : G.IsTree) (ha : G.Adj v p)
    (hd : G.dist r v = G.dist r p + 1) : ParentAt G r v p := by
  obtain ⟨w,_,hl⟩ := ht.connected.exists_path_of_dist p r
  refine ⟨ha,w,(SimpleGraph.Walk.cons ha w).isPath_of_length_eq_dist ?_⟩
  rw [SimpleGraph.Walk.length_cons,hl,G.dist_comm (u := p) (v := r),
    G.dist_comm (u := v) (v := r),hd]

end ParentAt

/-- The unique predecessor toward the root, with the root mapped to itself. -/
def treeParent {V : Type} {G : SimpleGraph V} (ht : G.IsTree) (r v : V) : V :=
  if h : v = r then r else (ParentAt.exists_parent ht.connected h).choose

theorem treeParent_root {V : Type} {G : SimpleGraph V} (ht : G.IsTree) (r : V) :
    treeParent ht r r = r := by simp [treeParent]

theorem treeParent_spec {V : Type} {G : SimpleGraph V} (ht : G.IsTree) {r v : V} (h : v ≠ r) :
    ParentAt G r v (treeParent ht r v) := by
  simpa only [treeParent,dite_eq_right h] using (ParentAt.exists_parent ht.connected h).choose_spec

theorem treeParent_eq {V : Type} {G : SimpleGraph V} (ht : G.IsTree) {r v w : V}
    (h : ParentAt G r v w) : treeParent ht r v = w := by
  have hd := h.dist_eq_add_one ht
  have hne : v ≠ r := by intro he; subst v; simp at hd
  exact (treeParent_spec ht hne).unique ht h

theorem treeParent_of_adj {V : Type} {G : SimpleGraph V} (ht : G.IsTree) (r : V)
    {v w : V} (ha : G.Adj v w) : treeParent ht r v = w ∨ treeParent ht r w = v := by
  rcases ht.dist_eq_dist_add_one_of_adj r ha with hd | hd
  · exact Or.inl (treeParent_eq ht (ParentAt.of_dist_eq_add_one ht ha hd))
  · exact Or.inr (treeParent_eq ht (ParentAt.of_dist_eq_add_one ht ha.symm hd))

namespace ExchangeTree

variable {F : FiniteGraph} {k s : ℕ} {S : State F k s} (T : ExchangeTree S)

abbrev parent (r v : T.component) : T.component := treeParent T.tree r v

abbrev depth (r v : T.component) : ℕ := T.component.toSimpleGraph.dist r v

theorem child_depth {T : ExchangeTree S} {r v w : T.component} (ha : T.component.toSimpleGraph.Adj v w)
    (hp : T.parent r w = v) : T.depth r w = T.depth r v + 1 := by
  have hne : w ≠ r := by
    intro h
    subst w
    exact ha.ne (hp.symm.trans (treeParent_root T.tree r))
  have h := (treeParent_spec T.tree hne).dist_eq_add_one T.tree
  exact hp ▸ h

def children (r u : T.component) : Finset F.Vertex :=
  (neighbors F S.φ.B u.val).erase (T.parent r u).val

theorem owner_adj {u y : T.component} (hu : u.val ∈ T.U) (hy : y.val ∈ S.φ.B)
    (h : F.graph.Adj u.val y.val) : T.component.toSimpleGraph.Adj u y :=
  ⟨h,Or.inl ⟨hu,hy⟩⟩

theorem parent_residual {r u : T.component} (hr : r.val ∈ S.φ.B) (hu : u.val ∈ T.U) :
    (T.parent r u).val ∈ neighbors F S.φ.B u.val := by
  have hne : u ≠ r := fun he => Finset.disjoint_left.mp T.owners_disjoint hu (he.symm ▸ hr)
  exact T.parent_neighbor hu (treeParent_spec T.tree hne)

theorem children_card {r u : T.component} (hr : r.val ∈ S.φ.B) (hu : u.val ∈ T.U) :
    (T.children r u).card = S.φ.b := by
  rw [children,Finset.card_erase_of_mem (T.parent_residual hr hu),T.saturated _ hu u.property]
  omega

theorem children_sub {r u : T.component} : T.children r u ⊆ neighbors F S.φ.B u.val :=
  Finset.erase_subset _ _

theorem child_position {r u : T.component} (hu : u.val ∈ T.U) {y : F.Vertex}
    (hy : y ∈ T.children r u) :
    ∃ v : T.component, v.val = y ∧ T.component.toSimpleGraph.Adj u v ∧ T.parent r v = u := by
  obtain ⟨hne,hyN⟩ := Finset.mem_erase.mp hy
  obtain ⟨hyB,ha⟩ := Finset.mem_filter.mp hyN
  have hcut : (F.graph.between (T.U : Set F.Vertex) S.φ.B).Adj u.val y :=
    ⟨ha,Or.inl ⟨hu,hyB⟩⟩
  let v : T.component := ⟨y,T.component.mem_supp_of_adj_mem_supp u.property hcut⟩
  have hadj := T.owner_adj hu (y := v) hyB ha
  rcases treeParent_of_adj T.tree r hadj with he | he
  · exact (hne (congrArg Subtype.val he).symm).elim
  · exact ⟨v,rfl,hadj,he⟩

theorem child_membership {r u v : T.component} (hu : u.val ∈ T.U)
    (ha : T.component.toSimpleGraph.Adj u v) (hp : T.parent r v = u) :
    v.val ∈ T.children r u := by
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨residual_of_owner_adj hu ha, ha.1⟩⟩
  intro he
  have hpar : T.parent r u = v := Subtype.ext he.symm
  have hdown := child_depth ha hp
  have hup := child_depth ha.symm hpar
  omega

end ExchangeTree

end
end ChenLihWu.Certificate
