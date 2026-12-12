module

public import Certificate.RootedIncidence

@[expose] public section

namespace ChenLihWu.Certificate.ExchangeTree

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open Relation

variable {F : FiniteGraph} {k s : ℕ} {S : State F k s} {T : ExchangeTree S}

/-- An oriented subtree starts with two selected children at its first owner,
and selects one child at each subsequent owner. A selected residual vertex
includes all of its owner children. -/
structure Subtree (T : ExchangeTree S) (r : T.component) where
  start : T.component
  start_owner : start.val ∈ T.U
  pick : T.component → T.component
  extra : T.component
  extra_adj : T.component.toSimpleGraph.Adj start extra
  extra_parent : T.parent r extra = start
  extra_ne : extra ≠ pick start
  pick_child : ∀ v : T.component, v.val ∈ T.U → (v = start ∨ T.depth r start < T.depth r v) →
    T.component.toSimpleGraph.Adj v (pick v) ∧ T.parent r (pick v) = v

namespace Subtree

variable {r : T.component} (D : Subtree T r)

def Step (v w : T.component) : Prop :=
  T.component.toSimpleGraph.Adj v w ∧ T.parent r w = v ∧
    (v.val ∈ T.U → w = D.pick v ∨ (v = D.start ∧ w = D.extra))

abbrev Selected (v : T.component) : Prop := ReflTransGen D.Step D.start v

def owners : Finset T.component := Finset.univ.filter (fun v => D.Selected v ∧ v.val ∈ T.U)

def residuals : Finset T.component := Finset.univ.filter
  (fun v => D.Selected v ∧ v.val ∈ S.φ.B)

theorem mem_owners {v : T.component} : v ∈ D.owners ↔ D.Selected v ∧ v.val ∈ T.U := by
  simp [owners]

theorem mem_residuals {v : T.component} :
    v ∈ D.residuals ↔ D.Selected v ∧ v.val ∈ S.φ.B := by simp [residuals]

theorem selected_ge {v : T.component} (hv : D.Selected v) : T.depth r D.start ≤ T.depth r v := by
  induction hv with
  | refl => exact le_rfl
  | tail _ hab ih => exact ih.trans (by have hd := child_depth hab.1 hab.2.1; omega)

theorem selected_parent {v : T.component} (hv : D.Selected v) (hne : v ≠ D.start) :
    D.Selected (T.parent r v) ∧ D.Step (T.parent r v) v := by
  cases hv with
  | refl => exact (hne rfl).elim
  | tail hu hstep => exact hstep.2.1.symm ▸ And.intro hu hstep

theorem selected_gt {v : T.component} (hv : D.Selected v) (hne : v ≠ D.start) :
    T.depth r D.start < T.depth r v := by
  obtain ⟨hp,ha⟩ := D.selected_parent hv hne
  have hle := D.selected_ge hp
  have hd := child_depth ha.1 ha.2.1
  omega

theorem start_mem : D.start ∈ D.owners := D.mem_owners.mpr ⟨.refl,D.start_owner⟩

theorem picked {v : T.component} (hv : v ∈ D.owners) :
    T.component.toSimpleGraph.Adj v (D.pick v) ∧ T.parent r (D.pick v) = v := by
  apply D.pick_child v (D.mem_owners.mp hv).2
  by_cases he : v = D.start
  · exact Or.inl he
  · exact Or.inr (D.selected_gt (D.mem_owners.mp hv).1 he)

theorem pick_mem {v : T.component} (hv : v ∈ D.owners) : D.pick v ∈ D.residuals := by
  obtain ⟨hs,hvU⟩ := D.mem_owners.mp hv
  have h := D.picked hv
  exact D.mem_residuals.mpr ⟨hs.tail ⟨h.1,h.2,fun _ => Or.inl rfl⟩,
    residual_of_owner_adj hvU h.1⟩

theorem extra_mem : D.extra ∈ D.residuals :=
  D.mem_residuals.mpr ⟨.single ⟨D.extra_adj,D.extra_parent,fun _ => Or.inr ⟨rfl,rfl⟩⟩,
    residual_of_owner_adj D.start_owner D.extra_adj⟩

theorem residual_ne_start {v : T.component} (hv : v ∈ D.residuals) : v ≠ D.start := by
  intro he
  exact Finset.disjoint_left.mp T.owners_disjoint D.start_owner (he ▸ (D.mem_residuals.mp hv).2)

theorem residual_parent {v : T.component} (hv : v ∈ D.residuals) :
    T.parent r v ∈ D.owners ∧ D.Step (T.parent r v) v := by
  have h := D.selected_parent (D.mem_residuals.mp hv).1 (D.residual_ne_start hv)
  exact ⟨D.mem_owners.mpr ⟨h.1,owner_of_residual_adj (D.mem_residuals.mp hv).2 h.2.1.symm⟩,h.2⟩

theorem residual_child {v : T.component} (hv : v ∈ D.residuals) :
    v.val ∈ T.children r (T.parent r v) := by
  have h := D.residual_parent hv
  exact T.child_membership (D.mem_owners.mp h.1).2 h.2.1 rfl

theorem same_parent_of_siblings {x y : T.component} (hx : x ∈ D.residuals)
    (hy : y ∈ D.residuals) (hne : x ≠ y) (hpar : T.parent r x = T.parent r y) :
    T.parent r x = D.start := by
  by_contra hn
  have h := D.residual_parent hx
  have h' := D.residual_parent hy
  rcases h.2.2.2 (D.mem_owners.mp h.1).2 with hp | he
  · rcases h'.2.2.2 (D.mem_owners.mp h'.1).2 with hq | he
    · exact hne (hp.trans ((congrArg D.pick hpar).trans hq.symm))
    · exact hn (hpar.trans he.1)
  · exact hn he.1

theorem at_start_options {v : T.component} (hv : v ∈ D.residuals)
    (hp : T.parent r v = D.start) : v = D.pick D.start ∨ v = D.extra := by
  have h := D.residual_parent hv
  rcases h.2.2.2 (D.mem_owners.mp h.1).2 with he | he
  · exact Or.inl (he.trans (congrArg D.pick hp))
  · exact Or.inr he.2

theorem residuals_card : D.residuals.card = D.owners.card + 1 := by
  have hset : D.residuals = insert D.extra (D.owners.image D.pick) := by
    ext v
    constructor
    · intro hv
      obtain ⟨hp,hs⟩ := D.residual_parent hv
      rcases hs.2.2 (D.mem_owners.mp hp).2 with he | he
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hp,he.symm⟩)
      · exact Finset.mem_insert.mpr (Or.inl he.2)
    · intro hv
      rcases Finset.mem_insert.mp hv with he | he
      · exact he.symm ▸ D.extra_mem
      · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp he
        exact D.pick_mem hw
  have hinj : Set.InjOn D.pick D.owners := by
    intro x hx y hy he
    exact (D.picked hx).2.symm.trans ((congrArg (T.parent r) he).trans (D.picked hy).2)
  have hnot : D.extra ∉ D.owners.image D.pick := by
    intro hm
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hm
    have hxs : x = D.start := (D.picked hx).2.symm.trans
      ((congrArg (T.parent r) he).trans D.extra_parent)
    exact D.extra_ne (he.symm.trans (congrArg D.pick hxs))
  rw [hset,Finset.card_insert_of_notMem hnot,Finset.card_image_of_injOn hinj]

theorem owner_neighbor_selected {z v : T.component} (hz : z ∈ D.residuals)
    (hv : v.val ∈ T.U) (ha : T.component.toSimpleGraph.Adj z v) : v ∈ D.owners := by
  have hres := D.mem_residuals.mp hz
  rcases treeParent_of_adj T.tree r ha with hpar | hpar
  · exact hpar ▸ (D.residual_parent hz).1
  · exact D.mem_owners.mpr ⟨hres.1.tail ⟨ha,hpar,fun h =>
      (Finset.disjoint_left.mp T.owners_disjoint h hres.2).elim⟩,hv⟩

theorem removed_neighbor_of_unselected {z v : T.component} (hz : z ∉ D.residuals)
    (hzB : z.val ∈ S.φ.B) (hv : v ∈ D.owners) (ha : T.component.toSimpleGraph.Adj z v) :
    T.parent r z = v ∨ v = D.start := by
  rcases treeParent_of_adj T.tree r ha with hp | hp
  · exact Or.inl hp
  · refine Or.inr ?_
    by_contra hn
    have hs := D.selected_parent (D.mem_owners.mp hv).1 hn
    exact hz (D.mem_residuals.mpr ⟨hp ▸ hs.1,hzB⟩)

/-- An unselected residual vertex has at most one selected owner neighbor.
If it is the parent of a selected owner, that owner must be the start. -/
theorem unselected_neighbor_unique {z v w : T.component} (hz : z ∉ D.residuals)
    (hzB : z.val ∈ S.φ.B) (hv : v ∈ D.owners) (hw : w ∈ D.owners)
    (hav : T.component.toSimpleGraph.Adj z v) (haw : T.component.toSimpleGraph.Adj z w) :
    v = w := by
  have hstart (x : T.component) (hx : x ∈ D.owners) (hxs : x ≠ D.start)
      (ha : T.component.toSimpleGraph.Adj z x) (has : T.component.toSimpleGraph.Adj z D.start) :
      x = D.start := by
    have hp := (D.removed_neighbor_of_unselected hz hzB hx ha).resolve_right hxs
    rcases treeParent_of_adj T.tree r has with he | he
    · exact hp.symm.trans he
    · have hzx := child_depth ha.symm hp
      have hsz := child_depth has he
      have hle := D.selected_ge (D.mem_owners.mp hx).1
      omega
  rcases D.removed_neighbor_of_unselected hz hzB hv hav with hp | rfl <;>
    rcases D.removed_neighbor_of_unselected hz hzB hw haw with hq | rfl
  · exact hp.symm.trans hq
  · by_cases he : v = D.start
    · exact he
    · exact hstart v hv he hav haw
  · by_cases he : w = D.start
    · exact he.symm
    · exact (hstart w hw he haw hav).symm
  · rfl

end Subtree

end
end ChenLihWu.Certificate.ExchangeTree
