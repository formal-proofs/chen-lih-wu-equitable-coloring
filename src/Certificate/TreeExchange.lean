module

public import Certificate.TreeSelection
public import Certificate.SmallReplacement

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

namespace ExchangeTree.Subtree

variable {F : FiniteGraph} {k s : ℕ} {S : State F k s} {T : ExchangeTree S} {r : T.component}
variable (D : Subtree T r)

def removed : Finset F.Vertex := D.owners.image Subtype.val

def added : Finset F.Vertex := D.residuals.image Subtype.val

theorem removed_sub : D.removed ⊆ T.U := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  exact (D.mem_owners.mp hv).2

theorem added_sub : D.added ⊆ S.φ.B := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  exact (D.mem_residuals.mp hv).2

theorem added_card : D.added.card = D.removed.card + 1 := by
  rw [added,removed,Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_image_of_injective _ Subtype.val_injective,D.residuals_card]

theorem added_ne_root {z : F.Vertex} (hz : z ∈ D.added) : z ≠ r.val := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
  intro he
  have hd := D.selected_gt (D.mem_residuals.mp hv).1 (D.residual_ne_start hv)
  have hzero : T.depth r r = 0 := SimpleGraph.dist_self
  rw [show v = r from Subtype.ext he,hzero] at hd
  omega

theorem added_owner_neighbor {z x : F.Vertex} (hz : z ∈ D.added)
    (hx : x ∈ T.U) (ha : F.graph.Adj z x) : x ∈ D.removed := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
  have hvB := (D.mem_residuals.mp hv).2
  have hcut : (F.graph.between (T.U : Set F.Vertex) S.φ.B).Adj v.val x :=
    ⟨ha,Or.inr ⟨hvB,hx⟩⟩
  let w : T.component := ⟨x,T.component.mem_supp_of_adj_mem_supp v.property hcut⟩
  exact Finset.mem_image.mpr ⟨w,D.owner_neighbor_selected hv hx hcut,rfl⟩

theorem added_independent
    (hpair : ¬ F.graph.Adj (D.pick D.start).val D.extra.val)
    (hfree : ∀ v ∈ D.owners, v ≠ D.start →
      neighbors F S.φ.B (D.pick v).val ⊆ T.children r v) : Independent F D.added := by
  have hstart (x y : T.component) (hx : x ∈ D.residuals) (hy : y ∈ D.residuals)
      (hsx : T.parent r x = D.start) (hsy : T.parent r y = D.start) :
      ¬ F.graph.Adj x.val y.val := by
    rcases D.at_start_options hx hsx with rfl | rfl <;>
      rcases D.at_start_options hy hsy with he | he <;> rw [he]
    · exact F.graph.irrefl
    · exact hpair
    · exact fun h => hpair h.symm
    · exact F.graph.irrefl
  have hdeep (x y : T.component) (hx : x ∈ D.residuals) (hy : y ∈ D.residuals)
      (hxne : T.parent r x ≠ D.start) (ha : F.graph.Adj x.val y.val) : False := by
    obtain ⟨hp,hs⟩ := D.residual_parent hx
    have hxpick := (hs.2.2 (D.mem_owners.mp hp).2).resolve_right (fun h => hxne h.1)
    have hyc := hfree _ hp hxne (show y.val ∈ neighbors F S.φ.B (D.pick (T.parent r x)).val from
      hxpick ▸ Finset.mem_filter.mpr ⟨(D.mem_residuals.mp hy).2,ha⟩)
    obtain ⟨w,hw,_,hwp⟩ := T.child_position (D.mem_owners.mp hp).2 hyc
    have hpy : T.parent r y = T.parent r x := (Subtype.ext hw : w = y) ▸ hwp
    exact hxne (D.same_parent_of_siblings hx hy (fun he => ha.ne (congrArg Subtype.val he)) hpy.symm)
  intro x hx y hy ha
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
  by_cases hvs : T.parent r v = D.start
  · by_cases hws : T.parent r w = D.start
    · exact hstart v w hv hw hvs hws ha
    · exact hdeep w v hw hv hws ha.symm
  · exact hdeep v w hv hw hvs ha

theorem removed_loses_two {x : F.Vertex} (hx : x ∈ D.removed) :
    2 ≤ (neighbors F D.added x).card := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  have hvpick : (D.pick v).val ∈ neighbors F D.added v.val :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,D.pick_mem hv,rfl⟩,(D.picked hv).1.1⟩
  apply Nat.succ_le_of_lt
  apply Finset.one_lt_card.mpr
  by_cases he : v = D.start
  · subst v
    exact ⟨D.extra.val,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,D.extra_mem,rfl⟩,
      D.extra_adj.1⟩,_,hvpick,fun h => D.extra_ne (Subtype.ext h)⟩
  · obtain ⟨hp,hs⟩ := D.selected_parent (D.mem_owners.mp hv).1 he
    have hpB := residual_of_owner_adj (D.mem_owners.mp hv).2 hs.1.symm
    have hpR := D.mem_residuals.mpr ⟨hp,hpB⟩
    have hne : (T.parent r v).val ≠ (D.pick v).val := by
      intro he'
      have h₁ := child_depth hs.1 hs.2.1
      have h₂ := child_depth (D.picked hv).1 (D.picked hv).2
      rw [show T.parent r v = D.pick v from Subtype.ext he'] at h₁
      omega
    exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,hpR,rfl⟩,hs.1.symm.1⟩,
      _,hvpick,hne⟩

private theorem position_residual_of_removed_neighbor {z x : F.Vertex} (hz : z ∈ S.φ.B)
    (hx : x ∈ D.removed) (ha : F.graph.Adj z x) : ∃ v w : T.component,
    v.val = z ∧ w.val = x ∧ w ∈ D.owners ∧ T.component.toSimpleGraph.Adj v w := by
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
  have hcut : (F.graph.between (T.U : Set F.Vertex) S.φ.B).Adj w.val z :=
    ⟨ha.symm,Or.inl ⟨(D.mem_owners.mp hw).2,hz⟩⟩
  exact ⟨⟨z,T.component.mem_supp_of_adj_mem_supp w.property hcut⟩,w,rfl,rfl,hw,hcut.symm⟩

theorem unselected_gains_at_most_one {z : F.Vertex} (hz : z ∈ S.φ.B) (hn : z ∉ D.added) :
    (neighbors F D.removed z).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨v,w,rfl,rfl,hw,hvw⟩ := D.position_residual_of_removed_neighbor hz
    (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  obtain ⟨v',w',hv',rfl,hw',hv'w'⟩ := D.position_residual_of_removed_neighbor hz
    (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
  have h : v' = v := Subtype.ext hv'
  subst v'
  have hv : v ∉ D.residuals := fun hv => hn (Finset.mem_image.mpr ⟨v,hv,rfl⟩)
  exact congrArg Subtype.val (D.unselected_neighbor_unique hv hz hw hw' hvw hv'w')

/-- A residual vertex at degree `b` that gains an owner must lose a
residual neighbor. Degree `b` gives a clique of accessible neighbors, so
such a vertex has at most one owner in the whole tree. -/
theorem full_unselected_loses_neighbor (hm : Minimal k s F)
    (hstructure : S.AccessibleNeighborhoodCliques) (hr : (neighbors F S.φ.B r.val).card < S.φ.b)
    (hstart : ∀ z ∈ T.children r D.start, (neighbors F S.φ.B z).card = S.φ.b →
      z ≠ (D.pick D.start).val → F.graph.Adj z (D.pick D.start).val)
    (hdeep : ∀ v ∈ D.owners, v ≠ D.start → Clique F (T.children r v))
    {z : F.Vertex} (hz : z ∈ S.φ.B) (hn : z ∉ D.added)
    (hfull : (neighbors F S.φ.B z).card = S.φ.b)
    (hgain : (neighbors F D.removed z).Nonempty) : (neighbors F D.added z).Nonempty := by
  obtain ⟨x,hx⟩ := hgain
  obtain ⟨v,w,rfl,rfl,hw,hvw⟩ := D.position_residual_of_removed_neighbor hz
    (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  have hvne : v ≠ r := by intro he; subst v; omega
  have huw := (D.mem_owners.mp hw).2
  have hvdeg := S.φ.saturated_accessible_card hm v.val hz hfull
  have hclique := (hstructure v.val hz hvdeg).1
  have hvpar := treeParent_spec T.tree hvne
  have hvparU := owner_of_residual_adj hz hvpar.adj
  have hpar : T.parent r v = w := by
    apply Subtype.ext
    by_contra he
    have hx := Finset.mem_filter.mpr ⟨T.accessible hvparU,hvpar.adj.1⟩
    have hy := Finset.mem_filter.mpr ⟨T.accessible huw,hvw.1⟩
    exact T.independent _ hvparU _ huw (hclique _ hx _ hy he)
  have hvchild : v.val ∈ T.children r w := T.child_membership huw hvw.symm hpar
  have hneq : v.val ≠ (D.pick w).val := fun he =>
    hn (Finset.mem_image.mpr ⟨_,D.pick_mem hw,he.symm⟩)
  refine ⟨(D.pick w).val,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,D.pick_mem hw,rfl⟩,?_⟩⟩
  by_cases he : w = D.start
  · rw [he] at hvchild hneq ⊢
    exact hstart v.val hvchild hfull hneq
  · exact hdeep w hw he v.val hvchild _ (T.child_membership huw (D.picked hw).1
      (D.picked hw).2) hneq

end ExchangeTree.Subtree

namespace State

variable {F : FiniteGraph} {k s : ℕ} {S : State F k s}

/-- The selected subtree replaces its owners by one extra residual vertex.
All complement degrees are bounded using the neighbors lost in the exchange. -/
private theorem finish_tree_exchange (hm : Minimal k s F) (ψ : State F k s)
    (hψ : S.SamePartition ψ) (T : ExchangeTree S) (hsmall : T.U ⊆ ψ.φ.cls ψ.φ.small)
    {r : T.component} (D : T.Subtree r) (hr : (neighbors F S.φ.B r.val).card < S.φ.b)
    (hcontact : ∀ y ∈ S.φ.B, y ∈ T.component.supp →
      ∀ v ∈ ψ.φ.cls ψ.φ.small, v ∉ T.U → F.graph.Adj y v → y = r.val)
    (hstructure : S.AccessibleNeighborhoodCliques)
    (hind : Independent F D.added)
    (hstart : ∀ z ∈ T.children r D.start, (neighbors F S.φ.B z).card = S.φ.b →
      z ≠ (D.pick D.start).val → F.graph.Adj z (D.pick D.start).val)
    (hdeep : ∀ v ∈ D.owners, v ≠ D.start → Clique F (T.children r v)) : False := by
  let J := (S.φ.B \ D.added) ∪ D.removed
  have hdis : Disjoint S.φ.B D.removed := T.owners_disjoint.symm.mono_right D.removed_sub
  have hcount (x : F.Vertex) : (neighbors F J x).card + (neighbors F D.added x).card =
      (neighbors F S.φ.B x).card + (neighbors F D.removed x).card := by
    rw [show J = _ from rfl, count_neighbors_union (hdis.mono_left Finset.sdiff_subset),
      count_neighbors_sdiff D.added_sub x]
    omega
  have howner (x : F.Vertex) (hx : x ∈ D.removed) : (neighbors F J x).card < S.φ.b := by
    have hno : neighbors F D.removed x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact T.independent _ (D.removed_sub hx) _ (D.removed_sub (Finset.mem_filter.mp hv).1)
        (Finset.mem_filter.mp hv).2
    have hlost := D.removed_loses_two hx
    have hdeg := T.degree_bound x (D.removed_sub hx)
    have hc := hcount x
    rw [hno,Finset.card_empty,add_zero] at hc
    omega
  have hres (z : F.Vertex) (hz : z ∈ S.φ.B \ D.added) : (neighbors F J z).card ≤ S.φ.b := by
    obtain ⟨hzB,hn⟩ := Finset.mem_sdiff.mp hz
    have hg := D.unselected_gains_at_most_one hzB hn
    have hd := S.φ.residual_degree hm z hzB
    have hc := hcount z
    by_cases hf : (neighbors F S.φ.B z).card = S.φ.b
    · by_cases hgain : (neighbors F D.removed z).Nonempty
      · have hl := Finset.card_pos.mpr (D.full_unselected_loses_neighbor hm hstructure hr
          hstart hdeep hzB hn hf hgain)
        omega
      · have hzero := Finset.not_nonempty_iff_eq_empty.mp hgain
        rw [hzero,Finset.card_empty,add_zero] at hc
        omega
    · omega
  have hcolor : (F.induced J).Equitable S.φ.b := S.good J (by
    intro x hx
    rcases Finset.mem_union.mp hx with he | he
    · exact hres x he
    · exact (howner x he).le) (by
    intro x hx hn
    exact howner x ((Finset.mem_union.mp hx).resolve_left (fun h => hn (Finset.mem_sdiff.mp h).1)))
  apply hm.bad
  apply complete_small_replacement_of_equitable hm S ψ hψ D.added D.removed D.added_sub
    (D.removed_sub.trans hsmall) D.added_card hind ?_ hcolor
  intro y hy v hv ha
  obtain ⟨hvs,hn⟩ := Finset.mem_sdiff.mp hv
  by_cases hvU : v ∈ T.U
  · exact hn (D.added_owner_neighbor hy hvU ha)
  · obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hy
    exact D.added_ne_root hy (hcontact y (D.added_sub hy) (he ▸ w.property) v hvs hvU ha)

/-- Lemma 4.2. Start the exchange at an owner of maximum depth whose children
do not form a clique, and choose a boundary-free child at each later owner. -/
theorem rooted_tree_exchange (hm : Minimal k s F) (S : State F k s) (hb : 2 ≤ S.φ.b)
    (hstructure : S.AccessibleNeighborhoodCliques) (hattach : F.CliqueAttachment k) :
    S.RootedTreeExchange := by
  classical
  intro T ψ hψ hsmall r hr hrd hcontact u parent hu hparent
  rw [← treeParent_eq T.tree hparent]
  change Clique F (T.children r u)
  by_contra hbad
  let bad := Finset.univ.filter (fun v : T.component => v.val ∈ T.U ∧ ¬ Clique F (T.children r v))
  have hne : bad.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,hbad⟩⟩
  obtain ⟨o,ho,hmax⟩ := Finset.exists_max_image bad (T.depth r) hne
  obtain ⟨hoU,hoBad⟩ := (Finset.mem_filter.mp ho).2
  have hdeep (v : T.component) (hv : v.val ∈ T.U) (hd : T.depth r o < T.depth r v) :
      Clique F (T.children r v) := by
    by_contra hn
    exact (not_le_of_gt hd) (hmax v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,hn⟩))
  have hpair : ∃ p ∈ T.children r o, ∃ q ∈ T.children r o, p ≠ q ∧ ¬ F.graph.Adj p q := by
    unfold Clique at hoBad
    push Not at hoBad
    exact hoBad
  have hpq : ∃ p ∈ T.children r o, ∃ q ∈ T.children r o,
      p ≠ q ∧ ¬ F.graph.Adj p q ∧ ∀ z ∈ T.children r o,
        (neighbors F S.φ.B z).card = S.φ.b → z ≠ p → F.graph.Adj z p := by
    by_cases hfull : ∃ p ∈ T.children r o, (neighbors F S.φ.B p).card = S.φ.b ∧
        ∃ q ∈ T.children r o, p ≠ q ∧ ¬ F.graph.Adj p q
    · obtain ⟨p,hp,hpd,q,hq,hne,hno⟩ := hfull
      refine ⟨p,hp,q,hq,hne,hno,?_⟩
      intro z hz hzd hne
      exact State.full_residual_neighbors_clique hm S hstructure o.val (T.accessible hoU)
        z (Finset.mem_filter.mpr ⟨T.children_sub hz,hzd⟩)
        p (Finset.mem_filter.mpr ⟨T.children_sub hp,hpd⟩) hne
    · obtain ⟨p,hp,q,hq,hne,hno⟩ := hpair
      refine ⟨p,hp,q,hq,hne,hno,?_⟩
      intro z hz hzd hne
      by_contra hno'
      exact hfull ⟨z,hz,hzd,p,hp,hne,hno'⟩
  obtain ⟨p,hp,q,hq,hpq,hnot,hstart⟩ := hpq
  obtain ⟨p',rfl,hpa,hpp⟩ := T.child_position hoU hp
  obtain ⟨q',rfl,hqa,hqp⟩ := T.child_position hoU hq
  have hfree (v : {v : T.component // v.val ∈ T.U ∧ T.depth r o < T.depth r v}) :
      ∃ w : T.component, T.component.toSimpleGraph.Adj v.val w ∧ T.parent r w = v.val ∧
        neighbors F S.φ.B w.val ⊆ T.children r v.val := by
    have htwo := State.two_free_in_clique hm S hb hstructure hattach v.val.val
      (T.accessible v.property.1) (T.children r v.val) T.children_sub
      (T.children_card hr v.property.1) (hdeep v.val v.property.1 v.property.2)
    have hpos : 0 < ((T.children r v.val).filter
        (fun w => neighbors F S.φ.B w ⊆ T.children r v.val)).card := by omega
    obtain ⟨w,hw⟩ := Finset.card_pos.mp hpos
    obtain ⟨w',rfl,ha,hpar⟩ := T.child_position v.property.1 (Finset.mem_filter.mp hw).1
    exact ⟨w',ha,hpar,(Finset.mem_filter.mp hw).2⟩
  choose f hf using hfree
  let pick (v : T.component) : T.component :=
    if v = o then p' else if h : v.val ∈ T.U ∧ T.depth r o < T.depth r v then f ⟨v,h⟩ else v
  have hpick : pick o = p' := by simp [pick]
  let D : T.Subtree r := {
    start := o
    start_owner := hoU
    pick := pick
    extra := q'
    extra_adj := hqa
    extra_parent := hqp
    extra_ne := fun he => hpq ((congrArg Subtype.val (he.trans hpick)).symm)
    pick_child := by
      intro v hv ht
      rcases ht with he | hd
      · subst v
        rw [hpick]
        exact ⟨hpa,hpp⟩
      · have hne : v ≠ o := fun he => (lt_irrefl _) (he ▸ hd)
        have hh := hf ⟨v,hv,hd⟩
        simpa only [pick,ite_eq_right hne,dite_eq_left (And.intro hv hd)] using And.intro hh.1 hh.2.1 }
  have hfree' (v : T.component) (hv : v ∈ D.owners) (hn : v ≠ D.start) :
      neighbors F S.φ.B (D.pick v).val ⊆ T.children r v := by
    have hvU := (D.mem_owners.mp hv).2
    have hd := D.selected_gt (D.mem_owners.mp hv).1 hn
    change v ≠ o at hn
    change T.depth r o < T.depth r v at hd
    change neighbors F S.φ.B (pick v).val ⊆ T.children r v
    simpa only [pick,ite_eq_right hn,dite_eq_left (And.intro hvU hd)] using (hf ⟨v,hvU,hd⟩).2.2
  have hpq' : ¬ F.graph.Adj (D.pick D.start).val D.extra.val := by
    change ¬ F.graph.Adj (pick o).val q'.val
    rwa [hpick]
  apply finish_tree_exchange hm ψ hψ T hsmall D hrd hcontact hstructure
    (D.added_independent hpq' hfree') ?_ ?_
  · simpa only [D,hpick] using hstart
  · intro v hv hn
    exact hdeep v (D.mem_owners.mp hv).2 (D.selected_gt (D.mem_owners.mp hv).1 hn)

end State

end
end ChenLihWu.Certificate
