module

public import Certificate.OneMatching
public import Certificate.MoveObstruction
public import Certificate.PairRoutes

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open Relation

namespace Directed

variable {α : Type}

/-- Truncate a route so its endpoint is never used as a source. -/
theorem stop_at_target (r : α → α → Prop) {a b : α} (h : ReflTransGen r a b) :
    ReflTransGen (fun i j => i ≠ b ∧ r i j) a b := by
  by_cases he : a = b
  · subst b
    exact .refl
  obtain ⟨d,hd,hprefix,hedge⟩ := last_avoiding_target r h he
  exact (ReflTransGen.mono (fun _ _ h => ⟨h.1,h.2.2⟩) _ _ hprefix).tail ⟨hd,hedge⟩

end Directed

namespace Almost

variable {F : FiniteGraph} {k s : ℕ}

/-- Vertices of one color witnessing an arc to the small color. -/
def smallArcWitnesses (φ : Almost F k s) (c : Fin k) : Finset F.Vertex :=
  (φ.cls c).filter (fun x => ∀ y ∈ φ.cls φ.small, ¬ F.graph.Adj x y)

theorem arc_of_class_subsets {φ ψ : Almost F k s} {i j : Fin k}
    (h : φ.Arc i j) (hi : φ.cls i ⊆ ψ.cls i) (hj : ψ.cls j ⊆ φ.cls j) : ψ.Arc i j := by
  obtain ⟨hne,w,hw,hmiss⟩ := h
  exact ⟨hne,w,hi hw,fun z hz => hmiss z (hj hz)⟩

end Almost

namespace State

variable {F : FiniteGraph} {k s : ℕ}

private theorem transfer_pair_return {S T : State F k s} (h : S.SamePartition T)
    {c : Fin k} (hcls : T.φ.cls c = S.φ.cls c) {x₁ x₂ w : F.Vertex}
    (hret : T.PairReturn c x₁ x₂ w) : S.PairReturn c x₁ x₂ w := by
  obtain ⟨hw,hmiss,V,hV,hs,he⟩ := hret
  rw [h.2,hcls] at hw
  rw [hcls] at hmiss he
  exact ⟨hw,hmiss,V,h.trans hV,hs,he⟩

theorem swap_pair_return {S : State F k s} {c : Fin k} {x₁ x₂ w : F.Vertex}
    (h : S.PairReturn c x₁ x₂ w) : S.PairReturn c x₂ x₁ w := by
  obtain ⟨hw,hmiss,V,hV,hs,he⟩ := h
  exact ⟨hw,hmiss,V,hV,hs,he.trans (congrArg (insert w) Finset.erase_right_comm)⟩

/-- Move one vertex into the current vacancy, bring the return witness
into the punctured class, then use the remaining route for the second
vertex. The route can start at the old vacancy, but cannot enter it. -/
theorem pair_return_along_witness (hmove : MovePreservation (F := F) (k := k) (s := s))
    (S : State F k s) {c j d : Fin k} (hc : c ∈ S.φ.accessible)
    (hcs : c ≠ S.φ.small) (hj : j ≠ c)
    {x₁ x₂ w : F.Vertex} (hx₁ : x₁ ∈ S.φ.cls c) (hx₂ : x₂ ∈ S.φ.cls c) (hne : x₁ ≠ x₂)
    (hm₁ : ∀ y ∈ S.φ.cls S.φ.small, ¬ F.graph.Adj x₁ y)
    (hm₂ : ∀ y ∈ S.φ.cls j, ¬ F.graph.Adj x₂ y)
    (hd : d ≠ c) (hw : w ∈ S.φ.cls d) (hmw : ∀ y ∈ S.φ.cls c, ¬ F.graph.Adj w y)
    (hprefix : ReflTransGen (Directed.Avoid (fun a b => b ≠ S.φ.small ∧ S.φ.Arc a b) c) j d) :
    S.PairReturn c x₁ x₂ w := by
  classical
  have hda : d ∈ S.φ.accessible := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,((Finset.mem_filter.mp hc).2).head ⟨hd,w,hw,hmw⟩⟩
  have hwo : w ∉ S.φ.cls c := fun hwc => hd (S.φ.classes_eq_of_mem hw hwc)
  let T := S.move c x₁ hcs hx₁ hm₁ (hmove S c x₁ hcs hx₁ hm₁)
  have hT : S.SamePartition T := S.move_same c x₁ hcs hx₁ hm₁ _
  have hTc : T.φ.cls c = (S.φ.cls c).erase x₁ := by
    change (S.φ.move c x₁ hcs hx₁ hm₁).cls c = _
    rw [S.φ.move_cls,ite_eq_left rfl]
  have hTw : w ∈ T.φ.cls d := S.φ.cls_sub_move c x₁ hcs hx₁ hm₁ d hd hw
  have hTs : T.φ.small = c := rfl
  have hdT : d ≠ T.φ.small := hd
  have hmTw : ∀ y ∈ T.φ.cls T.φ.small, ¬ F.graph.Adj w y := by
    rw [hTs,hTc]
    exact fun y hy => hmw y (Finset.mem_of_mem_erase hy)
  let U := T.move d w hdT hTw hmTw (hmove T d w hdT hTw hmTw)
  have hU : S.SamePartition U := hT.trans (T.move_same d w hdT hTw hmTw _)
  have hUs : U.φ.small = d := rfl
  have hUc : U.φ.cls c = insert w ((S.φ.cls c).erase x₁) := by
    change (T.φ.move d w hdT hTw hmTw).cls c = _
    rw [T.φ.move_cls,ite_eq_right hd.symm,ite_eq_left hTs.symm,hTc]
  have hsub (a : Fin k) (ha : a ≠ c) (had : a ≠ d) : S.φ.cls a ⊆ U.φ.cls a :=
    (S.φ.cls_sub_move c x₁ hcs hx₁ hm₁ a ha).trans (T.φ.cls_sub_move d w hdT hTw hmTw a had)
  have hsup (a : Fin k) (ha : a ≠ c) (has : a ≠ S.φ.small) : U.φ.cls a ⊆ S.φ.cls a :=
    (T.φ.move_cls_sub d w hdT hTw hmTw a (hTs.symm ▸ ha)).trans
      (S.φ.move_cls_sub c x₁ hcs hx₁ hm₁ a has)
  have hr : ReflTransGen (fun a b => a ∉ ({c} : Finset (Fin k)) ∧ b ∉ ({c} : Finset (Fin k)) ∧
      U.φ.Arc a b) j U.φ.small := by
    rw [hUs]
    apply ReflTransGen.mono _ _ _ (Directed.stop_at_target _ hprefix)
    rintro a b ⟨had,hac,hbc,hbs,hab⟩
    exact ⟨by simpa using hac,by simpa using hbc,
      Almost.arc_of_class_subsets hab (hsub a hac had) (hsup b hbc hbs)⟩
  obtain ⟨V,hV,hVs,hVsub,hVfixed⟩ := U.expose hmove {c} j (by simpa using hj) hr
  have hVc := (hVfixed c (Finset.mem_singleton_self _)).trans hUc
  have hx₂V : x₂ ∈ V.φ.cls c := by
    rw [hVc]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne.symm,hx₂⟩)
  have hcV : c ≠ V.φ.small := fun h => hj (hVs.symm.trans h.symm)
  have hmV : ∀ y ∈ V.φ.cls V.φ.small, ¬ F.graph.Adj x₂ y := by
    intro y hy
    rw [hVs] at hy
    have hyU := hVsub hy
    have hyT := T.φ.move_cls_sub d w hdT hTw hmTw j (hTs.symm ▸ hj) hyU
    change y ∈ (S.φ.move c x₁ hcs hx₁ hm₁).cls j at hyT
    rw [S.φ.move_cls,ite_eq_right hj] at hyT
    split at hyT
    · rcases Finset.mem_insert.mp hyT with hyEq | hyOld
      · exact fun ha => S.φ.cls_independent c x₂ hx₂ x₁ hx₁ (hyEq ▸ ha)
      · exact hm₂ y hyOld
    · exact hm₂ y hyT
  obtain ⟨W,hVW,hWs,hWc,_,_⟩ := V.move_with_classes hmove hcV hx₂V hmV
  refine ⟨Finset.mem_sdiff.mpr ⟨S.φ.cls_sub_A d hda hw,hwo⟩,hmw,W,hU.trans (hV.trans hVW),hWs,?_⟩
  have hw₂ : w ≠ x₂ := fun he => hwo (he.symm ▸ hx₂)
  rw [hWc,hVc,Finset.erase_insert_of_ne hw₂]

/-- In the common-target case, only a route from the exposed small class
back to the terminal color is needed from Lemma 5.4. -/
private theorem pair_return_common_target
    (hmove : MovePreservation (F := F) (k := k) (s := s))
    (S : State F k s) {c j : Fin k} (hc : S.φ.Terminal c)
    (hj : j ∈ S.φ.accessible) (hjc : j ≠ c)
    {x₁ x₂ : F.Vertex} (hx₁ : x₁ ∈ S.φ.cls c) (hx₂ : x₂ ∈ S.φ.cls c) (hne : x₁ ≠ x₂)
    (hm₁ : ∀ y ∈ S.φ.cls j, ¬ F.graph.Adj x₁ y)
    (hm₂ : ∀ y ∈ S.φ.cls j, ¬ F.graph.Adj x₂ y)
    (hreach : ∀ T : State F k s, S.SamePartition T → c ∈ T.φ.accessible →
      c ≠ T.φ.small → 2 ≤ (T.φ.smallArcWitnesses c).card → T.φ.Reach T.φ.small c) :
    ∃ w, S.PairReturn c x₁ x₂ w := by
  have hr : ReflTransGen (fun a b => a ∉ ({c} : Finset (Fin k)) ∧
      b ∉ ({c} : Finset (Fin k)) ∧ S.φ.Arc a b) j S.φ.small :=
    ReflTransGen.mono (fun _ _ h => ⟨by simpa using h.1,by simpa using h.2.1,h.2.2⟩) _ _
      (hc.2.2 j hj hjc)
  obtain ⟨T,hT,hs,hsub,hfixed⟩ := S.expose hmove {c} j (by simpa using hjc) hr
  have hTc := hfixed c (Finset.mem_singleton_self _)
  have hnc : T.φ.small ≠ c := hs.trans_ne hjc
  have hs₁ : ∀ y ∈ T.φ.cls T.φ.small, ¬ F.graph.Adj x₁ y := by
    rw [hs]
    exact fun y hy => hm₁ y (hsub hy)
  have hs₂ : ∀ y ∈ T.φ.cls T.φ.small, ¬ F.graph.Adj x₂ y := by
    rw [hs]
    exact fun y hy => hm₂ y (hsub hy)
  have hx₁T : x₁ ∈ T.φ.cls c := hTc.symm ▸ hx₁
  have hx₂T : x₂ ∈ T.φ.cls c := hTc.symm ▸ hx₂
  have htwo : 2 ≤ (T.φ.smallArcWitnesses c).card := by
    exact Finset.one_lt_card.mpr
      ⟨x₁,Finset.mem_filter.mpr ⟨hx₁T,hs₁⟩,x₂,Finset.mem_filter.mpr ⟨hx₂T,hs₂⟩,hne⟩
  have hcT : c ∈ T.φ.accessible := hT.1.symm ▸ hc.1
  obtain ⟨d,hd,hedge,hpath⟩ :=
    Directed.first_avoiding_source T.φ.Arc (hreach T hT hcT hnc.symm htwo) hnc
  have hr : ReflTransGen (fun a b => b ≠ T.φ.small ∧ T.φ.Arc a b) T.φ.small c :=
    (ReflTransGen.mono (fun _ _ h => ⟨h.2.1,h.2.2⟩) _ _ hpath).head ⟨hd,hedge⟩
  obtain ⟨d,hd,hprefix,hedge⟩ := Directed.last_avoiding_target _ hr hnc
  obtain ⟨_,w,hw,hmw⟩ := hedge.2
  exact ⟨w,transfer_pair_return hT hTc
    (pair_return_along_witness hmove T hcT hnc.symm hnc hx₁T hx₂T hne hs₁ hs₂ hd hw hmw hprefix)⟩

open ChenLihWu.Certificate.Directed in
/-- Execute the disjoint paths of Lemma 6.7 using the specified witness on
the final arc into the terminal color. -/
theorem pair_return_disjoint_witness (hmove : MovePreservation (F := F) (k := k) (s := s))
    (S : State F k s) (R : SingleExit S) {c j₁ j₂ d : Fin k} (hc : c ∈ R.members)
    {x₁ x₂ w : F.Vertex} (hx₁ : x₁ ∈ S.φ.cls c) (hx₂ : x₂ ∈ S.φ.cls c) (hne : x₁ ≠ x₂)
    (hm₁ : ∀ y ∈ S.φ.cls j₁, ¬ F.graph.Adj x₁ y)
    (hm₂ : ∀ y ∈ S.φ.cls j₂, ¬ F.graph.Adj x₂ y)
    (hj₂c : j₂ ≠ c)
    (P Q : Finset (Fin k)) (hPQ : Disjoint P Q) (hP : P ⊆ R.members)
    (hQ : Q ⊆ insert R.exit R.members) (hcP : c ∈ P)
    (hj₁Q : j₁ ∈ Q) (hj₂P : j₂ ∈ P) (hdP : d ∈ P)
    (hdc : d ≠ c) (hw : w ∈ S.φ.cls d) (hmw : ∀ y ∈ S.φ.cls c, ¬ F.graph.Adj w y)
    (hr₁ : ReflTransGen (Inside S.φ.Arc Q) j₁ R.exit)
    (hr₂ : ReflTransGen (Avoid (Inside S.φ.Arc P) c) j₂ d) : S.PairReturn c x₁ x₂ w := by
  obtain ⟨T,hT,hs,hsubAll,hfixed⟩ := R.expose_exit hmove
  have hr₁' : ReflTransGen (fun a b => a ∉ P ∧ b ∉ P ∧ T.φ.Arc a b) j₁ T.φ.small := by
    rw [hs]
    apply ReflTransGen.mono _ _ _ (stop_at_target _ hr₁)
    rintro a b ⟨hae,ha,hb,hab⟩
    have haR := (Finset.mem_insert.mp (hQ ha)).resolve_left hae
    refine ⟨fun h => Finset.disjoint_left.mp hPQ h ha,
      fun h => Finset.disjoint_left.mp hPQ h hb,Almost.arc_of_class_subsets hab ?_ (hsubAll b (hQ hb))⟩
    rw [hfixed a haR]
  have hj₁P : j₁ ∉ P := fun h => Finset.disjoint_left.mp hPQ h hj₁Q
  obtain ⟨U,hU,hus,husub,hufixed⟩ := T.expose hmove P j₁ hj₁P hr₁'
  have hSU := hT.trans hU
  have hfixed' (a : Fin k) (ha : a ∈ P) : U.φ.cls a = S.φ.cls a :=
    (hufixed a ha).trans (hfixed a (hP ha))
  have hUc := hfixed' c hcP
  have hUcs : c ≠ U.φ.small := fun he => hj₁P ((he.trans hus) ▸ hcP)
  have hr₂' : ReflTransGen (Avoid (fun a b => b ≠ U.φ.small ∧ U.φ.Arc a b) c) j₂ d := by
    apply ReflTransGen.mono _ _ _ hr₂
    rintro a b ⟨hac,hbc,ha,hb,hab⟩
    refine ⟨hac,hbc,fun he => hj₁P ((he.trans hus) ▸ hb),Almost.arc_of_class_subsets hab ?_ ?_⟩
    · rw [hfixed' a ha]
    · rw [hfixed' b hb]
  have hm₁' : ∀ y ∈ U.φ.cls U.φ.small, ¬ F.graph.Adj x₁ y := by
    rw [hus]
    exact fun y hy => hm₁ y (hsubAll j₁ (hQ hj₁Q) (husub hy))
  have hm₂' : ∀ y ∈ U.φ.cls j₂, ¬ F.graph.Adj x₂ y := by
    rw [hfixed' j₂ hj₂P]
    exact hm₂
  have hwU : w ∈ U.φ.cls d := (hfixed' d hdP).symm ▸ hw
  have hmwU : ∀ y ∈ U.φ.cls c, ¬ F.graph.Adj w y := hUc.symm ▸ hmw
  exact transfer_pair_return hSU hUc (pair_return_along_witness hmove U
    (hSU.1.symm ▸ R.accessible hc) hUcs hj₂c (hUc.symm ▸ hx₁) (hUc.symm ▸ hx₂)
    hne hm₁' hm₂' hdc hwU hmwU hr₂')

open ChenLihWu.Certificate.Directed in
private theorem pair_return_disjoint (hmove : MovePreservation (F := F) (k := k) (s := s))
    (S : State F k s) (R : SingleExit S) {c j₁ j₂ : Fin k} (hc : c ∈ R.members)
    {x₁ x₂ : F.Vertex} (hx₁ : x₁ ∈ S.φ.cls c) (hx₂ : x₂ ∈ S.φ.cls c) (hne : x₁ ≠ x₂)
    (hm₁ : ∀ y ∈ S.φ.cls j₁, ¬ F.graph.Adj x₁ y)
    (hm₂ : ∀ y ∈ S.φ.cls j₂, ¬ F.graph.Adj x₂ y)
    (hj₂c : j₂ ≠ c)
    (P Q : Finset (Fin k)) (hPQ : Disjoint P Q) (hP : P ⊆ R.members)
    (hQ : Q ⊆ insert R.exit R.members) (hcP : c ∈ P)
    (hj₁Q : j₁ ∈ Q) (hj₂P : j₂ ∈ P)
    (hr₁ : ReflTransGen (Inside S.φ.Arc Q) j₁ R.exit)
    (hr₂ : ReflTransGen (Inside S.φ.Arc P) j₂ c) : ∃ w, S.PairReturn c x₁ x₂ w := by
  obtain ⟨d,hd,hprefix,hedge⟩ := last_avoiding_target _ hr₂ hj₂c
  obtain ⟨_,w,hw,hmw⟩ := hedge.2.2
  exact ⟨w,pair_return_disjoint_witness hmove S R hc hx₁ hx₂ hne hm₁ hm₂ hj₂c
    P Q hPQ hP hQ hcP hj₁Q hj₂P hedge.1 hd hw hmw hr₁ hprefix⟩

/-- The first assertion of Lemma 6.7. The only additional input beyond
single-move preservation is reachability from the exposed small class. -/
theorem pair_returns_of_small_reach (hm : Minimal k s F) (S : State F k s)
    (hmove : MovePreservation (F := F) (k := k) (s := s))
    (R : SingleExit S) (c : Fin k) (hc : c ∈ R.members)
    (hreach : ∀ T : State F k s, S.SamePartition T → c ∈ T.φ.accessible →
      c ≠ T.φ.small → 2 ≤ (T.φ.smallArcWitnesses c).card → T.φ.Reach T.φ.small c) :
    S.PairReturns c := by
  classical
  intro x₁ hn₁ x₂ hn₂ hne
  let misses (x : F.Vertex) (j : Fin k) := j ∈ S.φ.accessible ∧ j ≠ c ∧
    ∀ y ∈ S.φ.cls j, ¬ F.graph.Adj x y
  obtain ⟨hx₁,hm₁⟩ : x₁ ∈ S.φ.cls c ∧ ∃ j, misses x₁ j :=
    Finset.mem_filter.mp (S.φ.nonlight_sub_movable hm c (R.accessible hc) hn₁)
  obtain ⟨hx₂,hm₂⟩ : x₂ ∈ S.φ.cls c ∧ ∃ j, misses x₂ j :=
    Finset.mem_filter.mp (S.φ.nonlight_sub_movable hm c (R.accessible hc) hn₂)
  by_cases hdistinct : ∃ j₁ j₂, misses x₁ j₁ ∧ misses x₂ j₂ ∧ j₁ ≠ j₂
  swap
  · obtain ⟨j₁,hj₁⟩ := hm₁
    obtain ⟨j₂,hj₂⟩ := hm₂
    have he : j₁ = j₂ := by by_contra hn; exact hdistinct ⟨j₁,j₂,hj₁,hj₂,hn⟩
    subst j₂
    exact pair_return_common_target hmove S (R.terminal c hc) hj₁.1 hj₁.2.1 hx₁ hx₂ hne
      hj₁.2.2 hj₂.2.2 hreach
  obtain ⟨j₁,j₂,⟨hj₁,hj₁c,hm₁⟩,⟨hj₂,hj₂c,hm₂⟩,he⟩ := hdistinct
  have hsupport : insert R.exit (insert c (R.members.erase c)) = insert R.exit R.members := by
    rw [Finset.insert_erase hc]
  have hdest (x : F.Vertex) (hx : x ∈ S.φ.cls c) (j : Fin k) (hj : j ∈ S.φ.accessible)
      (hjc : j ≠ c) (hmj : ∀ y ∈ S.φ.cls j, ¬ F.graph.Adj x y) :
      j ∈ insert R.exit (insert c (R.members.erase c)) := by
    rw [hsupport]
    by_cases hjR : j ∈ R.members
    · exact Finset.mem_insert_of_mem hjR
    · rw [R.unique_exit c hc j hj hjR ⟨hjc.symm,x,hx,hmj⟩]
      exact Finset.mem_insert_self _ _
  obtain ⟨P,Q,hPQ,hP,hQ,hcP,heQ,hr⟩ := Directed.two_routes S.φ.Arc (R.members.erase c)
    R.exit c j₁ j₂ he (hdest _ hx₁ j₁ hj₁ hj₁c hm₁) (hdest _ hx₂ j₂ hj₂ hj₂c hm₂)
    (fun X hX hne => by simpa only [hsupport] using R.two_outside_targets c hc X hX hne)
  rw [hsupport] at hP hQ
  have hPR : P ⊆ R.members := fun a ha =>
    (Finset.mem_insert.mp (hP ha)).resolve_left (fun he => Finset.disjoint_left.mp hPQ (he ▸ ha) heQ)
  rcases hr with ⟨hj₁P,hj₂Q,hr₁,hr₂⟩ | ⟨hj₂P,hj₁Q,hr₂,hr₁⟩
  · obtain ⟨w,hw⟩ := pair_return_disjoint hmove S R hc hx₂ hx₁ hne.symm hm₂ hm₁ hj₁c
      P Q hPQ hPR hQ hcP hj₂Q hj₁P hr₂ hr₁
    exact ⟨w,swap_pair_return hw⟩
  · exact pair_return_disjoint hmove S R hc hx₁ hx₂ hne hm₁ hm₂ hj₂c
      P Q hPQ hPR hQ hcP hj₁Q hj₂P hr₁ hr₂

end State

end
end ChenLihWu.Certificate
