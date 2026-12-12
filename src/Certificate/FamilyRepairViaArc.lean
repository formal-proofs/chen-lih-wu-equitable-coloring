module

public import Certificate.ArcBiclique
public import Certificate.BicliqueExclusion
public import Certificate.FamilyBiclique
public import Certificate.OneResidualBiclique

@[expose] public section

namespace ChenLihWu.Certificate.State

noncomputable section
attribute [local instance] Classical.propDecidable

open Relation

variable {F : FiniteGraph} {k s : ℕ}

/-- Run the suffix with the exterior source frozen, then move the prescribed
first witness. All solo neighbors outside the frozen classes survive. -/
private theorem expose_with_first_solo (hm : Minimal k s F) (S : State F k s)
    (hmove : MovePreservation (F := F) (k := k) (s := s))
    {M : Finset (Fin k)} {d e : Fin k} (hdM : d ∉ M) (hde : d ≠ e) (heM : e ∉ M)
    {y v : F.Vertex} (hy : y ∈ S.φ.B) (hv : v ∈ S.φ.cls d)
    (hmiss : ∀ z ∈ S.φ.cls e, ¬ F.graph.Adj v z)
    (hpath : ReflTransGen (fun i j => i ∉ insert d M ∧ j ∉ insert d M ∧ S.φ.Arc i j) e S.φ.small)
    (hsolo : ∀ c ∈ S.φ.accessible, c ∉ M → (neighbors F (S.φ.cls c) y).card = 1) :
    ∃ T : State F k s, S.SamePartition T ∧ T.φ.small = d ∧ T.φ.cls d = (S.φ.cls d).erase v ∧
      (∀ c ∈ M, T.φ.cls c = S.φ.cls c) ∧
      ∀ c ∈ S.φ.accessible, c ∉ M → neighbors F (T.φ.cls c) y = neighbors F (S.φ.cls c) y := by
  classical
  obtain ⟨A,hA,hs,hsub,hfix,hn⟩ := S.expose_preserving_solo_except hm hmove (insert d M)
    (Finset.subset_insert _ _) (by simp [hde.symm,heM]) hpath hy hsolo
  have hAd := hfix d (Finset.mem_insert_self _ _)
  have hAv := hAd.symm ▸ hv
  have hne : d ≠ A.φ.small := hs.symm ▸ hde
  have hmA : ∀ z ∈ A.φ.cls A.φ.small, ¬ F.graph.Adj v z := by
    rw [hs]
    exact fun z hz => hmiss z (hsub hz)
  have hda := hA.1 ▸ A.φ.source_accessible d v hne hAv hmA
  have hyv := A.legal_move_misses_solo hm hmove (hA.B_eq.symm ▸ hy) d v hne hAv hmA
    ((congrArg Finset.card (hn d hda hdM)).trans (hsolo d hda hdM))
  obtain ⟨T,hAT,ht,htd,hte,htfix⟩ := move_with_classes hmove A hne hAv hmA
  refine ⟨T,hA.trans hAT,ht,htd.trans (congrArg (fun X => X.erase v) hAd),?_,?_⟩
  · intro c hc
    have hcd : c ≠ d := fun he => hdM (he ▸ hc)
    have hcs : c ≠ A.φ.small := fun he => heM ((he.trans hs) ▸ hc)
    exact (htfix c hcd hcs).trans (hfix c (Finset.mem_insert_of_mem hc))
  · intro c hc hcp
    by_cases hcd : c = d
    · subst c
      rw [htd,Almost.neighbors_erase_of_not_adj _ _ _ hyv]
      exact hn d hc hcp
    by_cases hcs : c = A.φ.small
    · subst c
      rw [hte,Almost.neighbors_insert_of_not_adj _ _ _ hyv]
      exact hn _ hc hcp
    rw [htfix c hcd hcs]
    exact hn c hc hcp

namespace FamilyBiclique

variable {S : State F k s} (W : S.FamilyBiclique)

private def labels : Finset (Fin k) := insert S.φ.small W.classes

private def shore : Finset F.Vertex := insert W.smallVertex W.selected

private def pair (c : Fin k) : Finset F.Vertex := W.selected ∩ S.φ.cls c

private theorem card_pair_erase {c : Fin k} (hc : c ∈ W.classes) {x : F.Vertex} (hx : x ∈ W.pair c) :
    ((W.pair c).erase x).card = 1 := by
  rw [Finset.card_erase_of_mem hx, show (W.pair c).card = 2 from W.pairs c hc]

private theorem labels_subset : W.labels ⊆ S.φ.accessible := by
  exact Finset.insert_subset S.φ.small_accessible W.accessible

private theorem outside_card : (S.φ.accessible \ W.labels).card + (S.φ.b + 1) = S.φ.a := by
  have h := Finset.card_sdiff_add_card_eq_card W.labels_subset
  have hc : W.labels.card = S.φ.b + 1 := by
    rw [labels,Finset.card_insert_of_notMem W.full,W.classes_card]
  rw [hc] at h
  exact h

private theorem selected_card : W.selected.card = 2 * S.φ.b := by
  have hpairs (c : Fin k) (hc : c ∈ W.classes) : (S.φ.cls c ∩ W.selected).card = 2 := by
    rw [Finset.inter_comm]
    exact W.pairs c hc
  rw [S.φ.card_eq_sum_class_counts W.classes W.supported,Finset.sum_const_nat hpairs,W.classes_card,Nat.mul_comm]

private theorem small_not_selected : W.smallVertex ∉ W.selected := by
  intro hw
  obtain ⟨c,hc,hcw⟩ := W.supported _ hw
  exact W.full ((S.φ.classes_eq_of_mem W.small_mem hcw).symm ▸ hc)

private theorem shore_card : W.shore.card = 2 * S.φ.b + 1 := by
  rw [shore,Finset.card_insert_of_notMem W.small_not_selected,W.selected_card]

private theorem complete_shores (x : F.Vertex) (hx : x ∈ W.shore) (y : F.Vertex) (hy : y ∈ W.residual) :
    F.graph.Adj x y := by
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact W.small_complete y hy
  · exact (Finset.mem_filter.mp ((W.residual_neighbors x hx).symm ▸ hy)).2

private theorem shore_has_label (x : F.Vertex) (hx : x ∈ W.shore) :
    ∃ c ∈ W.labels, x ∈ S.φ.cls c := by
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ⟨_,Finset.mem_insert_self _ _,W.small_mem⟩
  · obtain ⟨c,hc,hxc⟩ := W.supported _ hx
    exact ⟨c,Finset.mem_insert_of_mem hc,hxc⟩

private theorem shore_inter_full {c : Fin k} (hc : c ∈ W.classes) :
    S.φ.cls c ∩ W.shore = W.pair c := by
  have hnot : W.smallVertex ∉ S.φ.cls c := fun hv =>
    W.full ((S.φ.classes_eq_of_mem W.small_mem hv).symm ▸ hc)
  rw [shore,Finset.inter_insert_of_notMem hnot,pair,Finset.inter_comm]

private theorem shore_inter_small :
    S.φ.cls S.φ.small ∩ W.shore = {W.smallVertex} := by
  have hdis : S.φ.cls S.φ.small ∩ W.selected = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
      obtain ⟨c,hc,hxc⟩ := W.supported _ (Finset.mem_inter.mp hx).2
      exact W.full ((S.φ.classes_eq_of_mem (Finset.mem_inter.mp hx).1 hxc).symm ▸ hc)
  rw [shore,Finset.inter_insert_of_mem W.small_mem,hdis,insert_empty_eq]

private theorem residual_profile (hm : Minimal k s F) {y : F.Vertex} (hy : y ∈ W.residual) :
    (∀ c ∈ W.classes, neighbors F (S.φ.cls c) y = W.pair c) ∧
    neighbors F (S.φ.cls S.φ.small) y = {W.smallVertex} ∧
    (∀ d ∈ S.φ.accessible \ W.classes, (neighbors F (S.φ.cls d) y).card = 1) ∧
    neighbors F S.φ.B y = ∅ := by
  classical
  obtain ⟨hP,hn,hB⟩ := S.neighbor_partition_at_biclique hm W.classes W.accessible
    W.selected (by rw [W.selected_card,W.classes_card]; omega) W.supported y (W.residual_sub hy)
    (fun x hx => (W.complete_shores x (Finset.mem_insert_of_mem hx) y hy).symm)
  refine ⟨hP,?_,hn,hB⟩
  symm
  apply Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨W.small_mem,(W.small_complete y hy).symm⟩))
  change (neighbors F (S.φ.cls S.φ.small) y).card ≤ ({W.smallVertex} : Finset F.Vertex).card
  rw [hn _ (Finset.mem_sdiff.mpr ⟨S.φ.small_accessible,W.full⟩),Finset.card_singleton]

private theorem outside_nonempty (hm : Minimal k s F) :
    (S.φ.accessible \ W.labels).Nonempty := by
  by_contra! hn
  have ha := W.outside_card
  rw [hn,Finset.card_empty] at ha
  have hab := S.φ.a_add_b
  have hk : 2 * S.φ.b + 1 = k := by omega
  have ho : Odd k := ⟨S.φ.b,by omega⟩
  apply hm.admissible.no_odd_complete_bipartite_copy ho
  exact SimpleGraph.completeBipartiteGraph_isContained_iff.mpr
    ⟨W.shore,W.residual,by rw [W.shore_card,hk,Fintype.card_fin],
      by rw [W.residual_card,hk,Fintype.card_fin],W.complete_shores⟩

/-- Stop at the first entry into the biclique colors. -/
private theorem entry_route {d : Fin k} (hd : d ∉ W.labels) (ha : S.φ.Reach d S.φ.small) :
    ∃ t ∈ W.labels, ReflTransGen (fun i j =>
      i ∉ W.labels ∧ (j ∉ W.labels ∨ j = t) ∧ S.φ.Arc i j) d t := by
  obtain ⟨a,ha,t,ht,hat,hprefix,_⟩ := Directed.first_entry_on_route S.φ.Arc
    (p := (· ∈ W.labels)) ha hd (Finset.mem_insert_self _ _)
  refine ⟨t,ht,?_⟩
  exact (ReflTransGen.mono (fun _ _ h => ⟨h.1,Or.inl h.2.1,h.2.2⟩) _ _ hprefix).tail
    ⟨ha,Or.inr rfl,hat⟩

/-- The bounds on degree are attained once a biclique vertex sees each
outside class. They determine every possible neighbor of that vertex. -/
private theorem saturated_vertex (hm : Minimal k s F) {x : F.Vertex}
    (hQ : ∀ y ∈ W.residual, F.graph.Adj x y)
    (hsee : ∀ d ∈ S.φ.accessible \ W.labels, ∃ z ∈ S.φ.cls d, F.graph.Adj x z) :
    (∀ z, F.graph.Adj x z → z ∈ W.residual ∨ ∃ d ∈ S.φ.accessible \ W.labels, z ∈ S.φ.cls d) ∧
    (∀ d ∈ S.φ.accessible \ W.labels, (neighbors F (S.φ.cls d) x).card = 1) := by
  apply S.saturated_neighbors_of_classes hm hQ hsee
  · intro z hz d hd hzd
    exact (Finset.mem_sdiff.mp (W.residual_sub hz)).2
      (S.φ.cls_sub_A _ (Finset.mem_sdiff.mp hd).1 hzd)
  · rw [W.residual_card]
    have := W.outside_card
    have := S.φ.a_add_b
    omega

private def EntryArc (t i j : Fin k) : Prop :=
  i ∉ W.labels ∧ (j ∉ W.labels ∨ j = t) ∧ S.φ.Arc i j

private theorem expose_entry (hm : Minimal k s F)
    (hmove : MovePreservation (F := F) (k := k) (s := s))
    {y x v : F.Vertex} (hy : y ∈ W.residual)
    {d e t : Fin k} (hd : d ∉ W.labels) (ht : t ∈ W.labels)
    (hx : t ∈ W.classes → x ∈ W.pair t)
    (hfirst : W.EntryArc t d e) (hv : v ∈ S.φ.cls d)
    (hmv : ∀ z ∈ S.φ.cls e, ¬ F.graph.Adj v z)
    (hpath : ReflTransGen (Directed.Avoid (W.EntryArc t) d) e t) :
    ∃ T : State F k s, S.SamePartition T ∧ T.φ.small = d ∧ T.φ.cls d = (S.φ.cls d).erase v ∧
      (∀ c ∈ W.labels.erase t, T.φ.cls c =
        if c = S.φ.small then insert x (S.φ.cls c) else S.φ.cls c) ∧
      neighbors F (T.φ.cls t) y =
        if t = S.φ.small then {W.smallVertex} else (W.pair t).erase x := by
  classical
  obtain ⟨hP,hw,hsolo,_⟩ := W.residual_profile hm hy
  let M := W.labels.erase t
  obtain ⟨A,hSA,hAs,hAf,hAo,hsub,hN⟩ :
      ∃ A : State F k s, S.SamePartition A ∧ A.φ.small = t ∧
        (∀ c ∈ M, A.φ.cls c = if c = S.φ.small then insert x (S.φ.cls c) else S.φ.cls c) ∧
        (∀ c ∉ W.labels, A.φ.cls c = S.φ.cls c) ∧ A.φ.cls t ⊆ S.φ.cls t ∧
        neighbors F (A.φ.cls t) y = if t = S.φ.small then {W.smallVertex} else (W.pair t).erase x := by
    rcases Finset.mem_insert.mp ht with rfl | htC
    · refine ⟨S,SamePartition.refl S,rfl,?_,fun _ _ => rfl,Finset.Subset.refl _,?_⟩
      · intro c hc
        rw [ite_eq_right (Finset.mem_erase.mp hc).1]
      · rw [ite_eq_left rfl,hw]
    · have hts : t ≠ S.φ.small := fun he => W.full (he ▸ htC)
      obtain ⟨hxX,hxt⟩ := Finset.mem_inter.mp (hx htC)
      obtain ⟨A,hA,hAs,hAt,hAo,hfix⟩ := move_with_classes hmove S hts hxt
        (W.misses_classes x hxX _ (Finset.mem_insert_self _ _))
      refine ⟨A,hA,hAs,?_,?_,?_,?_⟩
      · intro c hc
        by_cases hcs : c = S.φ.small
        · subst c
          rw [ite_eq_left rfl]
          exact hAo
        · rw [ite_eq_right hcs,hfix c (Finset.mem_erase.mp hc).1 hcs]
      · intro c hc
        exact hfix c (fun he => hc (he.symm ▸ ht))
          (fun he => hc (he.symm ▸ (Finset.mem_insert_self _ _)))
      · rw [hAt]
        exact Finset.erase_subset _ _
      · rw [ite_eq_right hts,hAt]
        unfold neighbors
        rw [Finset.filter_erase]
        change (neighbors F (S.φ.cls t) y).erase x = _
        rw [hP t htC]
  have htarget (c : Fin k) (hc : c ∉ W.labels ∨ c = t) : A.φ.cls c ⊆ S.φ.cls c := by
    rcases hc with hc | rfl
    · rw [hAo c hc]
    · exact hsub
  have hnot (c : Fin k) (hc : c ∉ W.labels ∨ c = t) : c ∉ M := by
    rcases hc with hc | rfl
    · exact fun hm => hc (Finset.mem_of_mem_erase hm)
    · exact Finset.notMem_erase _ _
  have hAsolo (c : Fin k) (hc : c ∈ A.φ.accessible) (hcM : c ∉ M) :
      (neighbors F (A.φ.cls c) y).card = 1 := by
    by_cases hct : c = t
    · subst c
      rw [hN]
      split
      · exact Finset.card_singleton _
      · rename_i hts
        have htC := (Finset.mem_insert.mp ht).resolve_left hts
        exact W.card_pair_erase htC (hx htC)
    have hcL : c ∉ W.labels := fun h => hcM (Finset.mem_erase.mpr ⟨hct,h⟩)
    rw [hAo c hcL]
    exact hsolo c (Finset.mem_sdiff.mpr ⟨hSA.1 ▸ hc,fun h => hcL (Finset.mem_insert_of_mem h)⟩)
  have htail : ReflTransGen (fun i j => i ∉ insert d M ∧ j ∉ insert d M ∧ A.φ.Arc i j)
      e A.φ.small := by
    rw [hAs]
    apply ReflTransGen.mono _ _ _ hpath
    rintro i j ⟨hid,hjd,hi,hj,ha⟩
    exact ⟨by simp [hid,hnot i (Or.inl hi)],by simp [hjd,hnot j hj],
      Almost.arc_of_class_subsets ha (fun _ hz => (hAo i hi).symm ▸ hz) (htarget j hj)⟩
  obtain ⟨T,hAT,hTs,hTd,hTf,hTN⟩ := expose_with_first_solo hm A hmove
    (hnot d (Or.inl hd)) hfirst.2.2.1 (hnot e hfirst.2.1)
    (hSA.B_eq.symm ▸ W.residual_sub hy) ((hAo d hd).symm ▸ hv)
    (fun z hz => hmv z (htarget e hfirst.2.1 hz)) htail hAsolo
  exact ⟨T,hSA.trans hAT,hTs, hTd.trans (congrArg (fun X => X.erase v) (hAo d hd)),
    fun c hc => (hTf c hc).trans (hAf c hc),
    (hTN t (hAs ▸ A.φ.small_accessible) (hnot t (Or.inr rfl))).trans hN⟩

private theorem no_pair_move_to_old_small (hm : Minimal k s F)
    (hmove : MovePreservation (F := F) (k := k) (s := s)) (A : State F k s)
    {y x : F.Vertex} (hy : y ∈ A.φ.B) {t : Fin k} (ht : t ∈ W.classes) (hx : x ∈ W.pair t)
    (hs : A.φ.small = S.φ.small) (hc : A.φ.cls A.φ.small ⊆ insert x (S.φ.cls S.φ.small))
    (hn : neighbors F (A.φ.cls t) y = (W.pair t).erase x) : False := by
  have hp := W.card_pair_erase ht hx
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by rw [hp]; decide : 0 < ((W.pair t).erase x).card)
  have hzN : z ∈ neighbors F (A.φ.cls t) y := hn.symm ▸ hz
  have hzp := Finset.mem_inter.mp (Finset.mem_of_mem_erase hz)
  have hmiss : ∀ u ∈ A.φ.cls A.φ.small, ¬ F.graph.Adj z u := by
    intro u hu
    rcases Finset.mem_insert.mp (hc hu) with he | hu
    · exact he.symm ▸ (S.φ.cls_independent t z hzp.2 x (Finset.mem_inter.mp hx).2)
    · exact W.misses_classes z hzp.1 _ (Finset.mem_insert_self _ _) u hu
  have htne : t ≠ A.φ.small := fun he => W.full ((he.trans hs) ▸ ht)
  exact A.legal_move_misses_solo hm hmove hy t z htne (Finset.mem_filter.mp hzN).1
    hmiss (by rwa [hn]) (Finset.mem_filter.mp hzN).2

private theorem see_entry_remainder (hm : Minimal k s F)
    (hmove : MovePreservation (F := F) (k := k) (s := s))
    {y u v : F.Vertex} (hy : y ∈ W.residual)
    (hu : u = W.smallVertex ∨ (u ∈ W.selected ∧
      ∀ c ∈ W.classes, ∀ z ∈ S.φ.cls c, ¬ F.graph.Adj W.smallVertex z))
    {d e t : Fin k} (hd : d ∉ W.labels) (ht : t ∈ W.labels)
    (hfirst : W.EntryArc t d e) (hv : v ∈ S.φ.cls d)
    (hmv : ∀ z ∈ S.φ.cls e, ¬ F.graph.Adj v z)
    (hpath : ReflTransGen (Directed.Avoid (W.EntryArc t) d) e t) :
    ∃ z ∈ (S.φ.cls d).erase v, F.graph.Adj u z := by
  classical
  by_contra! hmiss
  obtain ⟨x,hx⟩ : ∃ x : F.Vertex, t ∈ W.classes → x ∈ W.pair t ∧ x ≠ u := by
    by_cases htc : t ∈ W.classes
    · have hc : (W.pair t).card = 2 := W.pairs t htc
      obtain ⟨x,hx,hne⟩ := Finset.exists_mem_ne (by rw [hc]; decide : 1 < (W.pair t).card) u
      exact ⟨x,fun _ => ⟨hx,hne⟩⟩
    · exact ⟨u,fun h => (htc h).elim⟩
  obtain ⟨T,hST,hs,hdcls,hfix,hTN⟩ := W.expose_entry hm hmove hy hd ht
    (fun hc => (hx hc).1) hfirst hv hmv hpath
  have hmissT : ∀ z ∈ T.φ.cls T.φ.small, ¬ F.graph.Adj u z := by rwa [hs,hdcls]
  have hyT := hST.B_eq.symm ▸ W.residual_sub hy
  have hne (c : Fin k) (hc : c ∈ W.labels) : c ≠ T.φ.small := fun he => hd ((he.trans hs) ▸ hc)
  have hfixed (c : Fin k) (hc : c ∈ W.classes) (hct : c ≠ t) : T.φ.cls c = S.φ.cls c := by
    have h := hfix c (Finset.mem_erase.mpr ⟨hct,Finset.mem_insert_of_mem hc⟩)
    have hcs : c ≠ S.φ.small := fun he => W.full (he ▸ hc)
    rw [ite_eq_right hcs] at h
    exact h
  rcases Finset.mem_insert.mp ht with htS | htC
  · rw [ite_eq_left htS,htS] at hTN
    have hwN : W.smallVertex ∈ neighbors F (T.φ.cls S.φ.small) y :=
      hTN.symm ▸ Finset.mem_singleton_self _
    have hwT := (Finset.mem_filter.mp hwN).1
    have hsolo : (neighbors F (T.φ.cls S.φ.small) y).card = 1 := by rw [hTN,Finset.card_singleton]
    rcases hu with rfl | ⟨hu,hwmiss⟩
    · exact T.legal_move_misses_solo hm hmove hyT _ W.smallVertex
        (hne _ (Finset.mem_insert_self _ _)) hwT hmissT hsolo (Finset.mem_filter.mp hwN).2
    · obtain ⟨c,hc,huc⟩ := W.supported _ hu
      have hcs : c ≠ S.φ.small := fun he => W.full (he ▸ hc)
      have hTc := hfixed c hc (fun he => hcs (he.trans htS))
      obtain ⟨A,hTA,hAs,hAc,_,hAf⟩ := move_with_classes hmove T (hne c (Finset.mem_insert_of_mem hc))
        (hTc.symm ▸ huc) hmissT
      have hAo := hAf _ hcs.symm (hne _ (Finset.mem_insert_self _ _))
      have hmA : ∀ z ∈ A.φ.cls A.φ.small, ¬ F.graph.Adj W.smallVertex z := by
        rw [hAs,hAc,hTc]
        exact fun z hz => hwmiss c hc z (Finset.mem_of_mem_erase hz)
      exact A.legal_move_misses_solo hm hmove (hTA.B_eq.symm ▸ hyT) _ W.smallVertex
        (hAs.symm ▸ hcs.symm) (hAo.symm ▸ hwT) hmA (by rwa [hAo]) (Finset.mem_filter.mp hwN).2
  · have hts : t ≠ S.φ.small := fun he => W.full (he ▸ htC)
    rw [ite_eq_right hts] at hTN
    have hTo : T.φ.cls S.φ.small = insert x (S.φ.cls S.φ.small) := by
      simpa using hfix _ (Finset.mem_erase.mpr ⟨hts.symm,Finset.mem_insert_self _ _⟩)
    have hwT : W.smallVertex ∈ T.φ.cls S.φ.small := by rw [hTo]; exact Finset.mem_insert_of_mem W.small_mem
    rcases hu with rfl | ⟨hu,hwmiss⟩
    · obtain ⟨A,hTA,hAs,hAo,_,hAf⟩ := move_with_classes hmove T (hne _ (Finset.mem_insert_self _ _)) hwT hmissT
      apply W.no_pair_move_to_old_small hm hmove A (hTA.B_eq.symm ▸ hyT) htC (hx htC).1 hAs
      · rw [hAs,hAo,hTo]
        exact Finset.erase_subset _ _
      · rwa [hAf _ hts (hne _ ht)]
    · obtain ⟨c,hc,huc⟩ := W.supported _ hu
      have hcs : c ≠ S.φ.small := fun he => W.full (he ▸ hc)
      by_cases hct : c = t
      · subst c
        have hz : u ∈ neighbors F (T.φ.cls t) y := hTN.symm ▸ Finset.mem_erase.mpr
          ⟨(hx htC).2.symm,Finset.mem_inter.mpr ⟨hu,huc⟩⟩
        exact T.legal_move_misses_solo hm hmove hyT t u (hne _ ht) (Finset.mem_filter.mp hz).1 hmissT
          (by rw [hTN,W.card_pair_erase htC (hx htC).1]) (Finset.mem_filter.mp hz).2
      · have hTc := hfixed c hc hct
        obtain ⟨A,hTA,hAs,hAc,_,hAf⟩ := move_with_classes hmove T (hne c (Finset.mem_insert_of_mem hc))
          (hTc.symm ▸ huc) hmissT
        have hAo := hAf _ hcs.symm (hne _ (Finset.mem_insert_self _ _))
        have hmissW : ∀ z ∈ A.φ.cls A.φ.small, ¬ F.graph.Adj W.smallVertex z := by
          rw [hAs,hAc,hTc]
          exact fun z hz => hwmiss c hc z (Finset.mem_of_mem_erase hz)
        obtain ⟨B,hAB,hBs,hBo,_,hBf⟩ := move_with_classes hmove A (hAs.symm ▸ hcs.symm)
          (hAo.symm ▸ hwT) hmissW
        apply W.no_pair_move_to_old_small hm hmove B ((hTA.trans hAB).B_eq.symm ▸ hyT) htC
          (hx htC).1 hBs
        · rw [hBs,hBo,hAo,hTo]
          exact Finset.erase_subset _ _
        · rwa [hBf t hts (hAs.symm ▸ Ne.symm hct),hAf t (Ne.symm hct) (hne _ ht)]

private theorem sees_outside (hm : Minimal k s F)
    (hmove : MovePreservation (F := F) (k := k) (s := s))
    {y u : F.Vertex} (hy : y ∈ W.residual)
    (hu : u = W.smallVertex ∨ (u ∈ W.selected ∧
      ∀ c ∈ W.classes, ∀ z ∈ S.φ.cls c, ¬ F.graph.Adj W.smallVertex z)) :
    ∀ d ∈ S.φ.accessible \ W.labels, ∃ z ∈ S.φ.cls d, F.graph.Adj u z := by
  intro d hd
  obtain ⟨ha,hdL⟩ := Finset.mem_sdiff.mp hd
  obtain ⟨t,ht,hr⟩ := W.entry_route hdL (Finset.mem_filter.mp ha).2
  obtain ⟨e,_,hfirst,hrest⟩ := Directed.first_avoiding_source (W.EntryArc t) hr
    (fun h => hdL (h.symm ▸ ht))
  obtain ⟨_,v,hv,hmv⟩ := hfirst.2.2
  obtain ⟨z,hz,huZ⟩ := W.see_entry_remainder hm hmove hy hu hdL ht hfirst hv hmv hrest
  exact ⟨z,Finset.mem_of_mem_erase hz,huZ⟩

private theorem move_into_labels (φ : Almost F k s) {d : Fin k} {v : F.Vertex}
    (hd : d ≠ φ.small) (hv : v ∈ φ.cls d) (hm : ∀ z ∈ φ.cls φ.small, ¬ F.graph.Adj v z)
    {U : Finset (Fin k)} (hs : φ.small ∈ U) :
    (φ.move d v hd hv hm).verticesOfColors U = insert v (φ.verticesOfColors U) := by
  ext z
  by_cases he : z = v
  · subst z
    have hvC : (φ.move d v hd hv hm).color v = some φ.small := by simp [Almost.move,Almost.moveColor]
    exact iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,hs,hvC⟩) (Finset.mem_insert_self _ _)
  · have hzC : (φ.move d v hd hv hm).color z = φ.color z := by simp [Almost.move,Almost.moveColor,he]
    simp only [Almost.verticesOfColors,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_insert,he,false_or,hzC]

private theorem apply_arc_repair (hm : Minimal k s F)
    (hrepair : ∀ (T : State F k s) (D : T.ArcSide), D.Biclique → F.Equitable k)
    (T : State F k s) (hST : S.SamePartition T) (D : T.ArcSide)
    (hside : D.side = insert D.witness (S.φ.closedSide W.labels))
    (hvX : D.witness ∉ W.shore)
    (hvMiss : ∀ z ∈ W.shore ∪ W.residual, ¬ F.graph.Adj D.witness z)
    (hwB : neighbors F S.φ.B W.smallVertex = W.residual)
    (hwL : ∀ c ∈ W.classes, ∀ z ∈ S.φ.cls c, ¬ F.graph.Adj W.smallVertex z)
    (hcount : ∀ c ∈ D.labels,
      (T.φ.cls c ∩ W.shore).card = if c = D.source then 1 else 2) : F.Equitable k := by
  classical
  have hXT : W.shore ⊆ D.punctured \ T.φ.B := by
    intro z hz
    obtain ⟨c,hc,hzC⟩ := W.shore_has_label z hz
    have hzv : z ≠ D.witness := fun he => hvX (he ▸ hz)
    have hzJ : z ∈ S.φ.closedSide W.labels := Finset.mem_union_right _
      ((S.φ.mem_verticesOfColors _ _).mpr ⟨c,hc,hzC⟩)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzv,hside.symm ▸ Finset.mem_insert_of_mem hzJ⟩,?_⟩
    rw [hST.B_eq]
    exact fun h => (Finset.mem_sdiff.mp h).2 (S.φ.cls_sub_A c (W.labels_subset hc) hzC)
  have hQB : W.residual ⊆ T.φ.B := hST.B_eq.symm ▸ W.residual_sub
  have hXN (x : F.Vertex) (hx : x ∈ W.shore) : neighbors F D.side x = W.residual := by
    have hn : neighbors F S.φ.B x = W.residual := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hwB
      · exact W.residual_neighbors x hx
    rw [hside,Almost.neighbors_insert_of_not_adj _ _ _
      (fun ha => hvMiss x (Finset.mem_union_left _ hx) ha.symm)]
    ext z
    simp only [Almost.closedSide,neighbors,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨hz | hz,ha⟩
      · exact hn ▸ Finset.mem_filter.mpr ⟨hz,ha⟩
      · obtain ⟨c,hc,hzC⟩ := (S.φ.mem_verticesOfColors _ _).mp hz
        rcases Finset.mem_insert.mp hx with rfl | hX
        · rcases Finset.mem_insert.mp hc with rfl | hc
          · exact (S.φ.cls_independent _ _ W.small_mem _ hzC ha).elim
          · exact (hwL c hc z hzC ha).elim
        · exact (W.misses_classes x hX c hc z hzC ha).elim
    · intro hz
      exact ⟨Or.inl (W.residual_sub hz),(Finset.mem_filter.mp (hn.symm ▸ hz)).2⟩
  have hQN (y : F.Vertex) (hy : y ∈ W.residual) : neighbors F D.side y = W.shore := by
    obtain ⟨hP,hw,_,hzero⟩ := W.residual_profile hm hy
    rw [hside,Almost.neighbors_insert_of_not_adj _ _ _
      (fun ha => hvMiss y (Finset.mem_union_right _ hy) ha.symm)]
    ext z
    simp only [Almost.closedSide,neighbors,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨hz | hz,ha⟩
      · have hN : z ∈ neighbors F S.φ.B y := Finset.mem_filter.mpr ⟨hz,ha⟩
        exact (Finset.notMem_empty _ (hzero ▸ hN)).elim
      · obtain ⟨c,hc,hzC⟩ := (S.φ.mem_verticesOfColors _ _).mp hz
        have hN : z ∈ neighbors F (S.φ.cls c) y := Finset.mem_filter.mpr ⟨hzC,ha⟩
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hw ▸ hN)))
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp (hP c hc ▸ hN)).1
    · intro hz
      exact ⟨Or.inr ((S.φ.mem_verticesOfColors _ _).mpr (W.shore_has_label z hz)),
        (W.complete_shores z hz y hy).symm⟩
  have hbalance : (F.induced (T.φ.B \ W.residual)).Equitable T.φ.b := by
    rw [hST.B_eq,hST.b_eq]
    exact W.balanced_remainder
  exact hrepair T D ⟨W.shore,W.residual,hXT,hQB,by rw [hST.b_eq,W.shore_card],
    by rw [hST.b_eq,W.residual_card],hXN,hQN,hcount,hbalance⟩

/-- Move an exterior witness into the biclique family, then use it as the
return witness for the arc version of Corollary 5.2. -/
theorem repair_via_arc (W : S.FamilyBiclique) (hm : Minimal k s F)
    (hmove : MovePreservation (F := F) (k := k) (s := s))
    (hrepair : ∀ (T : State F k s) (D : T.ArcSide), D.Biclique → F.Equitable k) : F.Equitable k := by
  classical
  let E := S.φ.accessible \ W.labels
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < W.residual.card by rw [W.residual_card]; omega)
  obtain ⟨d₀,hd₀⟩ : E.Nonempty := W.outside_nonempty hm
  have hsmallE : S.φ.small ∉ E := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
  obtain ⟨d,hd,t,htE,harc,htpath⟩ := Directed.exit_on_route S.φ.Arc
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd₀).1).2 hd₀ hsmallE
  have ht : t ∈ W.labels := by
    by_contra h
    exact htE (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,htpath⟩,h⟩)
  obtain ⟨hdt,v,hv,hmv⟩ := harc
  have hdL := (Finset.mem_sdiff.mp hd).2
  have hentry : W.EntryArc t d t := ⟨hdL,Or.inr rfl,hdt,v,hv,hmv⟩
  have hdS : d ≠ S.φ.small := fun he => hdL (he.symm ▸ (Finset.mem_insert_self _ _))
  have hvX : v ∉ W.shore := fun h => by
    obtain ⟨c,hc,hvc⟩ := W.shore_has_label _ h
    exact hdL ((S.φ.classes_eq_of_mem hv hvc).symm ▸ hc)
  obtain ⟨hwN,_⟩ := W.saturated_vertex hm W.small_complete
    (W.sees_outside hm hmove hy (Or.inl rfl))
  have hwB : neighbors F S.φ.B W.smallVertex = W.residual := by
    apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨hzB,haz⟩ := Finset.mem_filter.mp hz
      rcases hwN z haz with h | ⟨c,hc,hzc⟩
      · exact h
      · exact ((Finset.mem_sdiff.mp hzB).2 (S.φ.cls_sub_A _ (Finset.mem_sdiff.mp hc).1 hzc)).elim
    · exact fun z hz => Finset.mem_filter.mpr ⟨W.residual_sub hz,W.small_complete z hz⟩
  have hwL (c : Fin k) (hc : c ∈ W.classes) (z : F.Vertex) (hz : z ∈ S.φ.cls c) :
      ¬ F.graph.Adj W.smallVertex z := by
    intro ha
    rcases hwN z ha with h | ⟨d,hd,hzd⟩
    · exact (Finset.mem_sdiff.mp (W.residual_sub h)).2 (S.φ.cls_sub_A _ (W.accessible hc) hz)
    · exact (Finset.mem_sdiff.mp hd).2 ((S.φ.classes_eq_of_mem hz hzd) ▸ Finset.mem_insert_of_mem hc)
  have hvXmiss (u : F.Vertex) (hu : u ∈ W.shore) : ¬ F.graph.Adj v u := by
    have hU : u = W.smallVertex ∨ (u ∈ W.selected ∧
        ∀ c ∈ W.classes, ∀ z ∈ S.φ.cls c, ¬ F.graph.Adj W.smallVertex z) :=
      (Finset.mem_insert.mp hu).imp id (fun h => ⟨h,hwL⟩)
    obtain ⟨_,hsolo⟩ := W.saturated_vertex hm (W.complete_shores _ hu) (W.sees_outside hm hmove hy hU)
    have hsee := W.see_entry_remainder hm hmove hy hU hdL ht hentry hv hmv .refl
    exact fun h => not_adj_of_neighbor_in_erase hv (hsolo d hd).le hsee h.symm
  obtain ⟨x,hx⟩ : ∃ x : F.Vertex, t ∈ W.classes → x ∈ W.pair t := by
    by_cases htc : t ∈ W.classes
    · have hc : (W.pair t).card = 2 := W.pairs t htc
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (W.pair t).card by rw [hc]; decide)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨W.smallVertex,fun h => (htc h).elim⟩
  have hvQmiss (q : F.Vertex) (hq : q ∈ W.residual) : ¬ F.graph.Adj v q := by
    obtain ⟨T,hST,hTs,hTd,_,_⟩ := W.expose_entry hm hmove hq hdL ht hx hentry hv hmv .refl
    obtain ⟨z,hz,hqz⟩ := T.φ.residual_sees hm q (hST.B_eq.symm ▸ W.residual_sub hq) _ T.φ.small_accessible
    rw [hTs,hTd] at hz
    have hs := (W.residual_profile hm hq).2.2.1 d (Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hd).1,fun h => hdL (Finset.mem_insert_of_mem h)⟩)
    exact fun h => not_adj_of_neighbor_in_erase hv hs.le ⟨z,hz,hqz⟩ h.symm
  obtain ⟨A,hSA,hAs,hAd,hsub,hunion,hcount⟩ :
      ∃ A : State F k s, S.SamePartition A ∧ A.φ.small = t ∧ A.φ.cls d = S.φ.cls d ∧
        A.φ.cls t ⊆ S.φ.cls t ∧ A.φ.verticesOfColors W.labels = S.φ.verticesOfColors W.labels ∧
        (∀ c ∈ W.labels, (A.φ.cls c ∩ W.shore).card = if c = t then 1 else 2) := by
    rcases Finset.mem_insert.mp ht with rfl | htC
    · refine ⟨S,SamePartition.refl S,rfl,rfl,Finset.Subset.refl _,rfl,?_⟩
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · rw [W.shore_inter_small,ite_eq_left rfl,Finset.card_singleton]
      · have hcs : c ≠ S.φ.small := fun he => W.full (he ▸ hc)
        rw [ite_eq_right hcs,W.shore_inter_full hc]
        exact W.pairs c hc
    · have hts : t ≠ S.φ.small := fun he => W.full (he ▸ htC)
      obtain ⟨hxX,hxt⟩ := Finset.mem_inter.mp (hx htC)
      have hmX := W.misses_classes x hxX _ (Finset.mem_insert_self _ _)
      let A := S.move t x hts hxt hmX (hmove S t x hts hxt hmX)
      have hAd : A.φ.cls d = S.φ.cls d := by
        change (S.φ.move t x hts hxt hmX).cls d = _
        rw [S.φ.move_cls,ite_eq_right hdt,ite_eq_right hdS]
      have hAc : A.φ.cls t = (S.φ.cls t).erase x := (S.φ.move_cls t x hts hxt hmX t).trans (ite_eq_left rfl)
      refine ⟨A,S.move_same t x hts hxt hmX _,rfl,hAd,by rw [hAc]; exact Finset.erase_subset _ _,?_,?_⟩
      · change (S.φ.move t x hts hxt hmX).verticesOfColors W.labels = _
        rw [move_into_labels S.φ hts hxt hmX (U := W.labels) (Finset.mem_insert_self _ _),
          Finset.insert_eq_of_mem]
        exact (S.φ.mem_verticesOfColors _ _).mpr ⟨t,ht,hxt⟩
      · intro c hc
        change ((S.φ.move t x hts hxt hmX).cls c ∩ W.shore).card = _
        rw [S.φ.move_cls]
        by_cases hct : c = t
        · subst c
          rw [ite_eq_left rfl,Finset.erase_inter,W.shore_inter_full htC,
            W.card_pair_erase htC (hx htC),ite_eq_left rfl]
        · rw [ite_eq_right hct]
          rcases Finset.mem_insert.mp hc with rfl | hc
          · have hxShore : x ∈ W.shore := Finset.mem_insert_of_mem hxX
            rw [ite_eq_left rfl,Finset.insert_inter_of_mem hxShore,W.shore_inter_small]
            simp [hct,show x ≠ W.smallVertex from fun h => W.small_not_selected (h ▸ hxX)]
          · have hcs : c ≠ S.φ.small := fun he => W.full (he ▸ hc)
            rw [ite_eq_right hcs,W.shore_inter_full hc,ite_eq_right hct]
            exact W.pairs c hc
  have hdtA : d ≠ A.φ.small := hAs.symm ▸ hdt
  have hvA : v ∈ A.φ.cls d := hAd.symm ▸ hv
  have hmissA : ∀ z ∈ A.φ.cls A.φ.small, ¬ F.graph.Adj v z := by
    rw [hAs]
    exact fun z hz => hmv z (hsub hz)
  let T := A.move d v hdtA hvA hmissA (hmove A d v hdtA hvA hmissA)
  have hST : S.SamePartition T := hSA.trans (A.move_same d v hdtA hvA hmissA (hmove A _ _ _ _ _))
  have hfull : T.φ.small ∉ W.labels := hdL
  have hcls (c : Fin k) (hc : c ∈ W.labels) :
      T.φ.cls c = if c = t then insert v (A.φ.cls c) else A.φ.cls c := by
    have hcd : c ≠ d := fun he => hdL (he ▸ hc)
    change (A.φ.move d v hdtA hvA hmissA).cls c = _
    rw [A.φ.move_cls,ite_eq_right hcd,hAs]
  have hvt : v ∈ T.φ.cls t := by rw [hcls t ht,ite_eq_left rfl]; exact Finset.mem_insert_self _ _
  have hreturn : ∀ z ∈ T.φ.cls T.φ.small, ¬ F.graph.Adj v z := by
    change ∀ z ∈ (A.φ.move d v hdtA hvA hmissA).cls d, _
    rw [A.φ.move_cls,ite_eq_left rfl,hAd]
    exact fun z hz => S.φ.cls_independent d _ hv _ (Finset.mem_of_mem_erase hz)
  let D : T.ArcSide := ⟨W.labels,fun _ hc => hST.1.symm ▸ W.labels_subset hc,hfull,t,ht,v,hvt,hreturn⟩
  have hside : D.side = insert v (S.φ.closedSide W.labels) := by
    have hV : T.φ.verticesOfColors W.labels = insert v (S.φ.verticesOfColors W.labels) := by
      change (A.φ.move d v hdtA hvA hmissA).verticesOfColors W.labels = _
      rw [move_into_labels A.φ hdtA hvA hmissA (hAs.symm ▸ ht),hunion]
    change T.φ.closedSide W.labels = _
    simp only [Almost.closedSide,hST.B_eq,hV,Finset.union_insert]
  apply W.apply_arc_repair hm hrepair T hST D hside hvX
    (fun z hz => (Finset.mem_union.mp hz).elim (hvXmiss z) (hvQmiss z)) hwB hwL
  intro c hc
  change (T.φ.cls c ∩ W.shore).card = if c = t then 1 else 2
  rw [hcls c hc]
  by_cases he : c = t
  · rw [ite_eq_left he,Finset.insert_inter_of_notMem hvX]
    simpa [he] using hcount c hc
  · rw [ite_eq_right he]
    simpa [he] using hcount c hc

end FamilyBiclique

/-- The one-residual-color repair is the two-class case of the family route. -/
theorem one_residual_biclique_repair_of_arc (hm : Minimal k s F) (S : State F k s)
    (hmove : MovePreservation (F := F) (k := k) (s := s))
    (hrepair : ∀ (T : State F k s) (D : T.ArcSide), D.Biclique → F.Equitable k) :
    S.OneResidualBicliqueRepair := by
  classical
  intro hb c hc hcs x hx z hz hne w hw Q hQ hQc hxQ hzQ hwQ hmiss
  let P : Finset F.Vertex := {x,z}
  have hP : P ⊆ S.φ.cls c := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hz)
  have hcard : P.card = 2 := by simp [P,hne]
  have hbalance : (F.induced (S.φ.B \ Q)).Equitable S.φ.b :=
    S.good _ (fun v hv => (Finset.card_le_card (Finset.filter_subset_filter _
      Finset.sdiff_subset)).trans (S.φ.residual_degree hm v (Finset.mem_sdiff.mp hv).1))
      (fun v hv hn => (hn (Finset.mem_sdiff.mp hv).1).elim)
  let W : S.FamilyBiclique := {
    classes := {c}
    accessible := Finset.singleton_subset_iff.mpr hc
    full := by simp [Ne.symm hcs]
    classes_card := by simp [hb]
    selected := P
    supported := fun v hv => ⟨c,Finset.mem_singleton_self _,hP hv⟩
    pairs := by
      intro d hd
      rw [Finset.mem_singleton.mp hd,Finset.inter_eq_left.mpr hP]
      exact hcard
    residual := Q
    residual_sub := hQ
    residual_card := by rw [hb,hQc]
    residual_independent := fun u hu v hv => S.residual_one_independent hm hb u (hQ hu) v (hQ hv)
    smallVertex := w
    small_mem := hw
    small_complete := hwQ
    residual_neighbors := fun v hv => (Finset.mem_insert.mp hv).elim (fun h => h.symm ▸ hxQ)
      (fun h => (Finset.mem_singleton.mp h).symm ▸ hzQ)
    misses_classes := by
      intro v hv d hd u hu
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact (Finset.mem_insert.mp hv).elim (fun h => h.symm ▸ (hmiss u hu).1)
          (fun h => (Finset.mem_singleton.mp h).symm ▸ (hmiss u hu).2)
      · have he := Finset.mem_singleton.mp hd
        exact S.φ.cls_independent c v (hP hv) u (he ▸ hu)
    balanced_remainder := hbalance }
  exact W.repair_via_arc hm hmove hrepair

end
end ChenLihWu.Certificate.State
