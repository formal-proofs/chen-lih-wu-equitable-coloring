module

public import Certificate.OneMatching

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open Relation
open scoped BigOperators

namespace Almost

variable {F : FiniteGraph} {k s : ℕ}

private theorem sum_accessible_neighbors (φ : Almost F k s) (y : F.Vertex) :
    ∑ d ∈ φ.accessible, (neighbors F (φ.cls d) y).card = (neighbors F φ.A y).card := by
  classical
  let n := fun d => neighbors F (φ.cls d) y
  have hdis : (φ.accessible : Set (Fin k)).PairwiseDisjoint n := by
    intro c _ d _ hcd
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have hc : φ.color v = some c := by simpa [n,cls,fiber] using (Finset.mem_filter.mp hv).1
    have hd : φ.color v = some d := by simpa [n,cls,fiber] using (Finset.mem_filter.mp hw).1
    exact hcd (Option.some.inj (hc.symm.trans hd))
  have he : φ.accessible.biUnion n = neighbors F φ.A y := by
    ext v
    simp only [Finset.mem_biUnion,n,neighbors,cls,fiber,A,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨d,hd,hv,ha⟩
      exact ⟨⟨d,hd,hv⟩,ha⟩
    · rintro ⟨⟨d,hd,hv⟩,ha⟩
      exact ⟨d,hd,hv,ha⟩
  rw [← he,Finset.card_biUnion hdis]

/-- The two neighbors in the distinguished class exhaust the degree slack,
so every other accessible class has a solo neighbor of the residual vertex. -/
theorem solo_outside_exception (φ : Almost F k s) (hm : Minimal k s F)
    {c : Fin k} (hc : c ∈ φ.accessible) {y : F.Vertex} (hy : y ∈ φ.B)
    (htwo : (neighbors F (φ.cls c) y).card = 2)
    (hres : φ.b - 1 ≤ (neighbors F φ.B y).card) (hb : 1 ≤ φ.b)
    (d : Fin k) (hd : d ∈ φ.accessible) (hdc : d ≠ c) :
    (neighbors F (φ.cls d) y).card = 1 := by
  classical
  let E := φ.accessible.erase c
  let n := fun e => (neighbors F (φ.cls e) y).card
  have hpos (e : Fin k) (he : e ∈ φ.accessible) : 1 ≤ n e := by
    obtain ⟨v,hv,ha⟩ := φ.residual_sees hm y hy e he
    exact Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,ha⟩⟩
  have hdE : d ∈ E := Finset.mem_erase.mpr ⟨hdc,hd⟩
  have hsub : ∀ e ∈ E.erase d, 1 ≤ n e := fun e he =>
    hpos e (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))
  have hlow : (E.erase d).card ≤ ∑ e ∈ E.erase d, n e := by
    simpa using Finset.sum_le_sum hsub
  have hcard : (E.erase d).card + 2 = φ.a := by
    have h₁ := Finset.card_erase_of_mem hc
    have h₂ := Finset.card_erase_of_mem hdE
    have hp := Finset.card_pos.mpr ⟨d,hdE⟩
    change 0 < (φ.accessible.erase c).card at hp
    change (E.erase d).card = (φ.accessible.erase c).card - 1 at h₂
    change (φ.accessible.erase c).card = φ.a - 1 at h₁
    have ha : 0 < φ.a := Finset.card_pos.mpr ⟨c,hc⟩
    omega
  have h₁ := Finset.sum_erase_add φ.accessible n hc
  have h₂ := Finset.sum_erase_add E n hdE
  have hsum := φ.sum_accessible_neighbors y
  change ∑ e ∈ φ.accessible, n e = _ at hsum
  have hdeg := hm.admissible.degree_bound y
  have hpart := φ.neighbor_partition y
  have htotal := φ.a_add_b
  change n c = 2 at htwo
  change n d = 1
  have hnd := hpos d hd
  change (∑ e ∈ E, n e) + n c = ∑ e ∈ φ.accessible, n e at h₁
  omega

theorem neighbors_erase_of_not_adj (Q : Finset F.Vertex) (y x : F.Vertex)
    (h : ¬ F.graph.Adj y x) : neighbors F (Q.erase x) y = neighbors F Q y := by
  ext z
  simp only [neighbors,Finset.mem_filter,Finset.mem_erase]
  exact ⟨fun hz => ⟨hz.1.2,hz.2⟩,fun hz => ⟨⟨fun he => h (he ▸ hz.2),hz.1⟩,hz.2⟩⟩

theorem neighbors_insert_of_not_adj (Q : Finset F.Vertex) (y x : F.Vertex)
    (h : ¬ F.graph.Adj y x) : neighbors F (insert x Q) y = neighbors F Q y := by
  ext z
  simp only [neighbors,Finset.mem_filter,Finset.mem_insert]
  exact ⟨fun hz => ⟨hz.1.resolve_left (fun he => h (he ▸ hz.2)),hz.2⟩,
    fun hz => ⟨Or.inr hz.1,hz.2⟩⟩

end Almost

namespace State

variable {F : FiniteGraph} {k s : ℕ}

/-- Shifting outside frozen colors preserves the solo neighbors of the
remaining colors. The exceptional labels are among the frozen colors. -/
theorem expose_preserving_solo_except (hm : Minimal k s F) (S : State F k s)
    (hmove : MovePreservation (F := F) (k := k) (s := s))
    (P : Finset (Fin k)) {M : Finset (Fin k)} {d : Fin k} (hMP : M ⊆ P) (hd : d ∉ P)
    (hpath : ReflTransGen (fun i j => i ∉ P ∧ j ∉ P ∧ S.φ.Arc i j) d S.φ.small)
    {y : F.Vertex} (hy : y ∈ S.φ.B)
    (hsolo : ∀ e ∈ S.φ.accessible, e ∉ M → (neighbors F (S.φ.cls e) y).card = 1) :
    ∃ T : State F k s, S.SamePartition T ∧ T.φ.small = d ∧
      T.φ.cls d ⊆ S.φ.cls d ∧ (∀ e ∈ P, T.φ.cls e = S.φ.cls e) ∧
      ∀ e ∈ S.φ.accessible, e ∉ M → neighbors F (T.φ.cls e) y = neighbors F (S.φ.cls e) y := by
  let I (T : State F k s) := S.SamePartition T ∧
    ∀ e ∈ S.φ.accessible, e ∉ M → neighbors F (T.φ.cls e) y = neighbors F (S.φ.cls e) y
  have hstep (T : State F k s) (e : Fin k) (x : F.Vertex) (he : e ≠ T.φ.small)
      (hx : x ∈ T.φ.cls e) (hmx : ∀ v ∈ T.φ.cls T.φ.small, ¬ F.graph.Adj x v)
      (heP : e ∉ P) (_ : T.φ.small ∉ P) (hI : I T) :
      I (T.move e x he hx hmx (hmove T e x he hx hmx)) := by
    obtain ⟨hT,hn⟩ := hI
    have heacc : e ∈ S.φ.accessible := hT.1 ▸ T.φ.source_accessible e x he hx hmx
    have hne : e ∉ M := fun he => heP (hMP he)
    have hsoloT : (neighbors F (T.φ.cls e) y).card = 1 := by
      rw [hn e heacc hne]
      exact hsolo e heacc hne
    have hmiss := T.legal_move_misses_solo hm hmove (hT.B_eq.symm ▸ hy) e x he hx hmx hsoloT
    refine ⟨hT.trans (T.move_same e x he hx hmx _),?_⟩
    intro f hf hfc
    change neighbors F ((T.φ.move e x he hx hmx).cls f) y = _
    rw [T.φ.move_cls e x he hx hmx f]
    by_cases hfe : f = e
    · rw [ite_eq_left hfe,Almost.neighbors_erase_of_not_adj _ _ _ hmiss]
      simpa only [hfe] using hn f hf hfc
    · rw [ite_eq_right hfe]
      by_cases hfs : f = T.φ.small
      · rw [ite_eq_left hfs,Almost.neighbors_insert_of_not_adj _ _ _ hmiss]
        exact hn f hf hfc
      · rw [ite_eq_right hfs]
        exact hn f hf hfc
  obtain ⟨T,hT,hs,hsub,hfixed,hI⟩ :=
    S.expose_with_invariant hmove P d hd hpath I ⟨SamePartition.refl S,fun _ _ _ => rfl⟩ hstep
  exact ⟨T,hT,hs,hsub,hfixed,hI.2⟩

/-- When every class except `c` contains exactly one neighbor, shifting
outside `c` preserves each such neighbor as a vertex, not just its count. -/
theorem expose_preserving_solo (hm : Minimal k s F) (S : State F k s)
    (hmove : MovePreservation (F := F) (k := k) (s := s))
    (P : Finset (Fin k)) {c d : Fin k} (hc : c ∈ P) (hd : d ∉ P)
    (hpath : ReflTransGen (fun i j => i ∉ P ∧ j ∉ P ∧ S.φ.Arc i j) d S.φ.small)
    {y : F.Vertex} (hy : y ∈ S.φ.B)
    (hsolo : ∀ e ∈ S.φ.accessible, e ≠ c → (neighbors F (S.φ.cls e) y).card = 1) :
    ∃ T : State F k s, S.SamePartition T ∧ T.φ.small = d ∧
      T.φ.cls d ⊆ S.φ.cls d ∧ (∀ e ∈ P, T.φ.cls e = S.φ.cls e) ∧
      ∀ e ∈ S.φ.accessible, e ≠ c → neighbors F (T.φ.cls e) y = neighbors F (S.φ.cls e) y := by
  obtain ⟨T,hT,hs,hsub,hfix,hN⟩ :=
    S.expose_preserving_solo_except hm hmove P (Finset.singleton_subset_iff.mpr hc) hd hpath hy
      (fun e he hn => hsolo e he (by simpa using hn))
  exact ⟨T,hT,hs,hsub,hfix,fun e he hn => hN e he (by simpa using hn)⟩

private theorem neighbors_eq_singleton {Q : Finset F.Vertex} {y w : F.Vertex}
    (hw : w ∈ Q) (ha : F.graph.Adj y w) (hc : (neighbors F Q y).card = 1) :
    neighbors F Q y = {w} := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
    (Finset.mem_filter.mpr ⟨hw,ha⟩))
  change (neighbors F Q y).card ≤ ({w} : Finset F.Vertex).card
  rw [hc,Finset.card_singleton]

/-- The routing argument of Lemma 6.6. An exceptional vertex with witness
`w` confines the terminal class to a singleton family. All witnesses leaving
that terminal class go to the class of `w` and are neighbors of the exceptional vertex. -/
theorem exceptional_routes (hm : Minimal k s F) (S : State F k s)
    (hmove : MovePreservation (F := F) (k := k) (s := s))
    (R : SingleExit S) (c : Fin k) (hc : c ∈ R.members)
    {y w : F.Vertex} (hy : y ∈ S.φ.B) (htwo : (neighbors F (S.φ.cls c) y).card = 2)
    (hres : S.φ.b - 1 ≤ (neighbors F S.φ.B y).card)
    (z : Fin k) (hz : z ∈ S.φ.accessible) (hzc : z ≠ c) (hw : w ∈ S.φ.cls z)
    (hyw : F.graph.Adj y w) (hmissW : ∀ v ∈ S.φ.cls c, ¬ F.graph.Adj w v) :
    z = R.exit ∧ R.members = {c} ∧
      ∀ d ∈ S.φ.accessible, c ≠ d → ∀ x ∈ S.φ.cls c,
        (∀ v ∈ S.φ.cls d, ¬ F.graph.Adj x v) → d = z ∧ F.graph.Adj y x := by
  have hterm := R.terminal c hc
  have hsolo := S.φ.solo_outside_exception hm hterm.1 hy htwo hres S.residual_pos
  have hzsolo := neighbors_eq_singleton hw hyw (hsolo z hz hzc)
  have hnz : z ∉ R.members := by
    intro hzin
    have hmoveW : w ∈ S.φ.movable z :=
      Finset.mem_filter.mpr ⟨hw,c,hterm.1,hzc.symm,hmissW⟩
    obtain ⟨T,hT,hsmall,hcls⟩ := S.expose_puncture hmove z (R.terminal z hzin) w hmoveW
    obtain ⟨v,hv,ha⟩ := T.φ.residual_sees hm y (hT.B_eq.symm ▸ hy) _ T.φ.small_accessible
    rw [hsmall,hcls] at hv
    have hmem : v ∈ neighbors F (S.φ.cls z) y :=
      Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hv,ha⟩
    rw [hzsolo] at hmem
    exact (Finset.mem_erase.mp hv).1 (Finset.mem_singleton.mp hmem)
  have harc : ∀ d ∈ S.φ.accessible, c ≠ d → ∀ x ∈ S.φ.cls c,
      (∀ v ∈ S.φ.cls d, ¬ F.graph.Adj x v) → d = z ∧ F.graph.Adj y x := by
    intro d hd hcd x hx hmissX
    have hdP : d ∉ ({c} : Finset (Fin k)) := by simpa using hcd.symm
    have hp : ReflTransGen (fun i j => i ∉ ({c} : Finset (Fin k)) ∧
        j ∉ ({c} : Finset (Fin k)) ∧ S.φ.Arc i j) d S.φ.small :=
      ReflTransGen.mono (fun _ _ h => ⟨by simpa using h.1,by simpa using h.2.1,h.2.2⟩)
        _ _ (hterm.2.2 d hd hcd.symm)
    obtain ⟨T,hT,hsmall,hsub,hfixed,hn⟩ := S.expose_preserving_solo hm hmove {c}
      (Finset.mem_singleton_self c) hdP hp hy hsolo
    have hTc := hfixed c (Finset.mem_singleton_self c)
    have hcx : c ≠ T.φ.small := by rw [hsmall]; exact hcd
    have hxT : x ∈ T.φ.cls c := hTc.symm ▸ hx
    have hmissXT : ∀ v ∈ T.φ.cls T.φ.small, ¬ F.graph.Adj x v := by
      rw [hsmall]
      exact fun v hv => hmissX v (hsub hv)
    let V := T.move c x hcx hxT hmissXT (hmove T c x hcx hxT hmissXT)
    have hTV : T.SamePartition V := T.move_same c x hcx hxT hmissXT _
    have hVsmall : V.φ.small = c := rfl
    have hVc : V.φ.cls c = (S.φ.cls c).erase x := by
      change (T.φ.move c x hcx hxT hmissXT).cls c = _
      rw [T.φ.move_cls c x hcx hxT hmissXT c,ite_eq_left rfl,hTc]
    have hTz : neighbors F (T.φ.cls z) y = {w} := (hn z hz hzc).trans hzsolo
    have hwT : w ∈ T.φ.cls z := (Finset.mem_filter.mp (show w ∈ neighbors F (T.φ.cls z) y by
      rw [hTz]; exact Finset.mem_singleton_self w)).1
    have hVz : V.φ.cls z = if z = d then insert x (T.φ.cls z) else T.φ.cls z := by
      change (T.φ.move c x hcx hxT hmissXT).cls z = _
      rw [T.φ.move_cls c x hcx hxT hmissXT z,ite_eq_right hzc,hsmall]
    have hwV : w ∈ V.φ.cls z := by
      rw [hVz]
      split_ifs
      · exact Finset.mem_insert_of_mem hwT
      · exact hwT
    have hzw : z ≠ V.φ.small := by rw [hVsmall]; exact hzc
    have hmissWV : ∀ v ∈ V.φ.cls V.φ.small, ¬ F.graph.Adj w v := by
      rw [hVsmall,hVc]
      exact fun v hv => hmissW v (Finset.mem_of_mem_erase hv)
    let W := V.move z w hzw hwV hmissWV (hmove V z w hzw hwV hmissWV)
    have hVW : V.SamePartition W := V.move_same z w hzw hwV hmissWV _
    have hSW := hT.trans (hTV.trans hVW)
    obtain ⟨v,hv,ha⟩ := W.φ.residual_sees hm y (hSW.B_eq.symm ▸ hy) _ W.φ.small_accessible
    change v ∈ (V.φ.move z w hzw hwV hmissWV).cls z at hv
    rw [V.φ.move_cls z w hzw hwV hmissWV z,ite_eq_left rfl,hVz] at hv
    have hnv : v ∉ T.φ.cls z := by
      intro hn
      have hmem : v ∈ neighbors F (T.φ.cls z) y := Finset.mem_filter.mpr ⟨hn,ha⟩
      rw [hTz] at hmem
      exact (Finset.mem_erase.mp hv).1 (Finset.mem_singleton.mp hmem)
    by_cases hzd : z = d
    · rw [ite_eq_left hzd] at hv
      have he := (Finset.mem_insert.mp (Finset.mem_of_mem_erase hv)).resolve_right hnv
      exact ⟨hzd.symm,he ▸ ha⟩
    · rw [ite_eq_right hzd] at hv
      exact (hnv (Finset.mem_of_mem_erase hv)).elim
  have harc' (d : Fin k) (hd : d ∈ S.φ.accessible) (ha : S.φ.Arc c d) : d = z := by
    obtain ⟨hne,x,hx,hmiss⟩ := ha
    exact (harc d hd hne x hx hmiss).1
  have hmem : R.members = {c} := by
    ext d
    rw [Finset.mem_singleton]
    refine ⟨?_,fun he => he.symm ▸ hc⟩
    intro hd
    by_contra hne
    obtain ⟨f,_,hcf,_⟩ := Directed.first_avoiding_source _ (R.strong c hc d hd) (Ne.symm hne)
    exact hnz ((harc' f (R.accessible hcf.2.1) hcf.2.2) ▸ hcf.2.1)
  obtain ⟨d,hd,hde⟩ := R.has_exit
  have he : d = c := by simpa [hmem] using hd
  have hze : z = R.exit := (harc' R.exit R.exit_accessible (he ▸ hde)).symm
  exact ⟨hze,hmem,harc⟩

theorem exceptional_sees_nonlight (hm : Minimal k s F) (S : State F k s)
    (hmove : MovePreservation (F := F) (k := k) (s := s))
    (R : SingleExit S) (c : Fin k) (hc : c ∈ R.members)
    {y : F.Vertex} (hy : y ∈ S.φ.exceptional c) :
    R.members = {c} ∧ ∀ x ∈ S.φ.nonlight c,
      F.graph.Adj y x ∧ ∀ v ∈ S.φ.cls R.exit, ¬ F.graph.Adj x v := by
  obtain ⟨hyB,htwo,hres,w,hw,hyw,hmissW⟩ := Finset.mem_filter.mp hy
  obtain ⟨z,hz,hwcol⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  have hwz : w ∈ S.φ.cls z := by simpa [Almost.cls,fiber] using hwcol
  have hzc : z ≠ c := fun he => (Finset.mem_sdiff.mp hw).2 (he ▸ hwz)
  obtain ⟨hze,hR,harc⟩ := S.exceptional_routes hm hmove R c hc hyB htwo hres z hz hzc hwz hyw hmissW
  refine ⟨hR,?_⟩
  intro x hx
  obtain ⟨hxC,d,hd,hdc,hmissX⟩ := Finset.mem_filter.mp
    (S.φ.nonlight_sub_movable hm c (R.accessible hc) hx)
  have ⟨hdz,hax⟩ := harc d hd hdc.symm x hxC hmissX
  exact ⟨hax,hdz.trans hze ▸ hmissX⟩

end State

end
end ChenLihWu.Certificate
