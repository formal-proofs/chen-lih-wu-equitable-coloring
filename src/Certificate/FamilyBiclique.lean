module

public import Certificate.FamilySize
public import Certificate.PairReturn

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open Relation

namespace State

variable {F : FiniteGraph} {k s : ℕ}

/-- Corollary 5.2's biclique with one vertex from the small class and
two from each of (b) full accessible classes. Only the small-class
vertex may see the remainder of these classes and the residual side. -/
structure FamilyBiclique (S : State F k s) where
  classes : Finset (Fin k)
  accessible : classes ⊆ S.φ.accessible
  full : S.φ.small ∉ classes
  classes_card : classes.card = S.φ.b
  selected : Finset F.Vertex
  supported : ∀ x ∈ selected, ∃ c ∈ classes, x ∈ S.φ.cls c
  pairs : ∀ c ∈ classes, (selected ∩ S.φ.cls c).card = 2
  residual : Finset F.Vertex
  residual_sub : residual ⊆ S.φ.B
  residual_card : residual.card = 2*S.φ.b+1
  residual_independent : Independent F residual
  smallVertex : F.Vertex
  small_mem : smallVertex ∈ S.φ.cls S.φ.small
  small_complete : ∀ y ∈ residual, F.graph.Adj smallVertex y
  residual_neighbors : ∀ x ∈ selected, neighbors F S.φ.B x = residual
  misses_classes : ∀ x ∈ selected, ∀ c ∈ insert S.φ.small classes,
    ∀ z ∈ S.φ.cls c, ¬ F.graph.Adj x z
  balanced_remainder : (F.induced (S.φ.B \ residual)).Equitable S.φ.b

/-- If a vertex already sees all of `X` and one vertex of each disjoint color in `J`,
these neighbors exhaust its degree as soon as their number reaches `k`. -/
theorem saturated_neighbors_of_classes (hm : Minimal k s F) (S : State F k s)
    {y : F.Vertex} {X : Finset F.Vertex} {J : Finset (Fin k)}
    (hX : ∀ x ∈ X, F.graph.Adj y x)
    (hsee : ∀ c ∈ J, ∃ x ∈ S.φ.cls c, F.graph.Adj y x)
    (hdis : ∀ x ∈ X, ∀ c ∈ J, x ∉ S.φ.cls c)
    (hsize : k ≤ X.card + J.card) :
    (∀ z, F.graph.Adj y z → z ∈ X ∨ ∃ c ∈ J, z ∈ S.φ.cls c) ∧
    (∀ c ∈ J, (neighbors F (S.φ.cls c) y).card = 1) := by
  classical
  choose w hw ha using fun c : J => hsee c.val c.property
  have hinj : Function.Injective w := fun c d he =>
    Subtype.ext (S.φ.classes_eq_of_mem (hw c) (he.symm ▸ hw d))
  let V := J.attach.image w
  have hXV : Disjoint X V := Finset.disjoint_left.mpr fun x hx hV => by
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hV
    exact hdis _ hx c.val c.property (hw c)
  have hsub : X ∪ V ⊆ neighbors F Finset.univ y := by
    intro z hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hz with hx | hv
    · exact hX z hx
    · obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hv
      exact ha c
  have hN : neighbors F Finset.univ y = X ∪ V := by
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    simpa [Finset.card_union_of_disjoint hXV,V,Finset.card_image_of_injective _ hinj]
      using (hm.admissible.degree_bound y).trans hsize
  have cases_neighbor {z : F.Vertex} (hz : F.graph.Adj y z) : z ∈ X ∨ z ∈ V :=
    Finset.mem_union.mp (hN ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
  constructor
  · intro z hz
    rcases cases_neighbor hz with hx | hv
    · exact Or.inl hx
    · obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hv
      exact Or.inr ⟨c.val,c.property,hw c⟩
  · intro c hc
    let d : J := ⟨c,hc⟩
    apply Finset.card_eq_one_iff_existsUnique.mpr
    refine ⟨w d,Finset.mem_filter.mpr ⟨hw d,ha d⟩,?_⟩
    intro z hz
    obtain ⟨hzc,haz⟩ := Finset.mem_filter.mp hz
    rcases cases_neighbor haz with hx | hv
    · exact (hdis z hx c hc hzc).elim
    · obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hv
      exact congrArg w (Subtype.ext (S.φ.classes_eq_of_mem (hw e) hzc))

/-- At a residual vertex, the selected vertices in `M` and the remaining accessible
colors account for every neighbor. -/
theorem neighbor_partition_at_biclique (hm : Minimal k s F) (S : State F k s)
    (M : Finset (Fin k)) (hM : M ⊆ S.φ.accessible) (X : Finset F.Vertex)
    (hXc : X.card = S.φ.b + M.card) (hX : ∀ x ∈ X, ∃ c ∈ M, x ∈ S.φ.cls c)
    (y : F.Vertex) (hy : y ∈ S.φ.B) (hadj : ∀ x ∈ X, F.graph.Adj y x) :
    (∀ c ∈ M, neighbors F (S.φ.cls c) y = X ∩ S.φ.cls c) ∧
    (∀ c ∈ S.φ.accessible \ M, (neighbors F (S.φ.cls c) y).card = 1) ∧
    neighbors F S.φ.B y = ∅ := by
  let J := S.φ.accessible \ M
  have hdis (x : F.Vertex) (hx : x ∈ X) (c : Fin k) (hc : c ∈ J) (hxc : x ∈ S.φ.cls c) : False := by
    obtain ⟨d,hd,hxd⟩ := hX x hx
    exact (Finset.mem_sdiff.mp hc).2 ((S.φ.classes_eq_of_mem hxd hxc) ▸ hd)
  have hsize : k ≤ X.card + J.card := by
    have h : J.card + M.card = S.φ.a := Finset.card_sdiff_add_card_eq_card hM
    have := S.φ.a_add_b
    omega
  obtain ⟨hsplit,hsolo⟩ := S.saturated_neighbors_of_classes hm hadj
    (fun c hc => S.φ.residual_sees hm y hy c (Finset.mem_sdiff.mp hc).1) hdis hsize
  refine ⟨?_,hsolo,?_⟩
  · intro c hc
    ext z
    constructor
    · intro hz
      obtain ⟨hzc,ha⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_inter.mpr ⟨?_,hzc⟩
      rcases hsplit z ha with hx | ⟨d,hd,hzd⟩
      · exact hx
      · exact ((Finset.mem_sdiff.mp hd).2 ((S.φ.classes_eq_of_mem hzc hzd) ▸ hc)).elim
    · intro hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hz).2,hadj z (Finset.mem_inter.mp hz).1⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hzB,ha⟩ := Finset.mem_filter.mp hz
    apply (Finset.mem_sdiff.mp hzB).2
    rcases hsplit z ha with hx | ⟨d,hd,hzd⟩
    · obtain ⟨c,hc,hzc⟩ := hX z hx
      exact S.φ.cls_sub_A c (hM hc) hzc
    · exact S.φ.cls_sub_A d (Finset.mem_sdiff.mp hd).1 hzd

/-- Lemma 6.4 constructs the small-class vertex of the biclique by using
the first arc from the exposed exit towards a family member. -/
theorem family_biclique_of_common_neighbors (hm : Minimal k s F) (S : State F k s)
    (hmove : MovePreservation (F := F) (k := k) (s := s)) (R : SingleExit S)
    (hr : R.members.card = S.φ.b)
    (hreach : ∀ T : State F k s, S.SamePartition T →
      ∀ c ∈ T.φ.accessible, T.φ.Reach T.φ.small c)
    (Q : Finset F.Vertex) (hQ : Q ⊆ S.φ.B) (hQc : Q.card = 2*S.φ.b+1)
    (hneighbors : ∀ x ∈ R.maxResidualVertices, neighbors F S.φ.B x = Q)
    (htwo : ∀ c ∈ R.members, 2 ≤ (S.φ.cls c ∩ R.maxResidualVertices).card) :
    ∃ T : State F k s, S.SamePartition T ∧ Nonempty T.FamilyBiclique := by
  classical
  obtain ⟨T,hST,hTs,hTsub,hfix⟩ := R.expose_exit hmove
  let M := R.members
  have hMs : T.φ.small ∉ M := hTs.symm ▸ R.exit_notMem
  have hMa : M ⊆ T.φ.accessible := fun _ hc => hST.1.symm ▸ R.accessible hc
  have hMc : M.card = T.φ.b := hr.trans hST.b_eq.symm
  have hQT : Q ⊆ T.φ.B := hST.B_eq.symm ▸ hQ
  have hQcT : Q.card = 2*T.φ.b+1 := by rw [hST.b_eq]; exact hQc
  have hchoose (c : M) : ∃ D ⊆ T.φ.cls c.val ∩ R.maxResidualVertices, D.card = 2 := by
    apply Finset.exists_subset_card_eq
    rw [hfix c.val c.property]
    exact htwo c.val c.property
  choose D hD hDc using hchoose
  have hpairDis : (M.attach : Set M).PairwiseDisjoint D := by
    intro c _ d _ hcd
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hcd (Subtype.ext (T.φ.classes_eq_of_mem
      (Finset.mem_inter.mp (hD c hx)).1 (Finset.mem_inter.mp (hD d hy)).1))
  let X := M.attach.biUnion D
  have hXc : X.card = 2*T.φ.b := by
    rw [Finset.card_biUnion hpairDis,Finset.sum_const_nat (fun c _ => hDc c),
      Finset.card_attach,hMc,Nat.mul_comm]
  have hXM (x : F.Vertex) (hx : x ∈ X) : ∃ c ∈ M, x ∈ T.φ.cls c := by
    obtain ⟨c,_,hx⟩ := Finset.mem_biUnion.mp hx
    exact ⟨c.val,c.property,(Finset.mem_inter.mp (hD c hx)).1⟩
  have hXmax : X ⊆ R.maxResidualVertices := by
    intro x hx
    obtain ⟨c,_,hx⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp (hD c hx)).2
  have hXmiss (x : F.Vertex) (hx : x ∈ X) (c : Fin k) (hc : c ∈ insert T.φ.small M)
      (v : F.Vertex) (hv : v ∈ T.φ.cls c) : ¬ F.graph.Adj x v := by
    rw [hTs] at hc
    exact R.max_misses hm (hXmax hx) c hc v (hTsub c hc hv)
  have hXN (x : F.Vertex) (hx : x ∈ X) : neighbors F T.φ.B x = Q := by
    rw [hST.B_eq]
    exact hneighbors x (hXmax hx)
  have hpart (c : Fin k) (hc : c ∈ M) :
      X ∩ T.φ.cls c = D ⟨c,hc⟩ := by
    ext x
    constructor
    · rintro hx
      obtain ⟨e,_,hxe⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).1
      have he : e = ⟨c,hc⟩ := Subtype.ext (T.φ.classes_eq_of_mem
        (Finset.mem_inter.mp (hD e hxe)).1 (Finset.mem_inter.mp hx).2)
      exact he ▸ hxe
    · intro hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨⟨c,hc⟩,Finset.mem_attach _ _,hx⟩,
        (Finset.mem_inter.mp (hD ⟨c,hc⟩ hx)).1⟩
  have hsatur (y : F.Vertex) (hy : y ∈ Q) :=
    T.neighbor_partition_at_biclique hm M hMa X (by rw [hXc,hMc]; omega) hXM y (hQT hy)
      (fun x hx => (Finset.mem_filter.mp ((hXN x hx).symm ▸ hy)).2.symm)
  obtain ⟨c,hc⟩ := R.nonempty
  have hr0 := hreach T hST c (hMa hc)
  have hcs : c ≠ T.φ.small := fun h => hMs (h ▸ hc)
  obtain ⟨d₀,hd₀,hfirst,hrest⟩ := Directed.first_avoiding_source T.φ.Arc hr0 hcs.symm
  have hr' : ReflTransGen (fun a b => b ≠ T.φ.small ∧ T.φ.Arc a b) T.φ.small c :=
    (ReflTransGen.mono (fun _ _ h => h.2) _ _ hrest).head ⟨hd₀,hfirst⟩
  obtain ⟨d,hd,t,ht,⟨_,harc⟩,hprefix,_⟩ :=
    Directed.first_entry_on_route _ (p := (· ∈ M)) hr' hMs hc
  obtain ⟨hdt,w,hwd,hwmiss⟩ := harc
  have hda : d ∈ T.φ.accessible := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,((Finset.mem_filter.mp (hMa ht)).2).head ⟨hdt,w,hwd,hwmiss⟩⟩
  have hpair : (X ∩ T.φ.cls t).card = 2 := (congrArg Finset.card (hpart t ht)).trans (hDc ⟨t,ht⟩)
  obtain ⟨x₁,x₂,hne,hPair⟩ := Finset.card_eq_two.mp hpair
  have h₁ : x₁ ∈ X ∩ T.φ.cls t := hPair.symm ▸ Finset.mem_insert_self _ _
  have h₂ : x₂ ∈ X ∩ T.φ.cls t := hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hx₁ := (Finset.mem_inter.mp h₁).2
  have hx₂ := (Finset.mem_inter.mp h₂).2
  have hret := pair_return_along_witness hmove T (j := T.φ.small) (hMa ht) (fun h => hMs (h ▸ ht))
    (fun h => hMs (h.symm ▸ ht)) hx₁ hx₂ hne
    (hXmiss x₁ (Finset.mem_inter.mp h₁).1 _ (Finset.mem_insert_self _ _))
    (hXmiss x₂ (Finset.mem_inter.mp h₂).1 _ (Finset.mem_insert_self _ _)) hdt hwd hwmiss
    (ReflTransGen.mono (fun _ _ ⟨ha,hb,hsmall,hab⟩ =>
      ⟨fun h => ha (h.symm ▸ ht),fun h => hb (h.symm ▸ ht),hsmall,hab⟩) _ _ hprefix)
  have hwQ (y : F.Vertex) (hy : y ∈ Q) : F.graph.Adj y w := by
    obtain ⟨_,_,V,hTV,hs,hsmall⟩ := hret
    obtain ⟨v,hv,ha⟩ := V.φ.residual_sees hm y (hTV.B_eq.symm ▸ hQT hy)
      V.φ.small V.φ.small_accessible
    rw [hs,hsmall] at hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ha
    · have hvC := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)
      have ha' : v ∈ neighbors F (T.φ.cls t) y := Finset.mem_filter.mpr ⟨hvC,ha⟩
      rw [(hsatur y hy).1 t ht,hPair] at ha'
      rcases Finset.mem_insert.mp ha' with he | he
      · exact ((Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1 he).elim
      · exact ((Finset.mem_erase.mp hv).1 (Finset.mem_singleton.mp he)).elim
  have hdsmall : d = T.φ.small := by
    by_contra hne'
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < Q.card by omega)
    have htS : t ≠ T.φ.small := fun h => hMs (h ▸ ht)
    obtain ⟨A,hTA,hAs,hAt,_,hfixed⟩ := T.move_with_classes hmove htS hx₁
      (hXmiss x₁ (Finset.mem_inter.mp h₁).1 _ (Finset.mem_insert_self _ _))
    have hAd := hfixed d hdt hne'
    have hmiss : ∀ z ∈ A.φ.cls A.φ.small, ¬ F.graph.Adj w z := by
      rw [hAs,hAt]
      exact fun z hz => hwmiss z (Finset.mem_of_mem_erase hz)
    have hsolo : (neighbors F (A.φ.cls d) y).card = 1 := by
      rw [hAd]
      exact (hsatur y hy).2.1 d (Finset.mem_sdiff.mpr ⟨hda,hd⟩)
    exact A.legal_move_misses_solo hm hmove (hTA.B_eq.symm ▸ hQT hy) d w
      (hAs.symm ▸ hdt) (hAd.symm ▸ hwd) hmiss hsolo (hwQ y hy)
  have hQind : Independent F Q := by
    intro y hy z hz ha
    have hz' : z ∈ neighbors F T.φ.B y := Finset.mem_filter.mpr ⟨hQT hz,ha⟩
    exact Finset.notMem_empty _ ((hsatur y hy).2.2 ▸ hz')
  have hbalance : (F.induced (T.φ.B \ Q)).Equitable T.φ.b :=
    T.equitable_of_subset_residual hm Finset.sdiff_subset
  exact ⟨T,hST,⟨⟨M,hMa,hMs,hMc,X,hXM,fun c hc => (congrArg Finset.card (hpart c hc)).trans
    (hDc ⟨c,hc⟩),Q,hQT,hQcT,hQind,w,hdsmall ▸ hwd,fun y hy => (hwQ y hy).symm,
    hXN,hXmiss,hbalance⟩⟩⟩

end State

end
end ChenLihWu.Certificate
