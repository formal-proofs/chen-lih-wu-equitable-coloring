module

public import Certificate.SoloOverlap

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

namespace FiniteGraph

variable {F : FiniteGraph} {f : F.graph.Coloring (Fin 5)}

/-- Two overlapping four-cliques, with their shared pair in the middle. -/
structure FiveFork (F : FiniteGraph) (L P R : Finset F.Vertex) : Prop where
  left_card : L.card = 2
  center_card : P.card = 2
  right_card : R.card = 2
  left_center : Disjoint L P
  center_right : Disjoint P R
  left_right : Disjoint L R
  left_clique : Clique F (L ∪ P)
  right_clique : Clique F (P ∪ R)
  misses : ∀ x ∈ L, ∀ y ∈ R, ¬ F.graph.Adj x y

namespace FiveFork

variable {L P R : Finset F.Vertex}

theorem swap (D : F.FiveFork L P R) : F.FiveFork R P L := by
  refine ⟨D.right_card,D.center_card,D.left_card,D.center_right.symm,D.left_center.symm,D.left_right.symm,
    ?_,?_,fun x hx y hy h => D.misses y hy x hx h.symm⟩
  · rw [Finset.union_comm]; exact D.right_clique
  · rw [Finset.union_comm]; exact D.left_clique

theorem between_left (D : F.FiveFork L P R) {x y : F.Vertex} (hx : x ∈ P) (hy : y ∈ L) :
    F.graph.Adj x y :=
  D.left_clique _ (Finset.mem_union_right _ hx) _ (Finset.mem_union_left _ hy)
    (fun e => Finset.disjoint_left.mp D.left_center (e.symm ▸ hy) hx)

theorem between_right (D : F.FiveFork L P R) {x y : F.Vertex} (hx : x ∈ P) (hy : y ∈ R) :
    F.graph.Adj x y := D.swap.between_left hx hy

theorem center_clique (D : F.FiveFork L P R) : Clique F P := fun x hx y hy h =>
  D.left_clique x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy) h

theorem left_is_clique (D : F.FiveFork L P R) : Clique F L := fun x hx y hy h =>
  D.left_clique x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy) h

theorem right_is_clique (D : F.FiveFork L P R) : Clique F R := D.swap.left_is_clique

theorem neighbors_center (D : F.FiveFork L P R) (G : F.SoloRegular f) {x : F.Vertex} (hx : x ∈ P) :
    neighbors F Finset.univ x = P.erase x ∪ (L ∪ R) := by
  classical
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro v hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hv with hp | hx'
    · exact D.center_clique _ hx _ (Finset.mem_of_mem_erase hp) (Finset.mem_erase.mp hp).1.symm
    · exact (Finset.mem_union.mp hx').elim (D.between_left hx) (D.between_right hx)
  · have hdis : Disjoint (P.erase x) (L ∪ R) := Finset.disjoint_union_right.mpr
      ⟨D.left_center.symm.mono_left (Finset.erase_subset _ _),D.center_right.mono_left (Finset.erase_subset _ _)⟩
    rw [G.degree,Finset.card_union_of_disjoint hdis,Finset.card_union_of_disjoint D.left_right,
      Finset.card_erase_of_mem hx,D.center_card,D.left_card,D.right_card]

theorem equal_or_disjoint (G : F.SoloRegular f) (D : F.FiveFork L P R)
    {L' P' R' : Finset F.Vertex} (D' : F.FiveFork L' P' R') : P = P' ∨ Disjoint P P' := by
  classical
  by_cases h : Disjoint P P'
  · exact Or.inr h
  · obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp h
    left
    have hleft : P' ⊆ P := by
      intro y hy
      by_contra hy'
      have hxy : x ≠ y := fun h => hy' (h ▸ hx)
      have hyN : y ∈ neighbors F Finset.univ x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,D'.center_clique _ hx' _ hy hxy⟩
      rw [D.neighbors_center G hx] at hyN
      have h : y ∈ L ∪ R := (Finset.mem_union.mp hyN).resolve_left (fun h => hy' (Finset.mem_of_mem_erase h))
      have match_external (z : F.Vertex) (hz : F.graph.Adj x z) (hn : z ≠ y) : F.graph.Adj y z := by
        have hzN : z ∈ neighbors F Finset.univ x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
        rw [D'.neighbors_center G hx'] at hzN
        rcases Finset.mem_union.mp hzN with hp | h'
        · have he : P' = {x,y} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hx',Finset.singleton_subset_iff.mpr hy⟩)
            (by rw [D'.center_card]; simp [hxy])).symm
          rw [he] at hp
          exact ((Finset.mem_insert.mp (Finset.mem_of_mem_erase hp)).elim
            (Finset.mem_erase.mp hp).1 (fun e => hn (Finset.mem_singleton.mp e))).elim
        · exact (Finset.mem_union.mp h').elim (D'.between_left hy) (D'.between_right hy)
      rcases Finset.mem_union.mp h with hL | hR
      · obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < R.card by rw [D.right_card]; decide)
        exact D.misses y hL z hz (match_external z (D.between_right hx hz)
          (fun e => Finset.disjoint_left.mp D.left_right (e ▸ hL) hz))
      · obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < L.card by rw [D.left_card]; decide)
        exact D.misses z hz y hR (match_external z (D.between_left hx hz)
          (fun e => Finset.disjoint_left.mp D.left_right hz (e ▸ hR))).symm
    exact (Finset.eq_of_subset_of_card_le hleft (by rw [D'.center_card,D.center_card])).symm

private theorem same_across_nonadjacent_pair (D : F.FiveFork L P R) :
    ∃ x ∈ L, ∃ y ∈ R, f x = f y := by
  classical
  have hinjP : Set.InjOn f (P : Set F.Vertex) := fun x hx y hy h =>
    Classical.byContradiction (fun hn => f.valid (D.center_clique _ hx _ hy hn) h)
  have hdis : Disjoint ((L ∪ R).image f) (P.image f) := by
    apply Finset.disjoint_left.mpr
    intro c hc hc'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hc'
    exact f.valid ((Finset.mem_union.mp hx).elim (D.between_left hv) (D.between_right hv)) he
  have h₁ := Finset.card_le_card (Finset.subset_univ ((L ∪ R).image f ∪ P.image f))
  rw [Finset.card_union_of_disjoint hdis,Finset.card_image_iff.mpr hinjP,D.center_card,Finset.card_univ,
    Fintype.card_fin] at h₁
  by_contra! hn
  have hinj : Set.InjOn f ((L ∪ R : Finset F.Vertex) : Set F.Vertex) := by
    intro x hx y hy he
    by_contra h
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact f.valid (D.left_is_clique _ hx _ hy h) he
    · exact hn x hx y hy he
    · exact hn y hy x hx he.symm
    · exact f.valid (D.right_is_clique _ hx _ hy h) he
  rw [Finset.card_image_iff.mpr hinj,Finset.card_union_of_disjoint D.left_right,D.left_card,D.right_card] at h₁
  omega

/-- The next pair extends the overlapping-clique configuration. -/
theorem extend_left (D : F.FiveFork L P R) (H : F.UniformNoNear 5 s)
    (hd : maximumDegree F.graph ≤ 5) (hf : ∀ i, colorClassSize f i = s) (G : F.SoloRegular f) :
    ∃ A, F.FiveFork A L P := by
  classical
  obtain ⟨x,hx,b,hb,hxb⟩ := D.same_across_nonadjacent_pair (f := f)
  obtain ⟨y,hy,hxy⟩ := Finset.exists_mem_ne (s := L) (show 1 < L.card by rw [D.left_card]; decide) x
  have hyx : y ≠ x := hxy
  have hL : L = {x,y} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩)
    (by rw [D.left_card]; simp [hyx.symm])).symm
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp (show 1 < P.card by rw [D.center_card]; decide)
  have hP : P = {u,v} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hu,Finset.singleton_subset_iff.mpr hv⟩)
    (by rw [D.center_card]; simp [huv])).symm
  have solo_one (a : F.Vertex) (ha : a ∈ L ∪ R) :
      F.SoloArc f a u ∨ F.SoloArc f a v :=
    H.one_solo_of_two_colors hd f hf
      ((Finset.mem_union.mp ha).elim (D.between_left hu) (D.between_right hu)).symm
      ((Finset.mem_union.mp ha).elim (D.between_left hv) (D.between_right hv)).symm
      (f.valid (D.center_clique _ hu _ hv huv))
  have no_both (a : F.Vertex) (ha : a ∈ L) (d : F.Vertex) (h : F.SoloArc f a d)
      (h' : F.SoloArc f b d) : False :=
    D.misses a ha b hb (G.in_clique d _ (mem_soloIn.mpr h) _ (mem_soloIn.mpr h')
      (fun e => Finset.disjoint_left.mp D.left_right (e ▸ ha) hb))
  have hnS : ∃ d ∈ P, ∀ a ∈ L, ¬ F.SoloArc f a d := by
    rcases solo_one b (Finset.mem_union_right _ hb) with h | h
    · exact ⟨u,hu,fun a ha he => no_both a ha u he h⟩
    · exact ⟨v,hv,fun a ha he => no_both a ha v he h⟩
  obtain ⟨d,hdP,hD⟩ := hnS
  have hxy_adj := D.left_is_clique _ hx _ hy hyx.symm
  have hyxS : F.SoloArc f y x := by
    by_contra he
    exact f.valid (D.between_left hdP hx)
      (G.non_solo_eq y d x (D.between_left hdP hy).symm hxy_adj.symm (hD y hy) he)
  let A := neighbors F Finset.univ x \ (L ∪ (P ∪ R))
  have hLx : L.erase x = {y} := by rw [hL,Finset.erase_insert (by simp [hyx.symm])]
  have hN : neighbors F Finset.univ x ∩ (L ∪ (P ∪ R)) = {y} ∪ P := by
    ext z
    constructor
    · intro hz
      obtain ⟨hn,hu⟩ := Finset.mem_inter.mp hz
      have ha := (Finset.mem_filter.mp hn).2
      rcases Finset.mem_union.mp hu with hu | hu
      · exact Finset.mem_union_left P (hLx ▸ Finset.mem_erase.mpr ⟨ha.ne.symm,hu⟩)
      · exact (Finset.mem_union.mp hu).elim (Finset.mem_union_right _)
          (fun hr => (D.misses x hx z hr ha).elim)
    · intro hz
      apply Finset.mem_inter.mpr
      rcases Finset.mem_union.mp hz with hz | hz
      · have e := Finset.mem_singleton.mp hz
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm ▸ hxy_adj⟩,
          Finset.mem_union_left _ (e.symm ▸ hy)⟩
      · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(D.between_left hz hx).symm⟩,
          Finset.mem_union_right _ (Finset.mem_union_left _ hz)⟩
  have hAc : A.card = 2 := by
    have hh := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left : neighbors F Finset.univ x ∩ (L ∪ (P ∪ R)) ⊆ neighbors F Finset.univ x)
    rw [show neighbors F Finset.univ x \ (neighbors F Finset.univ x ∩ (L ∪ (P ∪ R))) = A by
      ext a; simp [A], hN,Finset.card_union_of_disjoint
        (D.left_center.mono_left (Finset.singleton_subset_iff.mpr hy)),Finset.card_singleton,
      D.center_card,G.degree] at hh
    omega
  have hXP (z : F.Vertex) (hz : z ∈ P) : ¬ F.SoloArc f z x :=
    fun hs => Finset.disjoint_left.mp D.left_right (hs.2 b (D.between_right hz hb) hxb.symm ▸ hx) hb
  have hsub : F.soloIn f x ⊆ insert y A := by
    intro z hz
    have hs := mem_soloIn.mp hz
    have hzn : z ∈ neighbors F Finset.univ x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs.adj.symm⟩
    by_cases h : z ∈ L ∪ (P ∪ R)
    · have hmem : z ∈ {y} ∪ P := hN ▸ Finset.mem_inter.mpr ⟨hzn,h⟩
      exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp
        ((Finset.mem_union.mp hmem).resolve_right (fun hip => hXP z hip hs))))
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hzn,h⟩)
  have hyA : y ∉ A := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hy)
  have hine : F.soloIn f x = insert y A := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_insert_of_notMem hyA,hAc,G.in_card])
  have hAin : A ⊆ F.soloIn f x := by rw [hine]; exact Finset.subset_insert _ _
  have hdis (X : Finset F.Vertex) (hX : X ⊆ L ∪ (P ∪ R)) : Disjoint A X :=
    Finset.disjoint_sdiff.symm.mono_right hX
  have hAr : Disjoint A L := hdis _ Finset.subset_union_left
  have hAp : Disjoint A P := hdis _ (Finset.subset_union_left.trans Finset.subset_union_right)
  have hAcl : Clique F (A ∪ L) := by
    intro z hz w hw h
    rcases Finset.mem_union.mp hz with hz | hz <;> rcases Finset.mem_union.mp hw with hw | hw
    · exact G.in_clique x z (hAin hz) w (hAin hw) h
    · rw [hL,Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (mem_soloIn.mp (hAin hz)).adj
      · exact G.in_clique x z (hAin hz) _ (mem_soloIn.mpr hyxS) h
    · rw [hL,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (mem_soloIn.mp (hAin hw)).adj.symm
      · exact G.in_clique x _ (mem_soloIn.mpr hyxS) w (hAin hw) h
    · exact D.left_is_clique _ hz _ hw h
  refine ⟨A,⟨hAc,D.left_card,D.center_card,hAr,D.left_center,hAp,hAcl,D.left_clique,?_⟩⟩
  intro z hz w hw ha
  have hn : z ∈ neighbors F Finset.univ w := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha.symm⟩
  rw [D.neighbors_center G hw] at hn
  exact (Finset.mem_sdiff.mp hz).2 (by
    rcases Finset.mem_union.mp hn with h | h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_of_mem_erase h))
    · exact (Finset.mem_union.mp h).elim (Finset.mem_union_left _)
        (fun hr => Finset.mem_union_right _ (Finset.mem_union_right _ hr)))

theorem extend_right (D : F.FiveFork L P R) (H : F.UniformNoNear 5 s)
    (hd : maximumDegree F.graph ≤ 5) (hf : ∀ i, colorClassSize f i = s) (G : F.SoloRegular f) :
    ∃ A, F.FiveFork P R A := by
  obtain ⟨A,hA⟩ := D.swap.extend_left H hd hf G
  exact ⟨A,hA.swap⟩

end FiveFork

theorem CliqueOverlap.fork {D : F.CliqueOverlap 5} (G : F.SoloRegular f)
    (hNo : ∀ Q : Finset F.Vertex, Clique F Q → Q.card ≠ 5) :
    F.FiveFork (D.left \ D.right) (D.left ∩ D.right) (D.right \ D.left) := by
  classical
  obtain ⟨_,hI,hm⟩ := D.five G (by decide) hNo
  have hL : (D.left \ D.right) ∪ (D.left ∩ D.right) = D.left := by ext v; simp
  have hR : (D.left ∩ D.right) ∪ (D.right \ D.left) = D.right := by ext v; simp; tauto
  have hLD : Disjoint (D.left \ D.right) (D.left ∩ D.right) :=
    Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp h').2
  have hRD : Disjoint (D.left ∩ D.right) (D.right \ D.left) :=
    Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 (Finset.mem_inter.mp h).1
  have hL' := Finset.card_union_of_disjoint hLD
  have hR' := Finset.card_union_of_disjoint hRD
  rw [hL,hI,D.left_card] at hL'
  rw [hR,hI,D.right_card] at hR'
  refine ⟨by omega,hI,by omega,hLD,hRD,?_,hL.symm ▸ D.left_clique,hR.symm ▸ D.right_clique,hm⟩
  exact Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp h').1

end FiniteGraph

end
end ChenLihWu.Certificate
