module

public import Certificate.OneMatching
public import Certificate.ResidualCliques
public import Certificate.SparseExtension

@[expose] public section

namespace ChenLihWu.Certificate.State

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open scoped BigOperators

variable {F : FiniteGraph} {k s : ℕ}

private theorem neighbors_union_le (P Q : Finset F.Vertex) (v : F.Vertex) :
    (neighbors F (P ∪ Q) v).card ≤ (neighbors F P v).card + (neighbors F Q v).card := by
  simp only [neighbors,Finset.filter_union]
  exact Finset.card_union_le _ _

/-- The induction in the complement-coloring step of Lemma 6.8. Remove a
punctured clique and a light vertex together, preserving the block count. -/
private theorem color_with_sparse_blocks (S : State F k s) (hb : 2 ≤ S.φ.b)
    (P N : Finset F.Vertex) (blocks : Finset (Finset F.Vertex))
    (hPB : P ⊆ S.φ.B) (hdis : Disjoint P N)
    (hP : ∀ x ∈ P, (neighbors F P x).card ≤ S.φ.b)
    (hN : ∀ x ∈ N, (neighbors F (P ∪ N) x).card < S.φ.b)
    (hpair : (blocks : Set (Finset F.Vertex)).PairwiseDisjoint id)
    (hcount : blocks.card = N.card)
    (hblock : ∀ K ∈ blocks, K ⊆ P ∧ K.card + 1 = S.φ.b ∧
      (∀ x ∈ K, (neighbors F (P ∪ N) x).card ≤ S.φ.b) ∧
      (∑ x ∈ K, (neighbors F (P \ K) x).card) ≤ if S.φ.b = 2 then 0 else 1) :
    (F.induced (P ∪ N)).Equitable S.φ.b := by
  by_cases hmax : ∀ x ∈ P, (neighbors F (P ∪ N) x).card ≤ S.φ.b
  · apply S.good
    · intro x hx
      exact (Finset.mem_union.mp hx).elim (hmax x) fun h => (hN x h).le
    · intro x hx hn
      exact hN x ((Finset.mem_union.mp hx).resolve_left fun h => hn (hPB h))
  push Not at hmax
  obtain ⟨y,hy,hydeg⟩ := hmax
  have hex : ∃ v ∈ N, F.graph.Adj y v := by
    by_contra! hn
    have hs : neighbors F (P ∪ N) y ⊆ neighbors F P y := by
      intro v hv
      obtain ⟨hv,hav⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨(Finset.mem_union.mp hv).resolve_right (fun he => hn v he hav),hav⟩
    exact (not_le_of_gt hydeg) ((Finset.card_le_card hs).trans (hP y hy))
  obtain ⟨w,hw,hyw⟩ := hex
  let Z := blocks.biUnion id
  have hZ : Z ⊆ P := by
    intro x hx
    obtain ⟨K,hK,hxK⟩ := Finset.mem_biUnion.mp hx
    exact (hblock K hK).1 hxK
  have hyZ : y ∉ Z := by
    intro he
    obtain ⟨K,hK,hyK⟩ := Finset.mem_biUnion.mp he
    exact (not_le_of_gt hydeg) ((hblock K hK).2.2.1 y hyK)
  have hZlt : (neighbors F Z w).card < (neighbors F (P ∪ N) w).card := by
    have hin : y ∈ neighbors F (P ∪ N) w := Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ hy,hyw.symm⟩
    have hout : y ∉ neighbors F Z w := fun h => hyZ (Finset.mem_filter.mp h).1
    have hsub : neighbors F Z w ⊆ neighbors F (P ∪ N) w :=
      Finset.filter_subset_filter (F.graph.Adj w) (hZ.trans Finset.subset_union_left)
    have hle := Finset.card_le_card (Finset.insert_subset hin hsub)
    rwa [Finset.card_insert_of_notMem hout,← Nat.lt_iff_add_one_le] at hle
  have ht : (∑ K ∈ blocks, ∑ x ∈ K, (neighbors F N x).card) <
      blocks.card * (S.φ.b - 1) := by
    calc
      _ = ∑ x ∈ Z, (neighbors F N x).card := by
        exact (Finset.sum_biUnion hpair).symm
      _ = ∑ x ∈ N, (neighbors F Z x).card := edge_count F Z N
      _ < ∑ x ∈ N, (neighbors F (P ∪ N) x).card :=
        Finset.sum_lt_sum (fun x _ => count_neighbors_mono (hZ.trans Finset.subset_union_left) x)
          ⟨w,hw,hZlt⟩
      _ ≤ ∑ _x ∈ N, (S.φ.b - 1) := Finset.sum_le_sum fun x hx => Nat.le_sub_one_of_lt (hN x hx)
      _ = blocks.card * (S.φ.b - 1) := by
        rw [hcount]
        exact Finset.sum_const_nat fun _ _ => rfl
  obtain ⟨K,hK,hfew⟩ : ∃ K ∈ blocks, (∑ x ∈ K, (neighbors F N x).card) < S.φ.b - 1 := by
    by_contra! h
    have hle := Finset.sum_le_sum h
    rw [Finset.sum_const,nsmul_eq_mul] at hle
    exact (not_le_of_gt ht) hle
  obtain ⟨hKP,hKcard,_,hKboundary⟩ := hblock K hK
  obtain ⟨v,hv,hbudget⟩ : ∃ v ∈ N, (∑ x ∈ K, (neighbors F (N.erase v) x).card) +
        (if S.φ.b = 2 then 0 else 1) < K.card := by
    by_cases hsee : ∃ v ∈ N, ∃ x ∈ K, F.graph.Adj x v
    · obtain ⟨v,hv,x,hx,hxv⟩ := hsee
      refine ⟨v,hv,?_⟩
      have hdrop : (∑ x ∈ K, (neighbors F (N.erase v) x).card) <
          ∑ x ∈ K, (neighbors F N x).card := by
        apply Finset.sum_lt_sum (fun y _ => count_neighbors_mono (Finset.erase_subset v N) y)
        refine ⟨x,hx,?_⟩
        rw [show neighbors F (N.erase v) x = (neighbors F N x).erase v by
          ext u
          simp only [neighbors,Finset.mem_filter,Finset.mem_erase]
          tauto]
        exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨hv,hxv⟩)
      by_cases he : S.φ.b = 2 <;> simp only [he,ite_true,ite_false] <;> omega
    · refine ⟨w,hw,?_⟩
      have hn (x : F.Vertex) (hx : x ∈ K) : neighbors F (N.erase w) x = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨hu,ha⟩ := Finset.mem_filter.mp hu
        exact hsee ⟨u,Finset.mem_of_mem_erase hu,x,hx,ha⟩
      have hzero : (∑ x ∈ K, (neighbors F (N.erase w) x).card) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [hn x hx,Finset.card_empty]
      rw [hzero]
      by_cases he : S.φ.b = 2 <;> simp only [he,ite_true,ite_false] <;> omega
  let P' := P \ K
  let N' := N.erase v
  let R := P' ∪ N'
  have hPsub : P' ⊆ P := Finset.sdiff_subset
  have hNsub : N' ⊆ N := Finset.erase_subset v N
  have hRsub : R ⊆ P ∪ N := Finset.union_subset_union hPsub hNsub
  have hcount' : (blocks.erase K).card = N'.card := by
    rw [Finset.card_erase_of_mem hK,show N' = N.erase v from rfl,Finset.card_erase_of_mem hv,hcount]
  have hblock' (L : Finset F.Vertex) (hL : L ∈ blocks.erase K) :
      L ⊆ P' ∧ L.card + 1 = S.φ.b ∧
        (∀ x ∈ L, (neighbors F R x).card ≤ S.φ.b) ∧
        (∑ x ∈ L, (neighbors F (P' \ L) x).card) ≤ if S.φ.b = 2 then 0 else 1 := by
    obtain ⟨hne,hL⟩ := Finset.mem_erase.mp hL
    obtain ⟨hLP,hLc,hdeg,hboundary⟩ := hblock L hL
    have hLK : Disjoint L K := hpair hL hK hne
    refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨hLP hx,fun hk => Finset.disjoint_left.mp hLK hx hk⟩,
      hLc,fun x hx => (count_neighbors_mono hRsub x).trans (hdeg x hx),?_⟩
    exact (Finset.sum_le_sum (fun x _ => count_neighbors_mono (Finset.sdiff_subset_sdiff_left L hPsub) x)).trans
      hboundary
  have heq := color_with_sparse_blocks S hb P' N' (blocks.erase K) (hPsub.trans hPB)
    (hdis.mono hPsub hNsub) (fun x hx => (count_neighbors_mono hPsub x).trans (hP x (hPsub hx)))
    (fun x hx => (count_neighbors_mono hRsub x).trans_lt (hN x (hNsub hx)))
    (fun _ hL _ hJ hne => hpair (Finset.mem_of_mem_erase hL) (Finset.mem_of_mem_erase hJ) hne)
    hcount' hblock'
  have hvK : v ∉ K := fun he => Finset.disjoint_left.mp hdis (hKP he) hv
  have hd : Disjoint R (insert v K) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    change x ∈ P' ∪ N' at hx
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_insert.mp hx' with he | hx'
    · exact Finset.disjoint_left.mp hdis (hPsub hx) (he.symm ▸ hv)
    · exact (Finset.mem_sdiff.mp hx).2 hx'
    · exact (Finset.mem_erase.mp hx).1 he
    · exact Finset.disjoint_left.mp hdis (hKP hx') (hNsub hx)
  have hbound : (∑ x ∈ K, (neighbors F R x).card) < K.card := by
    have hle := Finset.sum_le_sum (s := K) (fun x _ => neighbors_union_le P' N' x)
    rw [Finset.sum_add_distrib] at hle
    change (∑ x ∈ K, (neighbors F R x).card) ≤ _ at hle
    change (∑ x ∈ K, (neighbors F N' x).card) + (if S.φ.b = 2 then 0 else 1) < K.card at hbudget
    change (∑ x ∈ K, (neighbors F P' x).card) ≤ (if S.φ.b = 2 then 0 else 1) at hKboundary
    omega
  have hJ : R ∪ insert v K = P ∪ N := by
    ext x
    have hxp : x ∈ K → x ∈ P := fun hx => hKP hx
    have hxv : x = v → x ∈ N := fun h => h.symm ▸ hv
    simp only [R,P',N',Finset.mem_union,Finset.mem_insert,Finset.mem_erase,Finset.mem_sdiff]
    tauto
  rw [← hJ]
  exact extend_equitable_over_clique R K v hd hvK hKcard
    ((count_neighbors_mono hRsub v).trans_lt (hN v hv)) hbound heq
termination_by blocks.card
decreasing_by exact Finset.card_erase_lt_of_mem hK

/-- Color the residual complement of a solo-free Hall defect using the
punctured cliques of Lemma 6.8. -/
theorem sparse_clique_complement (hm : Minimal k s F) (S : State F k s)
    (c : Fin k) (hc : c ∈ S.φ.accessible) (hb : 2 ≤ S.φ.b)
    (blocks : Finset (Finset F.Vertex))
    (hblocks : ResidualCliqueFamily F S.φ.b S.φ.B blocks)
    (U N V : Finset F.Vertex) (hUB : U ⊆ S.φ.B) (hI : Independent F U)
    (hVU : V ⊆ U) (hcover : ∀ u ∈ V, ∃ Q ∈ blocks, u ∈ Q)
    (hNL : N ⊆ S.φ.light c) (hcard : N.card ≤ V.card)
    (htwo : ∀ x ∈ N, 2 ≤ (neighbors F U x).card) :
    (F.induced ((S.φ.B \ U) ∪ N)).Equitable S.φ.b := by
  classical
  let B := S.φ.B
  let C := S.φ.cls c
  let P := B \ U
  have hNC : N ⊆ C := hNL.trans (Finset.filter_subset _ _)
  have hNB : Disjoint B N := Finset.disjoint_left.mpr
    (fun _ hB hN => (Finset.mem_sdiff.mp hB).2 (S.φ.cls_sub_A c hc (hNC hN)))
  obtain ⟨T,hTV,hTcard⟩ := Finset.exists_subset_card_eq hcard
  have hTU := hTV.trans hVU
  choose Q hQ hmem using (fun u : {u // u ∈ T} => hcover u.val (hTV u.property))
  let K (u : {u // u ∈ T}) := (Q u).erase u.val
  have hKcard (u : {u // u ∈ T}) : (K u).card + 1 = S.φ.b := by
    rw [show K u = (Q u).erase u.val from rfl,Finset.card_erase_of_mem (hmem u),
      (hblocks.2 _ (hQ u)).2.1]
    omega
  have hQinj : Function.Injective Q := by
    intro u w he
    obtain ⟨_,_,hcl,_⟩ := hblocks.2 _ (hQ u)
    apply Subtype.ext
    by_contra hn
    exact hI u.val (hTU u.property) w.val (hTU w.property)
      (hcl u.val (hmem u) w.val (he.symm ▸ hmem w) hn)
  have hKdis {u w : {u // u ∈ T}} (hne : u ≠ w) : Disjoint (K u) (K w) :=
    (hblocks.1 (hQ u) (hQ w) (fun he => hne (hQinj he))).mono
      (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hKinj : Function.Injective K := by
    intro u w he
    by_contra hn
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (K u).card by have := hKcard u; omega)
    exact Finset.disjoint_left.mp (hKdis hn) hx (he ▸ hx)
  let blocks' := T.attach.image K
  have hpair : (blocks' : Set (Finset F.Vertex)).PairwiseDisjoint id := by
    intro L hL M hM hne
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hM
    exact hKdis (fun he => hne (congrArg K he))
  have hcount : blocks'.card = N.card := by
    rw [show blocks' = T.attach.image K from rfl,Finset.card_image_of_injective _ hKinj,
      Finset.card_attach,hTcard]
  have hNP (x : F.Vertex) (hx : x ∈ N) : (neighbors F (P ∪ N) x).card < S.φ.b := by
    have hsub : neighbors F (P ∪ N) x ⊆ neighbors F B x \ neighbors F U x := by
      intro y hy
      obtain ⟨hy,ha⟩ := Finset.mem_filter.mp hy
      have hyP := (Finset.mem_union.mp hy).resolve_right
        (fun he => S.φ.cls_independent c x (hNC hx) y (hNC he) ha)
      obtain ⟨hyB,hyU⟩ := Finset.mem_sdiff.mp hyP
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hyB,ha⟩,
        fun he => hyU (Finset.mem_filter.mp he).1⟩
    have hsum : (neighbors F B x \ neighbors F U x).card + (neighbors F U x).card =
        (neighbors F B x).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ hUB)
    have hdeg : (neighbors F B x).card ≤ S.φ.b + 1 := (Finset.mem_filter.mp (hNL hx)).2
    have hle := Finset.card_le_card hsub
    have hlo := htwo x hx
    omega
  apply color_with_sparse_blocks S hb P N blocks' Finset.sdiff_subset (hNB.mono_left Finset.sdiff_subset)
    (fun x hx => (count_neighbors_mono Finset.sdiff_subset x).trans
      (S.φ.residual_degree hm x (Finset.mem_sdiff.mp hx).1))
    hNP hpair hcount
  intro L hL
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hL
  obtain ⟨hQB,_,hcl,hboundary⟩ := hblocks.2 _ (hQ u)
  have hKsub : K u ⊆ Q u := Finset.erase_subset _ _
  have hKP : K u ⊆ P := by
    intro x hx
    obtain ⟨hne,hxQ⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_sdiff.mpr ⟨hQB hxQ,fun hxU =>
      hI x hxU u.val (hTU u.property) (hcl x hxQ u.val (hmem u) hne)⟩
  refine ⟨hKP,hKcard u,?_,?_⟩
  · intro x hx
    have hxB : x ∈ B := hQB (hKsub hx)
    have huB : u.val ∈ B := hUB (hTU u.property)
    have hadj := hcl x (hKsub hx) u.val (hmem u) (Finset.mem_erase.mp hx).1
    have hsub : P ⊆ B.erase u.val := fun y hy => Finset.mem_erase.mpr
      ⟨fun he => (Finset.mem_sdiff.mp hy).2 (he.symm ▸ hTU u.property),(Finset.mem_sdiff.mp hy).1⟩
    have he : neighbors F (B.erase u.val) x = (neighbors F B x).erase u.val := by
      ext y
      simp only [neighbors,Finset.mem_filter,Finset.mem_erase]
      tauto
    have hd := count_neighbors_mono hsub x
    have huN : u.val ∈ neighbors F B x := Finset.mem_filter.mpr ⟨huB,hadj⟩
    rw [he,Finset.card_erase_of_mem huN] at hd
    have hp := Finset.card_pos.mpr
      (show (neighbors F B x).Nonempty from ⟨u.val,Finset.mem_filter.mpr ⟨huB,hadj⟩⟩)
    have hsum := S.φ.residual_class_degree_add hm c hc x hxB
    change (neighbors F B x).card + (neighbors F C x).card ≤ S.φ.b + 1 at hsum
    have hN := count_neighbors_mono hNC x
    have hJ := neighbors_union_le P N x
    omega
  · have hs : P \ K u ⊆ B \ Q u := by
      intro x hx
      obtain ⟨hxP,hxK⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hxB,hxU⟩ := Finset.mem_sdiff.mp hxP
      refine Finset.mem_sdiff.mpr ⟨hxB,fun hxQ => hxK (Finset.mem_erase.mpr ⟨?_,hxQ⟩)⟩
      exact fun he => hxU (he.symm ▸ hTU u.property)
    calc
      _ ≤ ∑ x ∈ K u, (neighbors F (B \ Q u) x).card :=
        Finset.sum_le_sum fun x _ => count_neighbors_mono hs x
      _ ≤ ∑ x ∈ Q u, (neighbors F (B \ Q u) x).card :=
        Finset.sum_le_sum_of_subset_of_nonneg hKsub fun _ _ _ => Nat.zero_le _
      _ ≤ _ := hboundary

end
end ChenLihWu.Certificate.State
