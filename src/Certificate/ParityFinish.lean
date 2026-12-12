module

public import Certificate.ParitySwap

@[expose] public section

namespace ChenLihWu.Certificate.BicliqueParity

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

variable {F : FiniteGraph} {k s : ℕ} (D : BicliqueParity F k s)

private theorem opposite_contact {v y : F.Vertex} (hy : y ∈ D.uncolored) (ha : F.graph.Adj v y)
    (hd : (neighbors F D.uncolored v).card < D.uncolored.card) :
    (∃ x ∈ D.L, F.graph.Adj v x ∧ ∃ z ∈ D.R, ¬ F.graph.Adj v z) ∨
    (∃ x ∈ D.R, F.graph.Adj v x ∧ ∃ z ∈ D.L, ¬ F.graph.Adj v z) := by
  classical
  by_contra! h
  have hL : D.L.Nonempty := Finset.card_pos.mp (by rw [D.left_card]; have := D.tiny_ge; omega)
  have hR : D.R.Nonempty := Finset.card_pos.mp (by rw [D.right_card]; have := D.tiny_ge; omega)
  obtain ⟨l,hl⟩ := hL
  obtain ⟨r,hr⟩ := hR
  have hleft : ∀ x ∈ D.L, F.graph.Adj v x := by
    intro x hx
    rcases Finset.mem_union.mp hy with hyL | hyR
    · exact h.2 r hr (h.1 y hyL ha r hr) x hx
    · exact h.2 y hyR ha x hx
  have hright : ∀ x ∈ D.R, F.graph.Adj v x := fun x hx => h.1 l hl (hleft l hl) x hx
  apply (not_le_of_gt hd)
  exact Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨hx,
    (Finset.mem_union.mp hx).elim (hleft x) (hright x)⟩)

private def movable (c : Fin k) : Finset F.Vertex :=
  (D.color.cls c).filter (fun v => ∃ d, d ≠ c ∧ d ≠ D.distinguished ∧
    (∀ z ∈ D.openClass d, ¬ F.graph.Adj v z) ∧
    (d ∈ D.tiny → ∀ y ∈ D.uncolored, ¬ F.graph.Adj v y))

private theorem movable_relocate (hm : Minimal k s F) {c : Fin k} (hc : c ∉ D.tiny)
    (hrank : ∀ a ∉ D.tiny, D.rank a ≤ D.rank c) {v : F.Vertex} (hv : v ∈ D.movable c) :
    ∃ d, ∃ E : D.Relocation c d v, ∀ y ∈ D.uncolored, ¬ F.graph.Adj E.payload y := by
  obtain ⟨hvc,d,hd,hds,hmiss,hW⟩ := Finset.mem_filter.mp hv
  obtain ⟨E⟩ := D.relocate hvc (Or.inr ⟨hc,hrank⟩) hd.symm hds hmiss
  refine ⟨d,E,?_⟩
  intro y hy
  rcases E.payload_from with ⟨he,ht⟩ | ⟨a,ha,he⟩
  · rw [he]
    exact hW ht y hy
  · rw [he]
    exact D.witness_misses hm ha hy

private theorem movable_misses (hm : Minimal k s F) {c : Fin k} (hc : c ∉ D.tiny)
    (hrank : ∀ a ∉ D.tiny, D.rank a ≤ D.rank c) {v : F.Vertex} (hv : v ∈ D.movable c) :
    ∀ y ∈ D.uncolored, ¬ F.graph.Adj v y := by
  obtain ⟨d,E,hmiss⟩ := D.movable_relocate hm hc hrank hv
  intro y hy ha
  have hside : (y ∈ D.L ∧ ∃ z ∈ D.R, ¬ F.graph.Adj E.payload z) ∨
      (y ∈ D.R ∧ ∃ z ∈ D.L, ¬ F.graph.Adj E.payload z) := by
    have hL : D.L.Nonempty := Finset.card_pos.mp (by rw [D.left_card]; have := D.tiny_ge; omega)
    have hR : D.R.Nonempty := Finset.card_pos.mp (by rw [D.right_card]; have := D.tiny_ge; omega)
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨z,hz⟩ := hR
      exact Or.inl ⟨hy,z,hz,hmiss z (Finset.mem_union_right _ hz)⟩
    · obtain ⟨z,hz⟩ := hL
      exact Or.inr ⟨hy,z,hz,hmiss z (Finset.mem_union_left _ hz)⟩
  exact D.relocation_forbidden hm hc (Finset.mem_filter.mp hv).1 E ha.symm hside

private theorem nonmovable_sees (hm : Minimal k s F) {c : Fin k} (hc : c ∉ D.tiny)
    (hrank : ∀ a ∉ D.tiny, D.rank a ≤ D.rank c) {v : F.Vertex}
    (hv : v ∈ D.color.cls c \ D.movable c) : ∀ d, d ≠ c → d ≠ D.distinguished →
      ∃ z ∈ D.color.cls d, F.graph.Adj v z := by
  classical
  obtain ⟨hvc,hvn⟩ := Finset.mem_sdiff.mp hv
  have hfull (d : Fin k) (hd : d ∉ D.tiny) (hdc : d ≠ c) : ∃ z ∈ D.color.cls d, F.graph.Adj v z := by
    by_contra! h
    have hds : d ≠ D.distinguished := fun he => hd (he.symm ▸ D.distinguished_mem)
    exact hvn (Finset.mem_filter.mpr ⟨hvc,d,hdc,hds,
      fun z hz => h z (by rw [openClass,ite_eq_right hd] at hz; exact Finset.mem_of_mem_erase hz),
      fun he => (hd he).elim⟩)
  intro d hdc hds
  by_cases hd : d ∈ D.tiny
  · by_contra! h
    have hmo : ∀ z ∈ D.openClass d, ¬ F.graph.Adj v z := by simpa [openClass,hd] using h
    have hW : ∃ y ∈ D.uncolored, F.graph.Adj v y := by
      by_contra! hn
      exact hvn (Finset.mem_filter.mpr ⟨hvc,d,hdc,hds,hmo,fun _ => hn⟩)
    obtain ⟨y,hy,ha⟩ := hW
    let J := (Finset.univ \ D.tiny).erase c
    have hJc : J.card + D.tiny.card + 1 = k := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D.tiny)
      rw [Finset.card_univ,Fintype.card_fin] at h
      have hcJ : c ∈ Finset.univ \ D.tiny := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hc⟩
      have hcJ' := Finset.card_pos.mpr ⟨c,hcJ⟩
      change ((Finset.univ \ D.tiny).erase c).card + D.tiny.card + 1 = k
      rw [Finset.card_erase_of_mem hcJ]
      omega
    have hbd := D.color.degree_budget hm.admissible.degree_bound J D.uncolored v
      (fun a _ => Finset.disjoint_left.mpr (fun x hx hy =>
        (Finset.mem_sdiff.mp (D.used ▸ D.color.cls_sub_used a hx)).2 hy))
      (fun a ha => hfull a (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase ha)).2 (Finset.mem_erase.mp ha).1)
    have hWcard : D.uncolored.card = 2 * D.tiny.card := by
      change (D.L ∪ D.R).card = _
      rw [Finset.card_union_of_disjoint D.disjoint,D.left_card,D.right_card]
      omega
    obtain ⟨E⟩ := D.relocate hvc (Or.inr ⟨hc,hrank⟩) hdc.symm hds hmo
    have hcase := D.opposite_contact hy ha (by have := D.tiny_ge; omega)
    have hmiss (z : F.Vertex) (hz : z ∈ D.uncolored) (hn : ¬ F.graph.Adj v z) : ¬ F.graph.Adj E.payload z := by
      rcases E.payload_from with ⟨he,_⟩ | ⟨a,ha,he⟩
      · simpa [he] using hn
      · simpa [he] using D.witness_misses hm ha hz
    rcases hcase with ⟨x,hx,ha,z,hz,hn⟩ | ⟨x,hx,ha,z,hz,hn⟩
    · exact D.relocation_forbidden hm hc hvc E ha.symm
        (Or.inl ⟨hx,z,hz,hmiss z (Finset.mem_union_right _ hz) hn⟩)
    · exact D.relocation_forbidden hm hc hvc E ha.symm
        (Or.inr ⟨hx,z,hz,hmiss z (Finset.mem_union_left _ hz) hn⟩)
  · exact hfull d hd hdc

private theorem original_classes_disjoint_uncolored (a : Fin k) : Disjoint (D.color.cls a) D.uncolored :=
  Finset.disjoint_left.mpr fun _ hv hw =>
    (Finset.mem_sdiff.mp (D.used ▸ D.color.cls_sub_used a hv)).2 hw

private theorem two_color_caps (hm : Minimal k s F) {c : Fin k} (hc : c ∉ D.tiny)
    (hrank : ∀ a ∉ D.tiny, D.rank a ≤ D.rank c) :
    (∀ x ∈ D.color.cls c \ D.movable c,
      (neighbors F (D.color.cls D.distinguished ∪ D.uncolored) x).card ≤ 2) ∧
    (∀ x ∈ D.color.cls D.distinguished,
      (neighbors F (D.color.cls c ∪ D.uncolored) x).card ≤ 2) := by
  classical
  let i := D.distinguished
  let J := Finset.univ \ ({c,i} : Finset (Fin k))
  have hci : c ≠ i := fun h => hc (h.symm ▸ D.distinguished_mem)
  have hJc : J.card + 2 = k := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({c,i} : Finset (Fin k)))
    simpa [J,hci] using h
  have hne (d : Fin k) (hd : d ∈ J) : d ≠ c ∧ d ≠ i := by
    simpa using (Finset.mem_sdiff.mp hd).2
  constructor
  · intro x hx
    have hb := D.color.degree_budget hm.admissible.degree_bound J (D.color.cls i ∪ D.uncolored) x
      (fun d hd => Finset.disjoint_union_right.mpr
        ⟨D.color.disjoint (hne d hd).2,D.original_classes_disjoint_uncolored d⟩)
      (fun d hd => D.nonmovable_sees hm hc hrank hx d (hne d hd).1 (hne d hd).2)
    change (neighbors F (D.color.cls i ∪ D.uncolored) x).card ≤ 2
    omega
  · intro x hx
    have hsee (d : Fin k) (hd : d ∈ J) : ∃ z ∈ D.color.cls d, F.graph.Adj x z := by
      obtain ⟨z,hz,ha⟩ := D.distinguished_sees hm hx (hne d hd).2
      have hsub : D.openClass d ⊆ D.color.cls d := by
        unfold openClass
        split
        · exact Finset.Subset.refl _
        · exact Finset.erase_subset _ _
      exact ⟨z,hsub hz,ha⟩
    have hb := D.color.degree_budget hm.admissible.degree_bound J (D.color.cls c ∪ D.uncolored) x
      (fun d hd => Finset.disjoint_union_right.mpr
        ⟨D.color.disjoint (hne d hd).1,D.original_classes_disjoint_uncolored d⟩) hsee
    omega

/-- Insert `y` into the designated tiny class and exchange the two shores
of a component. Keep the size calculation explicit for both orientations. -/
private theorem insert_and_swap (A : ClassPartition F k) {c : Fin k} (hc : c ≠ D.distinguished)
    {y : F.Vertex} (hy : y ∈ D.L) {X Y : Finset F.Vertex}
    (hused : A.used = Finset.univ \ D.uncolored)
    (hAi : A.cls D.distinguished = D.color.cls D.distinguished)
    (hX : X ⊆ A.cls c) (hY : Y ⊆ insert y (D.color.cls D.distinguished))
    (hx : ∀ x ∈ X, ∀ z ∈ insert y (D.color.cls D.distinguished) \ Y, ¬ F.graph.Adj x z)
    (hy' : ∀ u ∈ Y, ∀ z ∈ A.cls c \ X, ¬ F.graph.Adj u z) :
    ∃ B : ClassPartition F k, B.used = Finset.univ \ ((D.L \ {y}) ∪ D.R) ∧
      B.cls D.distinguished = (insert y (D.color.cls D.distinguished) \ Y) ∪ X ∧
      (B.cls c).card + X.card = (A.cls c).card + Y.card ∧
      (B.cls D.distinguished).card + Y.card = (D.color.cls D.distinguished).card + 1 + X.card ∧
      ∀ a, a ≠ c → a ≠ D.distinguished → B.cls a = A.cls a := by
  classical
  have hyM (z : F.Vertex) (hz : z ∈ A.cls D.distinguished) : ¬ F.graph.Adj y z :=
    D.tiny_misses D.distinguished D.distinguished_mem y (Finset.mem_union_left _ hy) z (hAi ▸ hz)
  obtain ⟨T,hT,hTi,_,hTf⟩ := A.add_from_shore D.L D.R {y} D.distinguished
    (Finset.singleton_subset_iff.mpr hy) D.independentL D.disjoint hused
    (fun x hx z hz => (Finset.mem_singleton.mp hx).symm ▸ hyM z hz)
  have hTi' : T.cls D.distinguished = insert y (D.color.cls D.distinguished) := by
    rw [hTi,hAi,Finset.singleton_union]
  have hTc := hTf c hc
  obtain ⟨B,hB,hBc,hBi,hBf⟩ := T.swap_sets hc (X := X) (Y := Y) (by rwa [hTc]) (by rwa [hTi'])
    (by simpa only [hTi'] using hx) (by simpa only [hTc] using hy')
  refine ⟨B,hB.trans hT,by rwa [hTi'] at hBi,?_,?_,fun a hac hai => (hBf a hac hai).trans (hTf a hai)⟩
  · rw [hBc,hTc,Finset.card_union_of_disjoint]
    · have h := Finset.card_sdiff_add_card_eq_card hX
      omega
    · exact (T.disjoint hc).mono (hTc.symm ▸ Finset.sdiff_subset) (hTi'.symm ▸ hY)
  · rw [hBi,hTi',Finset.card_union_of_disjoint]
    · have hyi : y ∉ D.color.cls D.distinguished := fun h => Finset.disjoint_left.mp
        (D.original_classes_disjoint_uncolored D.distinguished) h (Finset.mem_union_left _ hy)
      have h := Finset.card_sdiff_add_card_eq_card hY
      rw [Finset.card_insert_of_notMem hyi] at h
      omega
    · exact (T.disjoint hc.symm).mono (hTi'.symm ▸ Finset.sdiff_subset) (hTc.symm ▸ hX)

/-- Finish the normalized parity argument by exchanging the component
containing one biclique vertex in the two selected classes. -/
theorem equitable (D : BicliqueParity F k s) (hm : Minimal k s F) : F.Equitable k := by
  classical
  exfalso
  let E := Finset.univ \ D.tiny
  obtain ⟨c,hcE,hrank⟩ := E.exists_max_image D.rank D.exterior
  have hc := (Finset.mem_sdiff.mp hcE).2
  have hmax (a : Fin k) (ha : a ∉ D.tiny) := hrank a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ha⟩)
  let i := D.distinguished
  let M := D.movable c
  let U := D.color.cls c \ M
  have hci : c ≠ i := fun h => hc (h.symm ▸ D.distinguished_mem)
  have hM : M ⊆ D.color.cls c := Finset.filter_subset _ _
  have hMn : D.witness c ∈ M := by
    apply Finset.mem_filter.mpr
    refine ⟨D.witness_mem c hc,D.next c,D.next_ne c hc,D.next_distinguished c hc,?_,?_⟩
    · intro z hz
      by_cases h : D.next c ∈ D.tiny
      · exact D.misses_target c hc z (by simpa [openClass,h] using hz) (Or.inl h)
      · rw [openClass,ite_eq_right h] at hz
        exact D.misses_target c hc z (Finset.mem_of_mem_erase hz) (Or.inr (Finset.mem_erase.mp hz).1)
    · exact fun _ z hz => D.witness_misses hm hc hz
  have hMW (v : F.Vertex) (hv : v ∈ M) := D.movable_misses hm hc hmax hv
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by rw [D.left_card]; have := D.tiny_ge; omega : 0 < D.L.card)
  let V := insert y (D.color.cls i)
  let W' := D.uncolored.erase y
  have hyW : y ∈ D.uncolored := Finset.mem_union_left _ hy
  have hyC (a : Fin k) : y ∉ D.color.cls a := fun h =>
    Finset.disjoint_left.mp (D.original_classes_disjoint_uncolored a) h hyW
  have hd : Disjoint U V := Finset.disjoint_left.mpr fun z hz hu => by
    have hzC := (Finset.mem_sdiff.mp hz).1
    rcases Finset.mem_insert.mp hu with h | h
    · exact hyC c (h ▸ hzC)
    · exact Finset.disjoint_left.mp (D.color.disjoint hci) hzC h
  obtain ⟨C⟩ := swap_component U V hd (Finset.mem_insert_self _ _)
  let X := C.left
  let Y := C.right
  let ZL := X.biUnion (neighbors F W')
  let ZR := (Y.erase y).biUnion (neighbors F (M ∪ W'))
  have hyN : (neighbors F U y).card = 1 := by
    obtain ⟨v,hv,hNv⟩ := D.uncolored_solo hm hyW c hc
    have hvC : v ∈ D.color.cls c := by
      rw [openClass,ite_eq_right hc] at hv
      exact Finset.mem_of_mem_erase hv
    have hvN : v ∈ neighbors F (D.color.cls c) y := hNv.symm ▸ Finset.mem_singleton_self _
    have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨hvC,fun h => hMW v h y hyW (Finset.mem_filter.mp hvN).2.symm⟩
    have he : neighbors F U y = {v} := by
      apply Finset.Subset.antisymm
      · rw [← hNv]
        exact Finset.filter_subset_filter _ Finset.sdiff_subset
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hvU,(Finset.mem_filter.mp hvN).2⟩)
    rw [he,Finset.card_singleton]
  have hVdis : Disjoint V W' := by
    apply Finset.disjoint_left.mpr
    intro z hz hzw
    rcases Finset.mem_insert.mp hz with h | h
    · exact (Finset.mem_erase.mp hzw).1 h
    · exact Finset.disjoint_left.mp (D.original_classes_disjoint_uncolored i) h (Finset.mem_of_mem_erase hzw)
  have hUdis : Disjoint U (M ∪ W') := by
    apply Finset.disjoint_union_right.mpr
    exact ⟨Finset.disjoint_left.mpr (fun _ h h' => (Finset.mem_sdiff.mp h).2 h'),
      (D.original_classes_disjoint_uncolored c).mono Finset.sdiff_subset (Finset.erase_subset _ _)⟩
  have hVsub : V ⊆ D.color.cls i ∪ D.uncolored := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_union_right _ hyW
    · exact Finset.mem_union_left _ hz
  have hWsub : W' ⊆ D.uncolored := Finset.erase_subset _ _
  obtain ⟨hleftcap,hrightcap⟩ := D.two_color_caps hm hc hmax
  have hLeft : C.edges + ZL.card ≤ 2 * X.card := by
    have hs := Finset.sum_le_sum (s := X) (fun u hu => neighbor_caps_add hVdis hVsub
      (hWsub.trans Finset.subset_union_right) u 2 (hleftcap u (C.left_sub hu)))
    have hsum : (∑ _ ∈ X, 2) = X.card * 2 := Finset.sum_const_nat (fun _ _ => rfl)
    rw [Finset.sum_add_distrib,C.left_sum,hsum] at hs
    exact (Nat.add_le_add_left contact_card_le _).trans (by simpa [Nat.mul_comm] using hs)
  have hRight : C.edges + ZR.card + 1 ≤ 2 * Y.card := by
    have hs := Finset.sum_le_sum (s := Y.erase y) (fun u hu => by
      have hui : u ∈ D.color.cls i :=
        (Finset.mem_insert.mp (C.right_sub (Finset.mem_of_mem_erase hu))).resolve_left (Finset.mem_erase.mp hu).1
      exact neighbor_caps_add hUdis (Finset.sdiff_subset.trans Finset.subset_union_left)
        (Finset.union_subset_union hM hWsub) u 2 (hrightcap u hui))
    have hsum : (∑ _ ∈ Y.erase y, 2) = (Y.erase y).card * 2 := Finset.sum_const_nat (fun _ _ => rfl)
    rw [Finset.sum_add_distrib,hsum] at hs
    have hsplit := Finset.sum_erase_add (f := fun u => (neighbors F U u).card) Y C.anchor
    rw [hyN,C.right_sum] at hsplit
    have hcontact : ZR.card ≤ ∑ u ∈ Y.erase y, (neighbors F (M ∪ W') u).card := contact_card_le
    have hcard : (Y.erase y).card + 1 = Y.card := Finset.card_erase_add_one C.anchor
    omega
  have hconn : X.card + Y.card ≤ C.edges + 1 := C.size_le
  have hyY : y ∈ Y := C.anchor
  have hP : X ⊆ D.color.cls c := C.left_sub.trans Finset.sdiff_subset
  have hRsub : D.R ⊆ W' := fun z hz => Finset.mem_erase.mpr
    ⟨fun he => Finset.disjoint_left.mp D.disjoint hy (he ▸ hz),Finset.mem_union_right _ hz⟩
  have hcore (u : F.Vertex) (hu : u ∈ Y) (z : F.Vertex) (hz : z ∈ M ∪ W')
      (hne : u ≠ y) (ha : F.graph.Adj u z) : z ∈ ZR :=
    Finset.mem_biUnion.mpr ⟨u,Finset.mem_erase.mpr ⟨hne,hu⟩,Finset.mem_filter.mpr ⟨hz,ha⟩⟩
  have hsC : (D.color.cls c).card = s := by simpa [hc] using D.sizes c
  have hsI : (D.color.cls i).card + 2 = s := by simpa [i,D.distinguished_mem] using D.sizes i
  have hodd := D.tiny_odd
  have hL' : (D.L \ {y}).card = D.tiny.card - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hy),D.left_card,Finset.card_singleton]
  have hD' := D.disjoint.mono_left (show D.L \ {y} ⊆ D.L from Finset.sdiff_subset)
  have hIL : Independent F (D.L \ {y}) := fun a ha b hb =>
    D.independentL _ (Finset.mem_sdiff.mp ha).1 _ (Finset.mem_sdiff.mp hb).1
  have hRne : D.R.Nonempty := Finset.card_pos.mp (by rw [D.right_card]; have := D.tiny_ge; omega)
  by_cases he : X.card = Y.card
  · have hZR : ZR.card = 0 := by omega
    have hempty : ZR = ∅ := Finset.card_eq_zero.mp hZR
    have hmiss : ∀ u ∈ Y, ∀ z ∈ D.color.cls c \ X, ¬ F.graph.Adj u z := by
      intro u hu z hz ha
      by_cases hzM : z ∈ M
      · by_cases h : u = y
        · exact hMW z hzM y hyW (h ▸ ha.symm)
        · exact Finset.notMem_empty _ (hempty ▸ hcore u hu z (Finset.mem_union_left _ hzM) h ha)
      · exact C.right_misses u hu z (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1,hzM⟩,(Finset.mem_sdiff.mp hz).2⟩) ha
    obtain ⟨Q,hQ,hQi,hQc,hQis,hQf⟩ := D.insert_and_swap D.color hci hy D.used rfl
      hP C.right_sub C.left_misses hmiss
    change (Q.cls i).card + Y.card = (D.color.cls i).card + 1 + X.card at hQis
    have hZL : ZL.card ≤ 1 := by omega
    obtain ⟨z,hz,hzZ⟩ : ∃ z ∈ D.R, z ∉ ZL := by
      by_contra! h
      have := Finset.card_le_card (show D.R ⊆ ZL from h)
      rw [D.right_card] at this
      have := D.tiny_ge
      omega
    let I := D.tiny.erase i
    apply hm.bad
    refine Q.finish_small (s := s) _ hodd (D.L \ {y}) D.R I i hQ hD' hIL D.independentR
      hL' D.right_card (Finset.card_erase_of_mem D.distinguished_mem) (Finset.notMem_erase _ _) ?_ ?_ hz ?_
    · intro a
      by_cases hai : a = i
      · subst a
        rw [ite_eq_left rfl]
        rw [he] at hQis
        have h := Nat.add_right_cancel hQis
        omega
      by_cases hac : a = c
      · subst a
        have hnot : c ∉ I := fun h => hc (Finset.mem_of_mem_erase h)
        rw [ite_eq_right hci,ite_eq_right hnot]
        rw [hsC,he] at hQc
        exact Nat.add_right_cancel hQc
      · rw [hQf a hac hai,ite_eq_right hai]
        simpa [I,hai] using D.sizes a
    · intro a ha x hx z hz
      obtain ⟨hai,haT⟩ := Finset.mem_erase.mp ha
      have hac : a ≠ c := fun h => hc (h ▸ haT)
      rw [hQf a hac hai] at hz
      exact D.tiny_misses a haT x
        (Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _) hx) z hz
    · intro u hu ha
      rw [hQi] at hu
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨hu₁,hu₂⟩ := Finset.mem_sdiff.mp hu
        have hui := (Finset.mem_insert.mp hu₁).resolve_left (fun h => hu₂ (h.symm ▸ hyY))
        exact D.tiny_misses i D.distinguished_mem z (Finset.mem_union_right _ hz) u hui ha
      · exact hzZ (Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr ⟨hRsub hz,ha.symm⟩⟩)
  · have hdiff : Y.card = X.card + 1 := by omega
    have hZL : ZL.card = 0 := by omega
    have hZR : ZR.card ≤ 1 := by omega
    obtain ⟨v,hv,hvZ⟩ : ∃ v ∈ M, ∀ z ∈ ZR ∩ M, z = v := by
      by_cases h : (ZR ∩ M).Nonempty
      · obtain ⟨v,hv⟩ := h
        exact ⟨v,(Finset.mem_inter.mp hv).2,fun z hz =>
          Finset.card_le_one.mp ((Finset.card_le_card Finset.inter_subset_left).trans hZR) z hz v hv⟩
      · exact ⟨D.witness c,hMn,fun z hz => (h ⟨z,hz⟩).elim⟩
    obtain ⟨d,E,hpayload⟩ := D.movable_relocate hm hc hmax hv
    have hiE : E.color.cls i = D.color.cls i :=
      E.fixed_tiny i D.distinguished_mem hci.symm E.leaf_not_distinguished.symm
    have hXsub : X ⊆ E.color.cls c := by
      rw [E.source]
      intro x hx
      have h := Finset.mem_sdiff.mp (C.left_sub hx)
      exact Finset.mem_erase.mpr ⟨fun he => h.2 (he.symm ▸ hv),h.1⟩
    have hmiss : ∀ u ∈ Y, ∀ z ∈ E.color.cls c \ X, ¬ F.graph.Adj u z := by
      rw [E.source]
      intro u hu z hz ha
      obtain ⟨hz',hzX⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨hzv,hzC⟩ := Finset.mem_erase.mp hz'
      by_cases hzM : z ∈ M
      · by_cases h : u = y
        · exact hMW z hzM y hyW (h ▸ ha.symm)
        · exact hzv (hvZ z (Finset.mem_inter.mpr
            ⟨hcore u hu z (Finset.mem_union_left _ hzM) h ha,hzM⟩))
      · exact C.right_misses u hu z (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzC,hzM⟩,hzX⟩) ha
    obtain ⟨Q,hQ,hQi,hQc,hQis,hQf⟩ := D.insert_and_swap E.color hci hy (E.used.trans D.used)
      hiE hXsub C.right_sub C.left_misses hmiss
    change (Q.cls i).card + Y.card = (D.color.cls i).card + 1 + X.card at hQis
    have hleafi := E.leaf_not_distinguished
    have hleaf := hQf E.leaf E.leaf_ne hleafi
    have hleafSize := E.leaf_size (hM hv)
    let I := D.tiny.erase E.leaf
    obtain ⟨z,hz⟩ := hRne
    apply hm.bad
    refine Q.finish_small (s := s) _ hodd (D.L \ {y}) D.R I E.leaf hQ hD' hIL D.independentR
      hL' D.right_card (Finset.card_erase_of_mem E.leaf_mem) (Finset.notMem_erase _ _) ?_ ?_ hz ?_
    · intro a
      by_cases ha : a = E.leaf
      · subst a
        rwa [hleaf,ite_eq_left rfl]
      by_cases hac : a = c
      · subst a
        have hsE : (E.color.cls c).card = s - 1 := by rw [E.source,Finset.card_erase_of_mem (hM hv),hsC]
        rw [hsE,hdiff] at hQc
        have hnot : c ∉ I := fun h => hc (Finset.mem_of_mem_erase h)
        rw [ite_eq_right ha,ite_eq_right hnot]
        have h : 0 < s := D.size_positive
        omega
      by_cases hai : a = i
      · subst a
        rw [ite_eq_right ha,ite_eq_left (Finset.mem_erase.mpr ⟨ha,D.distinguished_mem⟩)]
        rw [hdiff] at hQis
        omega
      · rw [hQf a hac hai,E.sizes a hac ha,ite_eq_right ha]
        simpa [I,ha] using D.sizes a
    · intro a ha x hx u hu
      obtain ⟨hne,haT⟩ := Finset.mem_erase.mp ha
      have hac : a ≠ c := fun he => hc (he ▸ haT)
      have hxW : x ∈ D.uncolored := Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _) hx
      by_cases hai : a = i
      · subst a
        rw [hQi] at hu
        rcases Finset.mem_union.mp hu with hu | hu
        · have hui := (Finset.mem_insert.mp (Finset.mem_sdiff.mp hu).1).resolve_left
            (fun he => (Finset.mem_sdiff.mp hu).2 (he.symm ▸ hyY))
          exact D.tiny_misses i D.distinguished_mem x hxW u hui
        · have hxy : x ≠ y := by
            rcases Finset.mem_union.mp hx with hx | hx
            · exact fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_singleton.mpr h)
            · exact fun h => Finset.disjoint_left.mp D.disjoint hy (h ▸ hx)
          intro ha
          have hxZ : x ∈ ZL := Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hxy,hxW⟩,ha.symm⟩⟩
          exact Finset.notMem_empty _ (Finset.card_eq_zero.mp hZL ▸ hxZ)
      · rw [hQf a hac hai,E.fixed_tiny a haT hac hne] at hu
        exact D.tiny_misses a haT x hxW u hu
    · intro u hu ha
      rw [hleaf,E.leaf_cls] at hu
      rcases Finset.mem_insert.mp hu with he | hu
      · exact hpayload z (Finset.mem_union_right _ hz) (he ▸ ha.symm)
      · exact D.tiny_misses E.leaf E.leaf_mem z (Finset.mem_union_right _ hz) u hu ha

end
end ChenLihWu.Certificate.BicliqueParity
