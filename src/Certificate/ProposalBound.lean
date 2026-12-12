module

public import Certificate.NeighborCounts
public import Certificate.TerminalCount

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open scoped BigOperators

def contacts (F : FiniteGraph) (L X : Finset F.Vertex) : Finset F.Vertex :=
  X.biUnion (neighbors F L)

theorem mem_contacts {F : FiniteGraph} {L X : Finset F.Vertex} {v : F.Vertex} :
    v ∈ contacts F L X ↔ v ∈ L ∧ ∃ x ∈ X, F.graph.Adj x v := by
  simp only [contacts,Finset.mem_biUnion,neighbors,Finset.mem_filter]
  aesop

theorem contacts_mono {F : FiniteGraph} {L X Y : Finset F.Vertex}
    (h : X ⊆ Y) : contacts F L X ⊆ contacts F L Y := by
  intro v hv
  obtain ⟨hv,x,hx,ha⟩ := mem_contacts.mp hv
  exact mem_contacts.mpr ⟨hv,x,h hx,ha⟩

theorem NeighborMatching.card_contacts {F : FiniteGraph} {X L K : Finset F.Vertex}
    (M : NeighborMatching F X K) (hK : K ⊆ L) : X.card ≤ (contacts F L X).card := by
  let e : {x // x ∈ X} ↪ {v // v ∈ contacts F L X} := {
    toFun := fun x => ⟨(M.embedding x).val,
      mem_contacts.mpr ⟨hK (M.embedding x).property,x.val,x.property,M.adjacent x⟩⟩
    inj' := by
      intro x y he
      apply M.embedding.injective
      have hv : (M.embedding x).val = (M.embedding y).val :=
        congrArg (fun z : {v // v ∈ contacts F L X} => z.val) he
      exact Subtype.ext hv }
  have h := Fintype.card_le_of_injective e e.injective
  simpa only [Fintype.card_coe] using h

theorem NeighborMatching.contacts_sub {F : FiniteGraph} {X L K : Finset F.Vertex}
    (M : NeighborMatching F X K) (hK : K ⊆ L)
    (htight : (contacts F L X).card = X.card) : contacts F L X ⊆ K := by
  let used := Finset.univ.image (fun x : {x // x ∈ X} => (M.embedding x).val)
  have hinj : Function.Injective (fun x : {x // x ∈ X} => (M.embedding x).val) := by
    intro x y h
    exact M.embedding.injective (Subtype.ext h)
  have hc : used.card = X.card := by
    simp [used,Finset.card_image_of_injective _ hinj]
  have hs : used ⊆ contacts F L X := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
    exact mem_contacts.mpr ⟨hK (M.embedding x).property,x.val,x.property,M.adjacent x⟩
  have he : used = contacts F L X := Finset.eq_of_subset_of_card_le hs (by omega)
  intro v hv
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (he.symm ▸ hv)
  exact (M.embedding x).property

def NeighborMatching.widen {F : FiniteGraph} {X L K : Finset F.Vertex}
    (M : NeighborMatching F X K) (hK : K ⊆ L) : NeighborMatching F X L where
  embedding := {
    toFun := fun x => ⟨(M.embedding x).val,hK (M.embedding x).property⟩
    inj' := by
      intro x y he
      apply M.embedding.injective
      have hv : (M.embedding x).val = (M.embedding y).val :=
        congrArg (fun z : {v // v ∈ L} => z.val) he
      exact Subtype.ext hv }
  adjacent := M.adjacent

theorem contacts_insert_card {F : FiniteGraph} (L X : Finset F.Vertex) (q : F.Vertex) :
    (contacts F L (insert q X)).card =
      (contacts F L X).card + (neighbors F (L \ contacts F L X) q).card := by
  have he : contacts F L (insert q X) =
      contacts F L X ∪ neighbors F (L \ contacts F L X) q := by
    ext v
    simp only [mem_contacts,Finset.mem_insert,Finset.mem_union,neighbors,
      Finset.mem_filter,Finset.mem_sdiff]
    by_cases hx : ∃ a ∈ X, F.graph.Adj a v <;> aesop
  rw [he,Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp
    (Finset.mem_filter.mp hy).1).2 hx)

namespace Almost

variable {F : FiniteGraph} {k s : ℕ}

def nonhigh (φ : Almost F k s) (c : Fin k) : Finset F.Vertex :=
  (φ.cls c).filter (fun x => (neighbors F φ.B x).card ≤ φ.b + 2)

def high (φ : Almost F k s) (c : Fin k) : Finset F.Vertex :=
  (φ.cls c).filter (fun x => φ.b + 2 < (neighbors F φ.B x).card)

theorem light_sub_nonhigh (φ : Almost F k s) (c : Fin k) :
    φ.light c ⊆ φ.nonhigh c := by
  intro v hv
  obtain ⟨hv,hd⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hv,by omega⟩

theorem nonhigh_card_bound (φ : Almost F k s) (c : Fin k) (hc : c ≠ φ.small)
    (htwo : 2 ≤ (φ.high c).card) : ((φ.nonhigh c).card : ℚ) ≤ (s : ℚ) - 2 := by
  have hfull : (φ.cls c).card = s := by simpa [cls,hc] using φ.sizes c
  have hsplit : (φ.nonhigh c).card + (φ.high c).card = s := by
    simpa only [nonhigh,high,not_le,hfull] using
      (Finset.card_filter_add_card_filter_not (s := φ.cls c)
        (fun x => (neighbors F φ.B x).card ≤ φ.b + 2))
  have hn : (φ.nonhigh c).card + 2 ≤ s := by omega
  have hq : ((φ.nonhigh c).card : ℚ) + 2 ≤ s := by exact_mod_cast hn
  linarith

end Almost

namespace Representatives

variable {F : FiniteGraph} {b : ℕ} {B C : Finset F.Vertex}

theorem proposal_not_chosen (D : Representatives F b B C)
    (I : Finset {Q // Q ∈ D.blocks}) {f : {Q // Q ∈ D.blocks} → F.Vertex}
    (hf : ∀ Q, f Q ∈ D.candidates Q.val) {y : F.Vertex} (hy : y ∈ D.proposals) :
    y ∉ D.chosen I f := by
  intro hm
  rcases Finset.mem_union.mp hm with hs | hi
  · exact Finset.disjoint_left.mp D.proposals_solo_disjoint hy hs
  · obtain ⟨Q,_,he⟩ := Finset.mem_image.mp hi
    exact Finset.disjoint_left.mp (D.proposals_blocks_disjoint Q.val Q.property) hy
      (he ▸ D.candidates_sub Q.val Q.property (hf Q))

theorem proposal_insert_independent (D : Representatives F b B C)
    (I : Finset {Q // Q ∈ D.blocks}) {f : {Q // Q ∈ D.blocks} → F.Vertex}
    (hf : ∀ Q, f Q ∈ D.candidates Q.val) {y : F.Vertex} (hy : y ∈ D.proposals) :
    Independent F (insert y (D.chosen I f)) := by
  apply independent_insert (D.chosen_independent I hf)
  intro v hv
  rcases Finset.mem_union.mp hv with hs | hi
  · exact D.proposals_miss_singletons y hy v hs
  · obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hi
    exact D.proposals_miss_candidates y hy Q.val Q.property _ (hf Q)

/-- Choose a largest tight partial transversal. Maximality is exactly the
stopping rule of the reservation procedure in manuscript Lemma 7.1(ii). -/
theorem reserve (D : Representatives F b B C) (hb : 2 ≤ b)
    (L : Finset F.Vertex) (hL : L ⊆ C)
    (hmatch : ∀ (I : Finset {Q // Q ∈ D.blocks})
      (f : {Q // Q ∈ D.blocks} → F.Vertex),
      (∀ Q, f Q ∈ D.candidates Q.val) → Nonempty (NeighborMatching F (D.chosen I f) L)) :
    ∃ (I : Finset {Q // Q ∈ D.blocks}) (f : {Q // Q ∈ D.blocks} → F.Vertex),
      (∀ Q, f Q ∈ D.candidates Q.val) ∧
      (contacts F L (D.chosen I f)).card = D.singletons.card + I.card ∧
      ∀ Q ∉ I, ∀ q ∈ D.candidates Q.val,
        2 ≤ (neighbors F (L \ contacts F L (D.chosen I f)) q).card := by
  classical
  obtain ⟨f₀, hf₀⟩ := D.exists_candidate_selection hb
  have ht₀ : (contacts F L (D.chosen ∅ f₀)).card = D.singletons.card := by
    obtain ⟨M⟩ := hmatch ∅ f₀ hf₀
    have hl := M.card_contacts (Finset.Subset.refl _)
    have hu : (contacts F L D.singletons).card ≤ D.singletons.card := by
      apply Finset.card_biUnion_le.trans
      have hp (y : F.Vertex) (hy : y ∈ D.singletons) : (neighbors F L y).card ≤ 1 := by
        rw [← D.solo y hy]
        exact Finset.card_le_card (Finset.filter_subset_filter _ hL)
      simpa using Finset.sum_le_sum hp
    simpa [chosen] using le_antisymm hu (by simpa [chosen] using hl)
  let S : Finset (Finset {Q // Q ∈ D.blocks}) := Finset.univ.filter (fun I =>
    ∃ f : {Q // Q ∈ D.blocks} → F.Vertex, (∀ Q, f Q ∈ D.candidates Q.val) ∧
      (contacts F L (D.chosen I f)).card = D.singletons.card + I.card)
  have hS : S.Nonempty := by
    refine ⟨∅,?_⟩
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨f₀,hf₀,by simpa using ht₀⟩
  obtain ⟨I,hI,hmax⟩ := Finset.exists_max_image S Finset.card hS
  obtain ⟨f,hf,ht⟩ := (Finset.mem_filter.mp hI).2
  refine ⟨I,f,hf,ht,?_⟩
  intro Q hQ q hq
  let g := Function.update f Q q
  have hg : ∀ R, g R ∈ D.candidates R.val := by
    intro R
    by_cases he : R = Q
    · subst R; simpa [g] using hq
    · simpa [g,he] using hf R
  have hi : I.image g = I.image f := by
    apply Finset.image_congr
    intro R hR
    have he : R ≠ Q := by intro he; subst R; exact hQ hR
    simp [g,he]
  have hchosen : D.chosen (insert Q I) g = insert q (D.chosen I f) := by
    simp [chosen,Finset.image_insert,hi,g,Finset.union_insert]
  obtain ⟨M⟩ := hmatch (insert Q I) g hg
  have hl := M.card_contacts (Finset.Subset.refl _)
  rw [D.chosen_card (insert Q I) hg, Finset.card_insert_of_notMem hQ,
    hchosen, contacts_insert_card, ht] at hl
  by_contra hn
  have hdeg : (neighbors F (L \ contacts F L (D.chosen I f)) q).card = 1 := by omega
  have hnew : insert Q I ∈ S := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨g,hg,?_⟩
    rw [hchosen,contacts_insert_card,ht,hdeg,Finset.card_insert_of_notMem hQ]
    omega
  have hm := hmax (insert Q I) hnew
  rw [Finset.card_insert_of_notMem hQ] at hm
  omega

/-- The finite reservation and edge count behind Lemma 7.1(ii). The inputs
are actual ordinary and augmented matchings; no weighted bound is assumed. -/
theorem weight_bound (D : Representatives F b B C) (hb : 3 ≤ b)
    (L light : Finset F.Vertex) (hLC : L ⊆ C) (hlight : light ⊆ L)
    (hdeg : ∀ v ∈ L, (neighbors F B v).card ≤ b + 2)
    (hdegLight : ∀ v ∈ light, (neighbors F B v).card ≤ b + 1)
    (hmatch : ∀ (I : Finset {Q // Q ∈ D.blocks})
      (f : {Q // Q ∈ D.blocks} → F.Vertex),
      (∀ Q, f Q ∈ D.candidates Q.val) →
      Nonempty (NeighborMatching F (D.chosen I f) light))
    (hadd : ∀ (I : Finset {Q // Q ∈ D.blocks})
      (f : {Q // Q ∈ D.blocks} → F.Vertex),
      (∀ Q, f Q ∈ D.candidates Q.val) → ∀ y ∈ D.proposals,
      Nonempty (NeighborMatching F (insert y (D.chosen I f)) L)) :
    D.wp ≤ L.card := by
  classical
  have hmL (I : Finset {Q // Q ∈ D.blocks}) (f : {Q // Q ∈ D.blocks} → F.Vertex)
      (hf : ∀ Q, f Q ∈ D.candidates Q.val) :
      Nonempty (NeighborMatching F (D.chosen I f) L) := by
    obtain ⟨M⟩ := hmatch I f hf
    exact ⟨M.widen hlight⟩
  obtain ⟨I,f,hf,ht,hreserve⟩ := D.reserve (by omega) L hLC hmL
  let X := D.chosen I f
  let R := contacts F L X
  let V := L \ R
  let K : Finset {Q // Q ∈ D.blocks} := Finset.univ \ I
  let A := K.biUnion (fun Q => D.candidates Q.val)
  have hXcard : X.card = D.singletons.card + I.card := D.chosen_card I hf
  have hRcard : R.card = D.singletons.card + I.card := ht
  obtain ⟨M⟩ := hmatch I f hf
  have hRLight : R ⊆ light := M.contacts_sub hlight (ht.trans hXcard.symm)
  have hRL : R ⊆ L := hRLight.trans hlight
  have hVcard : V.card + R.card = L.card := Finset.card_sdiff_add_card_eq_card hRL
  have hlightcard : (light \ R).card + R.card = light.card :=
    Finset.card_sdiff_add_card_eq_card hRLight
  have hKcard : K.card + I.card = D.blocks.card := by
    simpa [K] using Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ I)
  obtain ⟨Mfull⟩ := hmatch Finset.univ f hf
  have hfull : D.singletons.card + D.blocks.card ≤ light.card := by
    have h := Mfull.card_le
    rw [D.chosen_card Finset.univ hf] at h
    simpa using h
  have hremaining : K.card ≤ (light \ R).card := by omega
  have hpair : (K : Set {Q // Q ∈ D.blocks}).PairwiseDisjoint
      (fun Q => D.candidates Q.val) := by
    intro Q _ T _ hQT
    exact (D.block_disjoint Q.property T.property
      (fun he => hQT (Subtype.ext he))).mono
      (D.candidates_sub Q.val Q.property) (D.candidates_sub T.val T.property)
  have hAcard : (b - 1) * K.card ≤ A.card := by
    rw [Finset.card_biUnion hpair]
    have h := Finset.sum_le_sum (s := K) (fun Q _ => D.candidates_card Q.val Q.property)
    simpa [Nat.mul_comm] using h
  have hAB : A ⊆ B := by
    intro q hq
    obtain ⟨Q,_,hq⟩ := Finset.mem_biUnion.mp hq
    exact D.block_sub Q.val Q.property (D.candidates_sub Q.val Q.property hq)
  have hdis : Disjoint A D.proposals := by
    apply Finset.disjoint_left.mpr
    intro q hq hy
    obtain ⟨Q,_,hq⟩ := Finset.mem_biUnion.mp hq
    exact Finset.disjoint_left.mp (D.proposals_blocks_disjoint Q.val Q.property)
      hy (D.candidates_sub Q.val Q.property hq)
  have htwo : ∀ q ∈ A, 2 ≤ (neighbors F V q).card := by
    intro q hq
    obtain ⟨Q,hQ,hq⟩ := Finset.mem_biUnion.mp hq
    exact hreserve Q (Finset.mem_sdiff.mp hQ).2 q hq
  have hone : ∀ y ∈ D.proposals, 1 ≤ (neighbors F V y).card := by
    intro y hy
    obtain ⟨N⟩ := hadd I f hf y hy
    have hn := N.card_contacts (Finset.Subset.refl _)
    rw [Finset.card_insert_of_notMem (D.proposal_not_chosen I hf hy),
      contacts_insert_card,hXcard,ht] at hn
    change 1 ≤ (neighbors F (L \ contacts F L (D.chosen I f)) y).card
    omega
  have hsumA : 2 * A.card ≤ ∑ q ∈ A, (neighbors F V q).card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum htwo
  have hsumP : D.proposals.card ≤ ∑ y ∈ D.proposals, (neighbors F V y).card := by
    simpa using Finset.sum_le_sum hone
  have hlow : 2 * A.card + D.proposals.card ≤
      ∑ y ∈ A ∪ D.proposals, (neighbors F V y).card := by
    rw [Finset.sum_union hdis]
    exact Nat.add_le_add hsumA hsumP
  have hupper : (∑ y ∈ A ∪ D.proposals, (neighbors F V y).card) ≤
      ∑ v ∈ V, (neighbors F B v).card := by
    rw [edge_count]
    exact Finset.sum_le_sum (fun v _ => Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.union_subset hAB D.proposals_sub)))
  let m := 2 * b - 1
  have hpoint : ∀ v ∈ V, (neighbors F B v).card + (if v ∈ light then 1 else 0) ≤ m := by
    intro v hv
    have hvL : v ∈ L := (Finset.mem_sdiff.mp hv).1
    by_cases hvlight : v ∈ light
    · have h := hdegLight v hvlight
      simp only [ite_eq_left hvlight]
      dsimp [m]
      omega
    · have h := hdeg v hvL
      simp only [ite_eq_right hvlight,add_zero]
      dsimp [m]
      omega
  have hfilter : (∑ v ∈ V, if v ∈ light then 1 else 0) = (light \ R).card := by
    have he : V.filter (fun v => v ∈ light) = light \ R := by
      ext v
      simp only [V,Finset.mem_filter,Finset.mem_sdiff]
      constructor
      · exact fun h => ⟨h.2,h.1.2⟩
      · exact fun h => ⟨⟨hlight h.1,h.2⟩,h.1⟩
    rw [← he]
    simp [Finset.filter_mem_eq_inter]
  have hcapacity : (∑ v ∈ V, (neighbors F B v).card) + (light \ R).card ≤ m * V.card := by
    have h := Finset.sum_le_sum hpoint
    simpa [Finset.sum_add_distrib,hfilter,Nat.mul_comm] using h
  have hnum : m * K.card + D.proposals.card ≤ m * V.card := by
    have hm : m = 2 * (b - 1) + 1 := by dsimp [m]; omega
    calc
      m * K.card + D.proposals.card =
          2 * ((b - 1) * K.card) + D.proposals.card + K.card := by rw [hm]; ring
      _ ≤ 2 * A.card + D.proposals.card + (light \ R).card := by omega
      _ ≤ m * V.card := by omega
  have hnat : m * (D.singletons.card + D.blocks.card) + D.proposals.card ≤ m * L.card := by
    calc
      m * (D.singletons.card + D.blocks.card) + D.proposals.card =
          m * (D.singletons.card + I.card) + (m * K.card + D.proposals.card) := by
            rw [← hKcard]; ring
      _ ≤ m * R.card + m * V.card := by rw [hRcard]; omega
      _ = m * L.card := by rw [← Nat.mul_add,add_comm R.card V.card,hVcard]
  have hq : (m : ℚ) * (D.singletons.card + D.blocks.card) + D.proposals.card ≤
      (m : ℚ) * L.card := by exact_mod_cast hnat
  have hmcast : (m : ℚ) = 2 * (b : ℚ) - 1 := by
    dsimp [m]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * b)]
    push_cast
    rfl
  rw [hmcast] at hq
  have hden : 0 < 2 * (b : ℚ) - 1 := by
    have : (3 : ℚ) ≤ b := by exact_mod_cast hb
    linarith
  have hp : (D.proposals.card : ℚ) / (2 * b - 1 : ℚ) ≤
      (L.card : ℚ) - (D.singletons.card + D.blocks.card) := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [hq]
  dsimp [wp]
  linarith

end Representatives

end
end ChenLihWu.Certificate
