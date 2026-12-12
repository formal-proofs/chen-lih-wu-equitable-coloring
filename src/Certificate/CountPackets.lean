module

public import Certificate.CountReservations
public import Certificate.CountTwoPartition

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CountContext

variable {F : FiniteGraph} {k s : ℕ} {S : State F k s} (P : CountContext S)

/-- A union of components after the end pieces have been reserved. The
remaining vertices can be colored once the repeated labels are fixed. -/
structure Packing (P : CountContext S) (H : Finset F.Vertex) where
  covered : Finset F.Vertex
  covered_sub : covered ⊆ H
  atClass : ∀ c, Row S c
  support : ∀ c, (atClass c).support ⊆ covered
  misses : ∀ c, Misses F (atClass c).contactsUsed (H \ covered)
  allowed : ∀ c, P.Allowed (atClass c)
  estimate : 2 * (covered.card : ℚ) - P.rate * lossRatio S * P.budget H ≤ P.weighted atClass
  color : ∀ L : F.Vertex → Finset (Fin S.φ.b),
    (∀ x ∈ H \ covered, (neighbors F S.φ.B x).card ≤ (L x).card) →
      ∃ f, ProperFromLists F (H \ covered) L f

private theorem rate_loss_nonneg : 0 ≤ P.rate * lossRatio S := by
  have hb : (2 : ℚ) ≤ S.φ.b := by exact_mod_cast P.residual_ge
  exact mul_nonneg P.rate_nonneg (div_nonneg (by linarith) (by linarith))

/-- If rows covering the whole component already meet its weight target,
there are no remaining vertices to color. -/
theorem pack_covered {H : Finset F.Vertex} (D : ∀ c, Row S c)
    (support : ∀ c, (D c).support ⊆ H) (allowed : ∀ c, P.Allowed (D c))
    (weight : 2 * (H.card : ℚ) ≤ P.weighted D) : Nonempty (Packing P H) := by
  refine ⟨⟨H, Finset.Subset.refl _, D, support, ?_, allowed, ?_, ?_⟩⟩
  · intro c
    rw [Finset.sdiff_self]
    exact Misses.empty_right _
  · exact (sub_le_self _ (mul_nonneg P.rate_loss_nonneg (P.budget_nonneg H))).trans weight
  · intro L _
    exact ⟨fun _ => ⟨0, by have := P.residual_ge; omega⟩, by simp [ProperFromLists]⟩

private theorem pack_of_reserved {H : Finset F.Vertex} (hH : ComponentWithin S H)
    (R : Reservation P H) (hcost : P.budget R.charged ≤ lossRatio S * P.budget H) :
    Nonempty (Packing P H) := by
  refine ⟨⟨R.covered,R.covered_sub,R.atClass,R.support,R.misses,R.allowed,?_,?_⟩⟩
  · have hm := mul_le_mul_of_nonneg_left hcost P.rate_nonneg
    nlinarith [R.estimate]
  · intro L hL
    have : Nonempty (Fin S.φ.b) := ⟨⟨0,by have := P.residual_ge; omega⟩⟩
    exact ProperFromLists.outside_seed H R.covered hH.connected R.covered_nonempty R.covered_sub L
      (fun x hx => hH.neighbors_eq (Finset.mem_sdiff.mp hx).1 ▸ hL x hx)

theorem sum_budget_union {U V : Finset F.Vertex} (h : Disjoint U V) :
    P.budget (U ∪ V) = P.budget U + P.budget V := Finset.sum_union h

theorem budget_mono {U V : Finset F.Vertex} (h : U ⊆ V) : P.budget U ≤ P.budget V :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => by unfold fraction; positivity)

private theorem half_le_lossRatio (hb : 3 ≤ S.φ.b) : (1/2 : ℚ) ≤ lossRatio S := by
  have hb' : (3 : ℚ) ≤ S.φ.b := by exact_mod_cast hb
  apply (le_div_iff₀ (by linarith : 0 < (S.φ.b : ℚ)-1)).mpr
  linarith

private theorem pack_from_two {H : Finset F.Vertex} (hH : ComponentWithin S H)
    (hb : 3 ≤ S.φ.b) (A B : Reservation P H) (hdis : Disjoint A.charged B.charged) :
    Nonempty (Packing P H) := by
  have h := (P.sum_budget_union hdis).symm.trans_le (P.budget_mono (Finset.union_subset A.charged_sub B.charged_sub))
  have hh := mul_le_mul_of_nonneg_right (half_le_lossRatio (S := S) hb) (P.budget_nonneg H)
  by_cases he : P.budget A.charged ≤ P.budget B.charged
  · exact P.pack_of_reserved hH A (by linarith)
  · exact P.pack_of_reserved hH B (by linarith)

def whole_piece {H : Finset F.Vertex} (hH : ComponentWithin S H) (hn : NoCutOn F H)
    (hsize : 2 ≤ H.card) {r : F.Vertex} (hr : r ∈ H) : EndPiece F H where
  block := H
  root := r
  sub := Finset.Subset.refl _
  root_mem := hr
  interior_nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hr]; omega)
  connected := hH.connected
  noCut := hn
  closedInterior := fun _ _ _ hv => ((Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mp hv).1).elim

private theorem pick_end_reservation (hm : Minimal k s F) {H : Finset F.Vertex}
    (hH : ComponentWithin S H) (E : EndPiece F H) (hb : 3 ≤ S.φ.b)
    (hshape : Clique F E.block ∨ 4 ≤ E.block.card ∧
      ∀ x ∈ E.block, (neighbors F E.block x).card = 2) :
    ∃ R : Reservation P H, R.charged ⊆ E.block.erase E.root := by
  rcases hshape with hcl | ⟨hc,hd⟩
  · obtain ⟨R,hR,_⟩ := P.reservation_of_clique hm hH E hb hcl
    exact ⟨R,hR⟩
  · obtain ⟨R,hR⟩ := P.reservation_of_cycle hm hH E hb hc hd
    exact ⟨R,fun x hx => by
      rw [hR] at hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.ne.symm,(Finset.mem_filter.mp hx).1⟩⟩

private theorem pack_whole_clique (hm : Minimal k s F) {H : Finset F.Vertex}
    (hH : ComponentWithin S H) (hn : NoCutOn F H) (hsize : 2 ≤ H.card) (hb : 3 ≤ S.φ.b)
    (hcl : Clique F H) : Nonempty (Packing P H) := by
  classical
  obtain ⟨r,hr,hmax⟩ := H.exists_max_image P.fraction hH.nonempty
  let E := whole_piece hH hn hsize hr
  obtain ⟨R,hR,hbig⟩ := P.reservation_of_clique hm hH E hb hcl
  have hhb := hH.clique_bound hm (Finset.Subset.refl H) hcl
  by_cases he : H.card = S.φ.b
  · have hr' : R.charged = ∅ := hbig he
    apply P.pack_of_reserved hH R
    rw [hr']
    simp only [budget,Finset.sum_empty]
    have := half_le_lossRatio (S := S) hb
    exact mul_nonneg (by linarith) (P.budget_nonneg H)
  · have hratio : ((H.card : ℚ)-1) / H.card ≤ lossRatio S := by
      have hb' : (3 : ℚ) ≤ S.φ.b := by exact_mod_cast hb
      have hH' : (0 : ℚ) < H.card := by exact_mod_cast (show 0 < H.card by omega)
      have hlt : (H.card : ℚ) + 1 ≤ S.φ.b := by exact_mod_cast (show H.card + 1 ≤ S.φ.b by omega)
      unfold lossRatio
      apply (div_le_div_iff₀ hH' (by linarith)).mpr
      nlinarith
    have hcalc : P.budget (H.erase r) ≤ ((H.card : ℚ)-1) / H.card * P.budget H := by
      have hsum : P.budget (H.erase r) ≤ (((H.card : ℚ)-1) * P.fraction r) := by
        unfold budget
        calc
          _ ≤ ∑ _ ∈ H.erase r, P.fraction r :=
            Finset.sum_le_sum (fun v hv => hmax v (Finset.mem_of_mem_erase hv))
          _ = _ := by
            have hC : ((H.erase r).card : ℚ) = (H.card : ℚ)-1 := by
              rw [Finset.card_erase_of_mem hr,Nat.cast_sub (by omega)]
              simp
            simp only [Finset.sum_const,nsmul_eq_mul,hC]
      have hsplit : P.budget (H.erase r) + P.fraction r = P.budget H :=
        Finset.sum_erase_add (f := P.fraction) H hr
      have hpos : (0 : ℚ) < H.card := by exact_mod_cast (show 0 < H.card by omega)
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hpos).mpr
      rw [← hsplit,mul_add]
      nlinarith only [hsum]
    apply P.pack_of_reserved hH R
    exact (P.budget_mono hR).trans (hcalc.trans
      (mul_le_mul_of_nonneg_right hratio (P.budget_nonneg H)))

private theorem pack_whole_cycle (hm : Minimal k s F) {H : Finset F.Vertex}
    (hH : ComponentWithin S H) (hn : NoCutOn F H) (hc : 4 ≤ H.card) (hb : 3 ≤ S.φ.b)
    (hd : ∀ x ∈ H, (neighbors F H x).card = 2) : Nonempty (Packing P H) := by
  obtain ⟨r,hr⟩ := hH.nonempty
  obtain ⟨u,hu⟩ := connected_has_neighbor hH.connected (by omega) hr
  obtain ⟨huH,ha⟩ := Finset.mem_filter.mp hu
  obtain ⟨A,hA⟩ := P.reservation_of_cycle hm hH (whole_piece hH hn (by omega) hr) hb hc hd
  obtain ⟨B,hB⟩ := P.reservation_of_cycle hm hH (whole_piece hH hn (by omega) huH) hb hc hd
  apply P.pack_from_two hH hb A B
  rw [hA,hB]
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  obtain ⟨hvH,h₁⟩ := Finset.mem_filter.mp hv
  obtain ⟨_,h₂⟩ := Finset.mem_filter.mp hv'
  exact degree_two_triangle_free hH.connected hc hd hr huH hvH ha h₁ h₂

private def oneSoloRow (S : State F k s) (x : F.Vertex) (hx : x ∈ S.φ.B) (c : Fin k) : Row S c :=
  Representatives.of_vertices (if eligible S c x then {x} else ∅) ∅
    (by split <;> simp_all) (Finset.empty_subset _)
    (by split <;> simp_all [eligible,colorDegree])
    (by split <;> simp [Independent]) (by simp) (by simp) (Misses.empty_left _)

private theorem oneSolo_support (x : F.Vertex) (hx : x ∈ S.φ.B) (c : Fin k) :
    (oneSoloRow S x hx c).support ⊆ {x} := by
  simp only [oneSoloRow,Representatives.of_vertices,Representatives.empty,Representatives.support,
    Finset.union_empty,Finset.biUnion_empty]
  split <;> simp

private theorem oneSolo_allowed (x : F.Vertex) (hx : x ∈ S.φ.B) (c : Fin k) :
    P.Allowed (oneSoloRow S x hx c) := fun _ h => (Finset.notMem_empty _ h).elim

private theorem weighted_oneSolo (hm : Minimal k s F) {x : F.Vertex} (hx : x ∈ S.φ.B) :
    (S.φ.b : ℚ) - P.repeats + (neighbors F S.φ.B x).card ≤ P.weighted (oneSoloRow S x hx) := by
  classical
  have h := P.ineligible_bound hm hx
  have hA := Finset.card_filter_add_card_filter_not (s := P.labels) (fun c => eligible S c x)
  have hB : (P.labels.filter (fun c => eligible S c x)).card + P.repeats ≥
      S.φ.b + (neighbors F S.φ.B x).card := by
    rw [P.card_labels] at hA
    have := P.repeats_le
    have := P.residual_ge
    omega
  have hB' : ((P.labels.filter (fun c => eligible S c x)).card : ℚ) + P.repeats ≥
      S.φ.b + (neighbors F S.φ.B x).card := by exact_mod_cast hB
  have hsum :
      ((P.labels.filter (fun c => eligible S c x)).card : ℚ) ≤ P.weighted (oneSoloRow S x hx) := by
    unfold weighted
    calc
      _ = ∑ c ∈ P.labels, if eligible S c x then (1 : ℚ) else 0 := by
        rw [← Finset.sum_filter]
        simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro c hc
        by_cases he : eligible S c x
        · have hp : 1 ≤ P.weight c := by
            unfold weight
            split
            · exact le_rfl
            · have : 0 ≤ (P.repeats : ℚ) / P.unmarked.card := by positivity
              linarith
          simpa [oneSoloRow,Representatives.of_vertices,Representatives.empty,Representatives.wp,he] using hp
        · simp [oneSoloRow,Representatives.of_vertices,Representatives.empty,Representatives.wp,he]
  linarith

private theorem pack_singleton (hm : Minimal k s F) {H : Finset F.Vertex}
    (hH : ComponentWithin S H) {x : F.Vertex} (he : H = {x}) : Nonempty (Packing P H) := by
  subst H
  have hx := hH.sub (Finset.mem_singleton_self x)
  apply P.pack_covered _ (oneSolo_support x hx) (P.oneSolo_allowed x hx)
  have ht : (P.repeats : ℚ) + 2 ≤ S.φ.b := by exact_mod_cast
    (show P.repeats + 2 ≤ S.φ.b by have := P.residual_ge; have := P.repeats_le; omega)
  simp only [Finset.card_singleton, Nat.cast_one, mul_one]
  linarith [P.weighted_oneSolo hm hx, Nat.cast_nonneg (α := ℚ) (neighbors F S.φ.B x).card]

set_option maxHeartbeats 1600000 in
theorem pack_component_large (hm : Minimal k s F) {H : Finset F.Vertex}
    (hH : ComponentWithin S H) (hb : 3 ≤ S.φ.b) : Nonempty (Packing P H) := by
  classical
  by_cases hc : ∀ L : F.Vertex → Finset (Fin S.φ.b),
      (∀ x ∈ H, (neighbors F H x).card ≤ (L x).card) → ∃ f, ProperFromLists F H L f
  · refine ⟨⟨∅,Finset.empty_subset _,fun _ => Representatives.empty,?_,?_,?_,?_,?_⟩⟩
    · simp [Representatives.empty_support]
    · exact fun c => (Representatives.empty_contactsUsed (F := F) (b := S.φ.b) (B := S.φ.B)
        (C := S.φ.cls c)).symm ▸ Misses.empty_left _
    · intro _ _ h
      exact (Finset.notMem_empty _ h).elim
    · have := mul_nonneg P.rate_loss_nonneg (P.budget_nonneg H)
      simp only [Finset.card_empty,Nat.cast_zero,mul_zero,zero_sub,weighted,Representatives.empty_wp,Finset.sum_const_zero]
      linarith
    · intro L hL
      rw [Finset.sdiff_empty] at hL ⊢
      exact hc L (fun x hx => hH.neighbors_eq hx ▸ hL x hx)
  · push Not at hc
    obtain ⟨L,hL,hn⟩ := hc
    have hbad : ¬ ∃ f, ProperFromLists F H L f := fun ⟨f,hf⟩ => hn f hf
    have : Nonempty (Fin S.φ.b) := ⟨⟨0,by omega⟩⟩
    by_cases hnc : NoCutOn F H
    · by_cases hsize : 2 ≤ H.card
      · obtain ⟨r,hr⟩ := hH.nonempty
        let E := whole_piece hH hnc hsize hr
        rcases E.shape_of_uncolorable hH.connected L hL hbad with hcl | ⟨hc,hd⟩
        · exact P.pack_whole_clique hm hH hnc hsize hb hcl
        · exact P.pack_whole_cycle hm hH hnc hc hb hd
      · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp
          (show H.card = 1 by have := Finset.card_pos.mpr hH.nonempty; omega)
        exact P.pack_singleton hm hH hx
    · obtain ⟨A,B,hAB,hBA⟩ := EndPiece.two_end_pieces hH.connected hnc
      obtain ⟨D,hD⟩ := P.pick_end_reservation hm hH A hb (A.shape_of_uncolorable hH.connected L hL hbad)
      obtain ⟨E,hE⟩ := P.pick_end_reservation hm hH B hb (B.shape_of_uncolorable hH.connected L hL hbad)
      exact P.pack_from_two hH hb D E (hAB.mono hD (hE.trans (Finset.erase_subset _ _)))

/-- Both endpoints of a three-vertex path can be used independently. -/
private theorem pack_three_path (hm : Minimal k s F) {H : Finset F.Vertex}
    (hH : ComponentWithin S H) (hb : S.φ.b = 2) {a b : F.Vertex}
    (ha : a ∈ H) (hbH : b ∈ H) (hne : a ≠ b) (hn : ¬ F.graph.Adj a b)
    (hc : H.card = 3) (hd₁ : (neighbors F H a).card = 1) (hd₂ : (neighbors F H b).card = 1) :
    Nonempty (Packing P H) := by
  classical
  obtain ⟨D, support, _, allowed, weight⟩ := P.combine_rows _ _
    (oneSolo_support a (hH.sub ha)) (oneSolo_support b (hH.sub hbH))
    (by simpa using hne) (by simpa [Misses] using hn)
    (P.oneSolo_allowed a _) (P.oneSolo_allowed b _)
  apply P.pack_covered D (fun c => (support c).trans
    (Finset.union_subset (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_subset_iff.mpr hbH))) allowed
  have h₁ := P.weighted_oneSolo hm (hH.sub ha)
  have h₂ := P.weighted_oneSolo hm (hH.sub hbH)
  have ht : P.repeats = 0 := by have := P.repeats_le; omega
  rw [← hH.neighbors_eq ha, hd₁, hb, ht] at h₁
  rw [← hH.neighbors_eq hbH, hd₂, hb, ht] at h₂
  rw [weight, hc]
  push_cast at h₁ h₂ ⊢
  linarith

private theorem pack_isolated_edge {H : Finset F.Vertex} (hH : ComponentWithin S H)
    (hb : S.φ.b = 2) (hc : H.card = 2) (hcl : Clique F H) : Nonempty (Packing P H) := by
  classical
  have hbd (v : F.Vertex) (hv : v ∈ H) : (neighbors F (S.φ.B \ H) v).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,ha⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxB,hn⟩ := Finset.mem_sdiff.mp hx
    exact hn (hH.closed v hv x hxB ha)
  let D (c : Fin k) : Row S c := Representatives.of_block H H hH.sub (hc.trans hb.symm) hcl
    (by rw [Finset.sum_eq_zero hbd,ite_eq_left hb]) (Finset.Subset.refl _) (by omega)
  apply P.pack_covered D
  · intro c
    simp [D,Representatives.support,Representatives.of_block]
  · intro _ _ h
    exact (Finset.notMem_empty _ h).elim
  · have he : (H.card : ℚ) = S.φ.b := by exact_mod_cast hc.trans hb.symm
    simpa [weighted, D, Representatives.wp, Representatives.of_block, he] using P.sum_weight.ge

set_option maxHeartbeats 1000000 in
theorem pack_component_two (hm : Minimal k s F) {H : Finset F.Vertex}
    (hH : ComponentWithin S H) (hb : S.φ.b = 2) (hs : S.φ.SparseTwo) : Nonempty (Packing P H) := by
  classical
  have hd (v : F.Vertex) (hv : v ∈ H) : (neighbors F H v).card ≤ 2 :=
    (congrArg Finset.card (hH.neighbors_eq hv)).trans_le ((S.φ.residual_degree hm v (hH.sub hv)).trans_eq hb)
  by_cases hn : ∃ r ∈ H, (neighbors F H r).card = 2
  · obtain ⟨r,hr,hrD⟩ := hn
    obtain ⟨a, b, hab, hNr⟩ := Finset.card_eq_two.mp hrD
    have ha : a ∈ neighbors F H r := hNr ▸ Finset.mem_insert_self _ _
    have hbN : b ∈ neighbors F H r := hNr ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    obtain ⟨haH,hra⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbH,hrb⟩ := Finset.mem_filter.mp hbN
    have hcap (v : F.Vertex) (hv : v ∈ H) (h : F.graph.Adj r v) : (neighbors F H v).card ≤ 1 := by
      have hdeg := hd v hv
      have hne : (neighbors F H v).card ≠ 2 := fun e =>
        hs hb r (hH.sub hr) v (hH.sub hv) ((congrArg Finset.card (hH.neighbors_eq hr)).symm.trans hrD)
          ((congrArg Finset.card (hH.neighbors_eq hv)).symm.trans e) h
      omega
    have hone (v : F.Vertex) (hv : v ∈ H) (h : F.graph.Adj r v) : neighbors F H v = {r} := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hr,h.symm⟩)
      · rw [Finset.card_singleton]
        exact hcap v hv h
    have hNa := hone a haH hra
    have hNb := hone b hbH hrb
    let K : Finset F.Vertex := {r,a,b}
    have hsubset : K ⊆ H := Finset.insert_subset_iff.mpr ⟨hr,Finset.insert_subset_iff.mpr
      ⟨haH,Finset.singleton_subset_iff.mpr hbH⟩⟩
    have hK : K = H := hH.connected.closed_subset_eq hsubset ⟨r,Finset.mem_insert_self _ _⟩ (by
      intro u hu v hv h
      have hvN : v ∈ neighbors F H u := Finset.mem_filter.mpr ⟨hv,h⟩
      simp only [K,Finset.mem_insert,Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl
      · exact Or.inr (by simpa [hNr] using hvN)
      · exact Or.inl (Finset.mem_singleton.mp (hNa ▸ hvN))
      · exact Or.inl (Finset.mem_singleton.mp (hNb ▸ hvN)))
    have hcard : H.card = 3 := by rw [← hK]; simp [K,hra.ne,hrb.ne,hab]
    have hmiss : ¬ F.graph.Adj a b := fun h =>
      hrb.ne.symm (Finset.mem_singleton.mp (hNa ▸ Finset.mem_filter.mpr ⟨hbH,h⟩))
    exact P.pack_three_path hm hH hb haH hbH hab hmiss hcard
      (by rw [hNa,Finset.card_singleton]) (by rw [hNb,Finset.card_singleton])
  · obtain ⟨a,ha⟩ := hH.nonempty
    have hcap (v : F.Vertex) (hv : v ∈ H) : (neighbors F H v).card ≤ 1 := by
      have h := hd v hv
      have h' : (neighbors F H v).card ≠ 2 := fun h => hn ⟨v,hv,h⟩
      omega
    by_cases h0 : (neighbors F H a).card = 0
    · have hEq : ({a} : Finset F.Vertex) = H := hH.connected.closed_subset_eq
        (Finset.singleton_subset_iff.mpr ha) ⟨a,Finset.mem_singleton_self _⟩ (by
          intro u hu v hv h
          rw [Finset.mem_singleton.mp hu] at h
          have hvN : v ∈ neighbors F H a := Finset.mem_filter.mpr ⟨hv,h⟩
          exact (Finset.notMem_empty _ (Finset.card_eq_zero.mp h0 ▸ hvN)).elim)
      exact P.pack_singleton hm hH hEq.symm
    · obtain ⟨b,hbN⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      obtain ⟨hbH,hab⟩ := Finset.mem_filter.mp hbN
      have haN : a ∈ neighbors F H b := Finset.mem_filter.mpr ⟨ha,hab.symm⟩
      have hNa := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hbN)
        (by simpa using hcap a ha)).symm
      have hNb := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr haN)
        (by simpa using hcap b hbH)).symm
      let K : Finset F.Vertex := {a,b}
      have hEq : K = H := hH.connected.closed_subset_eq
        (Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hbH⟩) ⟨a,Finset.mem_insert_self _ _⟩ (by
          intro u hu v hv h
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact Finset.mem_insert_of_mem (hNa ▸ Finset.mem_filter.mpr ⟨hv,h⟩)
          · have he := Finset.mem_singleton.mp hu
            have hvN : v ∈ neighbors F H b := Finset.mem_filter.mpr ⟨hv,he ▸ h⟩
            exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hNb ▸ hvN))))
      have hcard : H.card = 2 := by rw [← hEq]; simp [K,hab.ne]
      have hcl : Clique F H := clique_of_full_degrees (fun v hv => by
        rw [hcard]
        have hvK := hEq.symm ▸ hv
        rcases Finset.mem_insert.mp hvK with rfl | h
        · rw [hNa]; simp
        · rw [Finset.mem_singleton.mp h,hNb]; simp)
      exact P.pack_isolated_edge hH hb hcard hcl

end CountContext

end
end ChenLihWu.Certificate
