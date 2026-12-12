module

public import Certificate.ProposalBound

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open scoped BigOperators

theorem matching_of_hall {F : FiniteGraph} (Y L : Finset F.Vertex)
    (h : ∀ U ⊆ Y, U.card ≤ (contacts F L U).card) :
    Nonempty (NeighborMatching F Y L) := by
  classical
  have hh (A : Finset {y // y ∈ Y}) :
      A.card ≤ (A.biUnion (fun y => neighbors F L y.val)).card := by
    let U := A.image Subtype.val
    have hUY : U ⊆ Y := by
      intro y hy
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
      exact v.property
    have hc : U.card = A.card := Finset.card_image_of_injective _ Subtype.val_injective
    have he : contacts F L U = A.biUnion (fun y => neighbors F L y.val) := by
      ext v
      simp [contacts,U]
    simpa only [hc,he] using h U hUY
  obtain ⟨f,hf,hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun y : {y // y ∈ Y} => neighbors F L y.val)).mp hh
  refine ⟨{
    embedding := {
      toFun := fun y => ⟨f y,(Finset.mem_filter.mp (hmem y)).1⟩
      inj' := by
        intro x y he
        apply hf
        exact congrArg (fun v : {v // v ∈ L} => v.val) he }
    adjacent := fun y => (Finset.mem_filter.mp (hmem y)).2 }⟩

/-- A smallest Hall-deficient subset has deficiency one and every vertex
of its neighborhood sees it at least twice. This is purely finite matching
theory and introduces no theorem-specific assumption. -/
theorem minimal_hall_defect {F : FiniteGraph} (Y L : Finset F.Vertex)
    (hno : ¬ Nonempty (NeighborMatching F Y L)) :
    ∃ U ⊆ Y, (contacts F L U).card + 1 = U.card ∧
      ∀ v ∈ contacts F L U, 2 ≤ (neighbors F U v).card := by
  classical
  have hex : ∃ U ⊆ Y, (contacts F L U).card < U.card := by
    by_contra hn
    push Not at hn
    exact hno (matching_of_hall Y L hn)
  let S := Y.powerset.filter (fun U => (contacts F L U).card < U.card)
  have hS : S.Nonempty := by
    obtain ⟨U,hUY,hdef⟩ := hex
    exact ⟨U,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUY,hdef⟩⟩
  obtain ⟨U,hU,hmin⟩ := Finset.exists_min_image S Finset.card hS
  have hUY := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
  have hdef := (Finset.mem_filter.mp hU).2
  let N := contacts F L U
  change N.card < U.card at hdef
  have hremove (x : F.Vertex) (hx : x ∈ U) :
      (U.erase x).card ≤ (contacts F L (U.erase x)).card := by
    by_contra hn
    have hmem : U.erase x ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hUY),by omega⟩
    have hm := hmin (U.erase x) hmem
    have he := Finset.card_erase_of_mem hx
    have hp : 0 < U.card := Finset.card_pos.mpr ⟨x,hx⟩
    omega
  have hcard : N.card + 1 = U.card := by
    have hpos : 0 < U.card := by omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
    have hl := hremove x hx
    have hu := Finset.card_le_card (contacts_mono (L := L) (Finset.erase_subset x U))
    change (contacts F L (U.erase x)).card ≤ N.card at hu
    rw [Finset.card_erase_of_mem hx] at hl
    omega
  refine ⟨U,hUY,hcard,?_⟩
  intro v hv
  by_contra hn
  have hle : (neighbors F U v).card ≤ 1 := by omega
  obtain ⟨_,x,hx,hxv⟩ := mem_contacts.mp hv
  have hxN : x ∈ neighbors F U v := Finset.mem_filter.mpr ⟨hx,hxv.symm⟩
  have hunique (y : F.Vertex) (hy : y ∈ U) (hyv : F.graph.Adj y v) : y = x :=
    Finset.card_le_one.mp hle y (Finset.mem_filter.mpr ⟨hy,hyv.symm⟩) x hxN
  have hsub : contacts F L (U.erase x) ⊆ N.erase v := by
    intro w hw
    have hwN : w ∈ N := contacts_mono (Finset.erase_subset x U) hw
    refine Finset.mem_erase.mpr ⟨?_,hwN⟩
    intro he
    subst w
    obtain ⟨_,y,hy,hyv⟩ := mem_contacts.mp hw
    exact (Finset.mem_erase.mp hy).1 (hunique y (Finset.mem_erase.mp hy).2 hyv)
  have hl := hremove x hx
  have hu := Finset.card_le_card hsub
  have hvN : v ∈ N := hv
  rw [Finset.card_erase_of_mem hx] at hl
  rw [Finset.card_erase_of_mem hvN] at hu
  have hp : 0 < N.card := Finset.card_pos.mpr ⟨v,hvN⟩
  omega

/-- In a deficiency-one set with degree at most two, at most two contacts
can lie outside its prescribed neighborhood. If there are two, every source
vertex has degree exactly two. -/
theorem defect_outer_bound {F : FiniteGraph} (U L C : Finset F.Vertex) (hLC : L ⊆ C)
    (hcard : (contacts F L U).card + 1 = U.card)
    (htwo : ∀ v ∈ contacts F L U, 2 ≤ (neighbors F U v).card)
    (hdeg : ∀ u ∈ U, (neighbors F C u).card ≤ 2) :
    let H := contacts F C U \ contacts F L U
    H.card ≤ 2 ∧ (H.card = 2 → ∀ u ∈ U, (neighbors F C u).card = 2) := by
  classical
  let N := contacts F L U
  let H := contacts F C U \ N
  change H.card ≤ 2 ∧ _
  have hdis : Disjoint N H := Finset.disjoint_left.mpr
    (fun _ hn hh => (Finset.mem_sdiff.mp hh).2 hn)
  have hsub : N ∪ H ⊆ C := by
    intro v hv
    rcases Finset.mem_union.mp hv with hn | hh
    · exact hLC (mem_contacts.mp hn).1
    · exact (mem_contacts.mp (Finset.mem_sdiff.mp hh).1).1
  have hNlower : 2 * N.card ≤ ∑ v ∈ N, (neighbors F U v).card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum htwo
  have hHlower : H.card ≤ ∑ v ∈ H, (neighbors F U v).card := by
    have hp (v : F.Vertex) (hv : v ∈ H) : 1 ≤ (neighbors F U v).card := by
      obtain ⟨_,u,hu,ha⟩ := mem_contacts.mp (Finset.mem_sdiff.mp hv).1
      exact Finset.card_pos.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,ha.symm⟩⟩
    simpa using Finset.sum_le_sum hp
  have hcharge : 2 * N.card + H.card ≤ ∑ u ∈ U, (neighbors F C u).card := by
    calc
      _ ≤ (∑ v ∈ N, (neighbors F U v).card) + ∑ v ∈ H, (neighbors F U v).card := by omega
      _ = ∑ v ∈ N ∪ H, (neighbors F U v).card := (Finset.sum_union hdis).symm
      _ ≤ ∑ v ∈ C, (neighbors F U v).card :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = ∑ u ∈ U, (neighbors F C u).card := (edge_count F U C).symm
  have hupper : (∑ u ∈ U, (neighbors F C u).card) ≤ 2 * U.card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum hdeg
  change N.card + 1 = U.card at hcard
  refine ⟨by omega,?_⟩
  intro hH
  change H.card = 2 at hH
  intro u hu
  apply le_antisymm (hdeg u hu)
  by_contra hn
  have hlt : (neighbors F C u).card < 2 := by omega
  have hs := Finset.sum_lt_sum hdeg ⟨u,hu,hlt⟩
  simp only [Finset.sum_const_nat] at hs
  omega

end
end ChenLihWu.Certificate
