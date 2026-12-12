module

public import Certificate.CountPackets

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CountContext

variable {F : FiniteGraph} {k s : ℕ} {S : State F k s} (P : CountContext S)

set_option maxHeartbeats 1200000 in
private theorem Packing.append {X Y : Finset F.Vertex}
    (A : Packing P X) (B : Packing P Y) (hd : Disjoint X Y) (hmiss : Misses F X Y) :
    Nonempty (Packing P (X ∪ Y)) := by
  classical
  obtain ⟨D, support, contacts, allowed, weight⟩ := P.combine_rows A.atClass B.atClass
    A.support B.support (hd.mono A.covered_sub B.covered_sub)
    (hmiss.mono A.covered_sub B.covered_sub) A.allowed B.allowed
  let K := A.covered ∪ B.covered
  let U := X \ A.covered
  let V := Y \ B.covered
  have hUn : (X ∪ Y) \ K = U ∪ V := by
    ext x
    simp only [K,U,V,Finset.mem_union,Finset.mem_sdiff]
    have hA (h : x ∈ A.covered) (hY : x ∈ Y) := Finset.disjoint_left.mp hd (A.covered_sub h) hY
    have hB (h : x ∈ B.covered) (hX : x ∈ X) := Finset.disjoint_left.mp hd hX (B.covered_sub h)
    tauto
  refine ⟨⟨K,Finset.union_subset_union A.covered_sub B.covered_sub,D,support,?_,allowed,?_,?_⟩⟩
  · intro c
    rw [contacts,hUn]
    have hA := (A.atClass c).contactsUsed_subset_support.trans ((A.support c).trans A.covered_sub)
    have hB := (B.atClass c).contactsUsed_subset_support.trans ((B.support c).trans B.covered_sub)
    exact ((A.misses c).union_right (hmiss.mono hA Finset.sdiff_subset)).union_left
      ((hmiss.symm.mono hB Finset.sdiff_subset).union_right (B.misses c))
  · change 2 * ((A.covered ∪ B.covered).card : ℚ) -
      P.rate * lossRatio S * P.budget (X ∪ Y) ≤ P.weighted D
    rw [Finset.card_union_of_disjoint (hd.mono A.covered_sub B.covered_sub),P.sum_budget_union hd,weight]
    push_cast
    nlinarith [A.estimate,B.estimate]
  · intro L hL
    rw [hUn] at hL ⊢
    obtain ⟨f,hf⟩ := A.color L (fun x hx => hL x (Finset.mem_union_left _ hx))
    obtain ⟨g,hg⟩ := B.color L (fun x hx => hL x (Finset.mem_union_right _ hx))
    refine hf.join_reduced (hg.raiseLists ?_) (hd.mono Finset.sdiff_subset Finset.sdiff_subset)
    intro x hx c hc
    refine Finset.mem_sdiff.mpr ⟨hc,?_⟩
    intro he
    obtain ⟨y,hy,_⟩ := Finset.mem_image.mp he
    obtain ⟨hy,ha⟩ := Finset.mem_filter.mp hy
    exact hmiss y (Finset.mem_sdiff.mp hy).1 x (Finset.mem_sdiff.mp hx).1 ha.symm

set_option maxHeartbeats 1200000 in
private theorem pack_all_aux (hm : Minimal k s F) (hTwo : S.φ.SparseTwo)
    (X : Finset F.Vertex) (hXB : X ⊆ S.φ.B)
    (hclosed : ∀ x ∈ X, ∀ y ∈ S.φ.B, F.graph.Adj x y → y ∈ X) :
    Nonempty (Packing P X) := by
  classical
  by_cases hn : X.Nonempty
  · obtain ⟨a,ha⟩ := hn
    let H := piece F X a
    let Y := X \ H
    have hHX : H ⊆ X := piece_sub _ _
    have haH : a ∈ H := mem_piece_self ha
    have hH : ComponentWithin S H :=
      ⟨hHX.trans hXB,fun x hx y hy h => piece_closed hx (hclosed x (hHX hx) y hy h) h,
        piece_connected ha,⟨a,haH⟩⟩
    have hY : Y ⊆ S.φ.B := Finset.sdiff_subset.trans hXB
    have hcl (x : F.Vertex) (hx : x ∈ Y) (y : F.Vertex) (hy : y ∈ S.φ.B) (h : F.graph.Adj x y) :
        y ∈ Y := by
      obtain ⟨hxX,hxH⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hclosed x hxX y hy h,fun hyH => hxH (hH.closed y hyH x (hXB hxX) h.symm)⟩
    have hres : Nonempty (Packing P H) := by
      by_cases hb : S.φ.b = 2
      · exact P.pack_component_two hm hH hb hTwo
      · exact P.pack_component_large hm hH (by have := P.residual_ge; omega)
    obtain ⟨A⟩ := hres
    obtain ⟨B⟩ := pack_all_aux hm hTwo Y hY hcl
    have hU : H ∪ Y = X := by rw [Finset.union_comm]; exact Finset.sdiff_union_of_subset hHX
    rw [← hU]
    exact Packing.append P A B Finset.disjoint_sdiff (fun x hx y hy e =>
      (Finset.mem_sdiff.mp hy).2 (hH.closed x hx y (hY hy) e))
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    subst X
    apply P.pack_covered (fun _ => Representatives.empty)
    · simp [Representatives.empty_support]
    · intro _ _ h
      exact (Finset.notMem_empty _ h).elim
    · simp [weighted,Representatives.empty_wp]
termination_by X.card
decreasing_by
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,?_⟩)
  intro he
  change Y = X at he
  have hAY : a ∈ Y := by rw [he]; exact ha
  exact (Finset.mem_sdiff.mp hAY).2 haH

theorem pack_all (hm : Minimal k s F) (hTwo : S.φ.SparseTwo) :
    Nonempty (Packing P S.φ.B) :=
  P.pack_all_aux hm hTwo _ (Finset.Subset.refl _) (fun _ _ _ hv _ => hv)

end CountContext

end
end ChenLihWu.Certificate
