module

public import Certificate.AccessBasics
public import Certificate.ColoringGlue

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

namespace Almost

variable {F : FiniteGraph} {k s : ℕ}

def FixedExterior (φ ψ : Almost F k s) : Prop :=
  ψ.uncolored = φ.uncolored ∧ ∀ c, c ∉ φ.accessible → ψ.cls c = φ.cls c

theorem exterior_color {φ ψ : Almost F k s} (h : φ.FixedExterior ψ)
    (y : F.Vertex) (hy : y ∈ φ.B) : ψ.color y = φ.color y := by
  cases he : φ.color y with
  | none =>
    have hyu := (φ.uncolored_iff y).mp he
    have hψ : y = ψ.uncolored := hyu.trans h.1.symm
    exact (ψ.uncolored_iff y).mpr hψ
  | some c =>
    have hca : c ∉ φ.accessible := by
      intro hc
      exact (Finset.mem_sdiff.mp hy).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,hc,he⟩)
    have hyc : y ∈ φ.cls c := by simpa [cls,fiber] using he
    rw [← h.2 c hca] at hyc
    simpa [cls,fiber] using hyc

theorem frame_class_sub {φ ψ : Almost F k s} (h : φ.FixedExterior ψ)
    (c : Fin k) (hc : c ∈ φ.accessible) : ψ.cls c ⊆ φ.A := by
  intro v hv
  by_contra hn
  have hvB : v ∈ φ.B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩
  have hcol : φ.color v = some c := by
    rw [← exterior_color h v hvB]
    simpa [cls,fiber] using hv
  exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,hc,hcol⟩)

theorem frame_colored {φ ψ : Almost F k s} (h : φ.FixedExterior ψ)
    (v : F.Vertex) (hv : v ∈ φ.A) :
    ψ.color v = some (ψ.totalColor v) ∧ ψ.totalColor v ∈ φ.accessible := by
  have hne : v ≠ ψ.uncolored := by
    intro he
    have hnone : φ.color v = none := (φ.uncolored_iff v).mpr (he.trans h.1)
    obtain ⟨_,c,hc,hcol⟩ := Finset.mem_filter.mp hv
    simp [hnone] at hcol
  have hcol := ψ.color_eq_some_total hne
  refine ⟨hcol,?_⟩
  by_contra hn
  have hvc : v ∈ ψ.cls (ψ.totalColor v) := by simpa [cls,fiber] using hcol
  rw [h.2 _ hn] at hvc
  have hvo : φ.color v = some (ψ.totalColor v) := by simpa [cls,fiber] using hvc
  obtain ⟨_,c,hc,hvcol⟩ := Finset.mem_filter.mp hv
  have he : c = ψ.totalColor v := Option.some.inj (hvcol.symm.trans hvo)
  exact hn (he ▸ hc)

end Almost

namespace State

variable {F : FiniteGraph} {k s : ℕ}

/-- Replace `N` in the small class by an independent residual set `U` larger by one.
The other accessible classes keep their vertices. An equitable coloring on the
complement then completes the coloring of the whole graph. -/
theorem complete_by_replacing_small (hm : Minimal k s F) (S : State F k s) (ψ : Almost F k s)
    (hsmall : ψ.small ∈ S.φ.accessible)
    (hclasses : ∀ v, v ∈ S.φ.A ↔ ∃ c ∈ S.φ.accessible, v ∈ ψ.cls c)
    (U N : Finset F.Vertex) (hUB : U ⊆ S.φ.B) (hN : N ⊆ ψ.cls ψ.small)
    (hcard : U.card = N.card + 1) (hind : Independent F U)
    (hmiss : ∀ u ∈ U, ∀ v ∈ ψ.cls ψ.small \ N, ¬ F.graph.Adj u v)
    (hrest : (F.induced ((S.φ.B \ U) ∪ N)).Equitable S.φ.b) : F.Equitable k := by
  classical
  let H := (S.φ.A \ N) ∪ U
  let J := (S.φ.B \ U) ∪ N
  let α := {c : Fin k // c ∈ S.φ.accessible}
  let K (c : α) := if c.val = ψ.small then U ∪ (ψ.cls c.val \ N) else ψ.cls c.val
  have hA {c : Fin k} (hc : c ∈ S.φ.accessible) : ψ.cls c ⊆ S.φ.A :=
    fun v hv => (hclasses v).2 ⟨c, hc, hv⟩
  have hNA : N ⊆ S.φ.A := hN.trans (hA hsmall)
  have hUA : Disjoint U S.φ.A := Finset.disjoint_left.mpr fun _ hu =>
    (Finset.mem_sdiff.mp (hUB hu)).2
  have hother {c : Fin k} (hc : c ≠ ψ.small) : Disjoint (ψ.cls c) N :=
    Finset.disjoint_left.mpr fun _ hv hn => hc (ψ.classes_eq_of_mem hv (hN hn))
  have hsub (c : α) : K c ⊆ H := by
    by_cases hc : c.val = ψ.small
    · simp only [K, ite_eq_left hc]
      exact Finset.union_subset Finset.subset_union_right
        ((Finset.sdiff_subset_sdiff (hA c.property) (Finset.Subset.refl N)).trans
          Finset.subset_union_left)
    · simp only [K, ite_eq_right hc]
      intro v hv
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hA c.property hv,
        fun hn => Finset.disjoint_left.mp (hother hc) hv hn⟩)
  have hcover (v : F.Vertex) (hv : v ∈ H) : ∃ c, v ∈ K c := by
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨c, hc, hvc⟩ := (hclasses v).1 (Finset.mem_sdiff.mp hv).1
      refine ⟨⟨c, hc⟩, ?_⟩
      by_cases hs : c = ψ.small
      · simp only [K, hs, ite_true, Finset.mem_union, Finset.mem_sdiff]
        exact Or.inr ⟨hs ▸ hvc, (Finset.mem_sdiff.mp hv).2⟩
      · simpa [K, hs] using hvc
    · exact ⟨⟨ψ.small, hsmall⟩, by simp [K, hv]⟩
  have hdis {c d : α} (hcd : c ≠ d) : Disjoint (K c) (K d) := by
    have hsep : Disjoint (ψ.cls c.val) (ψ.cls d.val) :=
      Finset.disjoint_left.mpr fun _ hv hw => hcd (Subtype.ext (ψ.classes_eq_of_mem hv hw))
    by_cases hc : c.val = ψ.small <;> by_cases hd : d.val = ψ.small
    · exact (hcd (Subtype.ext (hc.trans hd.symm))).elim
    · simpa only [K, ite_eq_left hc, ite_eq_right hd] using Finset.disjoint_union_left.mpr
        ⟨hUA.mono_right (hA d.property), hsep.mono_left Finset.sdiff_subset⟩
    · simpa only [K, ite_eq_right hc, ite_eq_left hd] using Finset.disjoint_union_right.mpr
        ⟨hUA.symm.mono_left (hA c.property), hsep.mono_right Finset.sdiff_subset⟩
    · simpa only [K, ite_eq_right hc, ite_eq_right hd] using hsep
  have hInd (c : α) : Independent F (K c) := by
    by_cases hc : c.val = ψ.small
    · simp only [K, ite_eq_left hc, hc]
      exact hind.union ((ψ.cls_independent _).mono Finset.sdiff_subset) hmiss
    · simpa only [K, ite_eq_right hc] using ψ.cls_independent c.val
  have hsize (c : α) : (K c).card = s := by
    have hold : (ψ.cls c.val).card = if c.val = ψ.small then s - 1 else s := ψ.sizes _
    by_cases hc : c.val = ψ.small
    · have hs : 0 < s := by
        have hn : 0 < F.order := Fintype.card_pos_iff.mpr ⟨ψ.uncolored⟩
        rw [hm.order_eq] at hn
        exact Nat.pos_of_mul_pos_left hn
      have hcount := Finset.card_sdiff_add_card_eq_card (hc.symm ▸ hN : N ⊆ ψ.cls c.val)
      simp only [K, ite_eq_left hc]
      rw [Finset.card_union_of_disjoint
        (hUA.mono_right (Finset.sdiff_subset.trans (hA c.property)))]
      rw [ite_eq_left hc] at hold
      omega
    · simpa only [K, ite_eq_right hc] using hold
  obtain ⟨l, hl⟩ := coloring_of_classes K hsub hcover (fun h => hdis h) hInd
  have hJ : J.card = S.φ.b * s := by
    have hBN : Disjoint (S.φ.B \ U) N := Finset.disjoint_left.mpr fun _ hv hn =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2 (hNA hn)
    have hB := S.φ.B_card
    have hremoved := Finset.card_sdiff_add_card_eq_card hUB
    dsimp only [J]
    rw [Finset.card_union_of_disjoint hBN]
    omega
  have hpalette : Fintype.card α + S.φ.b = k := by
    simp only [α, Fintype.card_coe]
    exact S.φ.a_add_b
  apply glue_equitable (H := H) (J := J) ?_ ?_ l (fun c => (hl c).trans (hsize c)) hpalette hJ hrest
  · ext v
    simp only [H, J, Almost.B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
      iff_true]
    tauto
  · apply Finset.disjoint_left.mpr
    intro v hv hw
    have hUN : v ∈ U → v ∈ N → False := fun hu hn => Finset.disjoint_left.mp hUA hu (hNA hn)
    simp only [H, J, Almost.B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and] at hv hw
    tauto

/-- Lemma 3.3(i)'s contradiction: any residual vertex missing a small class
on the fixed accessible side can complete the coloring. -/
theorem fill_fixed_side (hm : Minimal k s F) (S : State F k s) (ψ : Almost F k s)
    (hframe : S.φ.FixedExterior ψ) (hsmall : ψ.small ∈ S.φ.accessible)
    (y : F.Vertex) (hy : y ∈ S.φ.B)
    (hmiss : ∀ v ∈ ψ.cls ψ.small, ¬ F.graph.Adj y v) : F.Equitable k := by
  have hclasses (v : F.Vertex) : v ∈ S.φ.A ↔ ∃ c ∈ S.φ.accessible, v ∈ ψ.cls c := by
    constructor
    · intro hv
      obtain ⟨hcol, hc⟩ := Almost.frame_colored hframe v hv
      exact ⟨ψ.totalColor v, hc, by simpa [Almost.cls, fiber] using hcol⟩
    · rintro ⟨c, hc, hv⟩
      exact Almost.frame_class_sub hframe c hc hv
  apply complete_by_replacing_small hm S ψ hsmall hclasses {y} ∅
  · exact Finset.singleton_subset_iff.mpr hy
  · exact Finset.empty_subset _
  · simp
  · intro v hv w hw
    rw [Finset.mem_singleton.mp hv, Finset.mem_singleton.mp hw]
    exact F.graph.irrefl
  · simpa using hmiss
  · simpa only [Finset.sdiff_singleton_eq_erase, Finset.union_empty] using S.balanced_residual hm y hy

theorem sees_fixed_small (hm : Minimal k s F) (S : State F k s) (ψ : Almost F k s)
    (hframe : S.φ.FixedExterior ψ) (hsmall : ψ.small ∈ S.φ.accessible)
    (y : F.Vertex) (hy : y ∈ S.φ.B) :
    ∃ v ∈ ψ.cls ψ.small, F.graph.Adj y v := by
  by_contra hn
  push Not at hn
  exact hm.bad (fill_fixed_side hm S ψ hframe hsmall y hy hn)

end State

end
end ChenLihWu.Certificate
