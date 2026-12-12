module

public import Certificate.Colorings

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

namespace FiniteGraph

theorem colorClassSize_comp_iso {H J : FiniteGraph} (e : H.graph ≃g J.graph)
    {p : ℕ} (f : J.graph.Coloring (Fin p)) (i : Fin p) :
    colorClassSize (f.comp e.toHom) i = colorClassSize f i :=
  Fintype.card_congr (e.toEquiv.subtypeEquiv (fun _ => Iff.rfl))

theorem colorClassSize_sum {H J : FiniteGraph} {p : ℕ}
    (f : H.graph.Coloring (Fin p)) (g : J.graph.Coloring (Fin p)) (i : Fin p) :
    colorClassSize (f.sum g) i = colorClassSize f i + colorClassSize g i := by
  classical
  simp only [colorClassSize, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.subtypeSum (p := fun v => (f.sum g) v = i))).trans Nat.card_sum

/-- Color a disjoint sum from its summands. Each color class has the sum of the two sizes. -/
theorem coloring_of_sum {F H J : FiniteGraph} {p : ℕ} (e : F.graph ≃g (H.sum J).graph)
    (f : H.graph.Coloring (Fin p)) (g : J.graph.Coloring (Fin p)) :
    ∃ h : F.graph.Coloring (Fin p), ∀ i, colorClassSize h i = colorClassSize f i + colorClassSize g i :=
  ⟨(f.sum g).comp e.toHom, fun i => (colorClassSize_comp_iso e (f.sum g) i).trans (colorClassSize_sum f g i)⟩

end FiniteGraph

/-- A partition into independent classes colors an induced graph with the prescribed class sizes. -/
theorem coloring_of_classes {F : FiniteGraph} {H : Finset F.Vertex} {α : Type}
    (K : α → Finset F.Vertex) (hsub : ∀ c, K c ⊆ H)
    (hcover : ∀ v ∈ H, ∃ c, v ∈ K c) (hdis : ∀ {c d}, c ≠ d → Disjoint (K c) (K d))
    (hind : ∀ c, Independent F (K c)) :
    ∃ f : (F.induced H).graph.Coloring α, ∀ c, Nat.card {v : H // f v = c} = (K c).card := by
  classical
  let label (v : H) := (hcover v.val v.property).choose
  have hlabel (v : H) : v.val ∈ K (label v) := (hcover v.val v.property).choose_spec
  let f : (F.induced H).graph.Coloring α := SimpleGraph.Coloring.mk label
    (fun {v w} ha he => hind _ v.val (hlabel v) w.val (he.symm ▸ hlabel w) ha)
  have hmem (c : α) (v : H) : f v = c ↔ v.val ∈ K c := by
    refine ⟨fun he => he ▸ hlabel v, ?_⟩
    intro hv
    by_contra hne
    exact Finset.disjoint_left.mp (hdis hne) (hlabel v) hv
  refine ⟨f, fun c => ?_⟩
  let e := (Equiv.subtypeEquivRight (hmem c)).trans
    (Equiv.subtypeSubtypeEquivSubtype (fun hv => hsub c hv))
  exact (Nat.card_congr e).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])

/-- An independent induced subgraph has an equitable coloring with one color. -/
theorem Independent.equitable_one {F : FiniteGraph} {X : Finset F.Vertex}
    (h : Independent F X) : (F.induced X).Equitable 1 := by
  let f : (F.induced X).graph.Coloring (Fin 1) := SimpleGraph.Coloring.mk (fun _ => 0)
    (fun {v w} ha => (h v.val v.property w.val w.property ha).elim)
  exact ⟨f, fun i j => by rw [Subsingleton.elim j i]; omega⟩

/-- Two disjoint independent shores whose sizes differ by at most one give an
equitable two-coloring of the induced graph they cover. -/
theorem FiniteGraph.equitable_two_of_shores {F : FiniteGraph} {J L R : Finset F.Vertex}
    (hJ : L ∪ R = J) (hd : Disjoint L R) (hl : Independent F L) (hr : Independent F R)
    (hL : L.card ≤ R.card + 1) (hR : R.card ≤ L.card + 1) : (F.induced J).Equitable 2 := by
  let K (c : Fin 2) := if c = 0 then L else R
  have hsub (c : Fin 2) : K c ⊆ J := by
    dsimp only [K]
    split
    · exact hJ ▸ Finset.subset_union_left
    · exact hJ ▸ Finset.subset_union_right
  have hcover (v : F.Vertex) (hv : v ∈ J) : ∃ c, v ∈ K c := by
    rcases Finset.mem_union.mp (hJ.symm ▸ hv) with hv | hv
    · exact ⟨0, hv⟩
    · exact ⟨1, hv⟩
  have hdis {c d : Fin 2} (h : c ≠ d) : Disjoint (K c) (K d) := by
    fin_cases c <;> fin_cases d <;> first | exact (h rfl).elim | exact hd | exact hd.symm
  have hind (c : Fin 2) : Independent F (K c) := by
    fin_cases c
    · exact hl
    · exact hr
  obtain ⟨f, hf⟩ := coloring_of_classes K hsub hcover (fun h => hdis h) hind
  have size (c : Fin 2) : colorClassSize f c = (K c).card := by
    unfold colorClassSize
    rw [← Nat.card_eq_fintype_card]
    exact hf c
  refine ⟨f, fun c d => ?_⟩
  simp only [size, K]
  split <;> split <;> omega

/-- Join colorings on a partition using disjoint color palettes. No assumption
on the edges crossing the partition is needed. -/
theorem glue_uniform {F : FiniteGraph} {α β : Type} [Fintype α] [Fintype β]
    (H J : Finset F.Vertex) (hcover : ∀ v, v ∈ H ∨ v ∈ J) (hdis : Disjoint H J)
    (l : (F.induced H).graph.Coloring α) (r : (F.induced J).graph.Coloring β)
    (k s : ℕ) (hpalette : Fintype.card α + Fintype.card β = k)
    (hl : ∀ a, Nat.card {v : {v // v ∈ H} // l v = a} = s)
    (hr : ∀ b, Nat.card {v : {v // v ∈ J} // r v = b} = s) : F.Equitable k := by
  classical
  have hinJ (v : F.Vertex) (hv : v ∉ H) : v ∈ J := (hcover v).resolve_left hv
  have hnotH (v : F.Vertex) (hv : v ∈ J) : v ∉ H :=
    fun h => Finset.disjoint_left.mp hdis h hv
  let f (v : F.Vertex) : α ⊕ β :=
    if hv : v ∈ H then .inl (l ⟨v,hv⟩) else .inr (r ⟨v,hinJ v hv⟩)
  have hproper {v w : F.Vertex} (hadj : F.graph.Adj v w) : f v ≠ f w := by
    by_cases hv : v ∈ H <;> by_cases hw : w ∈ H
    · simpa only [f,dite_eq_left hv,dite_eq_left hw,ne_eq,Sum.inl.injEq] using
        l.valid (show (F.induced H).graph.Adj ⟨v,hv⟩ ⟨w,hw⟩ from hadj)
    · simp [f,hv,hw]
    · simp [f,hv,hw]
    · simpa only [f,dite_eq_right hv,dite_eq_right hw,ne_eq,Sum.inr.injEq] using
        r.valid (show (F.induced J).graph.Adj ⟨v,hinJ v hv⟩ ⟨w,hinJ w hw⟩ from hadj)
  -- A tagged color can occur only on the side carrying its palette.
  have fiber_on_side (S : Finset F.Vertex) (color : S → α ⊕ β) (d : α ⊕ β)
      (agrees : ∀ v : S, f v = color v) (inside : ∀ v, f v = d → v ∈ S) :
      Nat.card {v // f v = d} = Nat.card {v : S // color v = d} := by
    let e := (Equiv.subtypeSubtypeEquivSubtype (p := fun v => v ∈ S)
      (fun {v} (hv : f v = d) => inside v hv)).symm
    exact Nat.card_congr (e.trans (Equiv.subtypeEquivRight (fun v => by rw [agrees v])))
  have hleft (a : α) : Nat.card {v // f v = Sum.inl a} = s := by
    rw [fiber_on_side H (fun v => .inl (l v)) (.inl a) (fun v => by simp [f, v.property])]
    · simpa using hl a
    · intro v hv
      by_contra hn
      simp [f, hn] at hv
  have hright (b : β) : Nat.card {v // f v = Sum.inr b} = s := by
    rw [fiber_on_side J (fun v => .inr (r v)) (.inr b) (fun v => by simp [f, hnotH _ v.property])]
    · simpa using hr b
    · intro v hv
      apply hinJ v
      intro hvH
      simp [f, hvH] at hv
  let e : α ⊕ β ≃ Fin k := Fintype.equivOfCardEq (by simpa [Fintype.card_sum] using hpalette)
  let col : F.graph.Coloring (Fin k) := SimpleGraph.Coloring.mk (fun v => e (f v))
    (fun h he => hproper h (e.injective he))
  have hsizes (d : Fin k) : colorClassSize col d = s := by
    simp only [colorClassSize,← Nat.card_eq_fintype_card]
    change Nat.card {v : F.Vertex // e (f v) = d} = s
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun v : F.Vertex =>
      (e.eq_symm_apply (x := d) (y := f v)).symm))]
    cases he : e.symm d with
    | inl a => exact hleft a
    | inr b => exact hright b
  exact ⟨col,fun d e => by rw [hsizes d,hsizes e]; omega⟩

/-- Glue a uniform coloring of one side to an equitable coloring of a complementary
side whose order is divisible by its palette size. -/
theorem glue_equitable {F : FiniteGraph} {α : Type} [Fintype α] {H J : Finset F.Vertex}
    {p k s : ℕ} (hcover : H ∪ J = Finset.univ) (hdis : Disjoint H J)
    (l : (F.induced H).graph.Coloring α) (hl : ∀ c, Nat.card {v : H // l v = c} = s)
    (hpalette : Fintype.card α + p = k) (hJ : J.card = p * s)
    (hrest : (F.induced J).Equitable p) : F.Equitable k := by
  obtain ⟨r, hr⟩ := hrest
  apply glue_uniform H J (fun v => Finset.mem_union.mp (hcover.symm ▸ Finset.mem_univ v))
    hdis l r k s (by simpa using hpalette) hl
  exact fun c => (fiber_card r c).symm.trans
    (equal_classes_of_divisible r hr ((Fintype.card_coe J).trans hJ) c)

/-- Two equitable colorings with the same class size give an equitable coloring
of their union on the sum of their palette sizes. -/
theorem equitable_of_partition {F : FiniteGraph} {H J : Finset F.Vertex} {a b k s : ℕ}
    (hcover : H ∪ J = Finset.univ) (hdis : Disjoint H J) (hk : a + b = k)
    (hH : H.card = a * s) (hJ : J.card = b * s)
    (left : (F.induced H).Equitable a) (right : (F.induced J).Equitable b) : F.Equitable k := by
  obtain ⟨l, hl⟩ := left
  apply glue_equitable hcover hdis l _ (by simpa using hk) hJ right
  exact fun c => (fiber_card l c).symm.trans
    (equal_classes_of_divisible l hl ((Fintype.card_coe H).trans hH) c)

end
end ChenLihWu.Certificate
