module

public import Certificate.ClosedReach
public import Certificate.ResidualOne
public import Certificate.TerminalHigh
public import Certificate.TwoColorBalance

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

namespace Almost

variable {F : FiniteGraph} {k s : ℕ}

/-- Count a set of colored vertices by intersecting it with each of its color classes. -/
theorem card_eq_sum_class_counts (φ : Almost F k s) (U : Finset (Fin k)) {X : Finset F.Vertex}
    (hX : ∀ v ∈ X, ∃ c ∈ U, v ∈ φ.cls c) :
    X.card = ∑ c ∈ U, (φ.cls c ∩ X).card := by
  classical
  have hcover : U.biUnion (fun c => φ.cls c ∩ X) = X := by
    ext v
    simp only [Finset.mem_biUnion,Finset.mem_inter]
    exact ⟨fun ⟨_,_,_,hv⟩ => hv,fun hv => by
      obtain ⟨c,hc,hvc⟩ := hX v hv
      exact ⟨c,hc,hvc,hv⟩⟩
  have hdis : (U : Set (Fin k)).PairwiseDisjoint (fun c => φ.cls c ∩ X) := by
    intro c _ d _ hcd
    exact Finset.disjoint_left.mpr fun v hv hw =>
      hcd (φ.classes_eq_of_mem (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hw).1)
  exact (congrArg Finset.card hcover).symm.trans (Finset.card_biUnion hdis)

end Almost

namespace State

variable {F : FiniteGraph} {k s : ℕ}

/-- Lemma 5.3's arc to the small class from a family of full accessible
colors. Deleting the witness balances the order for the reduced palette. -/
structure ArcSide (S : State F k s) where
  labels : Finset (Fin k)
  accessible : labels ⊆ S.φ.accessible
  full : S.φ.small ∉ labels
  source : Fin k
  source_mem : source ∈ labels
  witness : F.Vertex
  witness_mem : witness ∈ S.φ.cls source
  misses_small : ∀ v ∈ S.φ.cls S.φ.small, ¬ F.graph.Adj witness v

namespace ArcSide

variable {S : State F k s} (D : ArcSide S)

def side : Finset F.Vertex := S.φ.closedSide D.labels

def punctured : Finset F.Vertex := D.side.erase D.witness

def palette : ℕ := S.φ.b + D.labels.card

abbrev graph : FiniteGraph := F.induced D.punctured

theorem source_full : D.source ≠ S.φ.small := fun h => D.full (h ▸ D.source_mem)

private def afterMove : Almost F k s :=
  S.φ.move D.source D.witness D.source_full D.witness_mem D.misses_small

private def outsideLabels : Finset (Fin k) := S.φ.accessible \ D.labels

private def outside : Finset F.Vertex := D.afterMove.verticesOfColors D.outsideLabels

private theorem outside_palette : D.outsideLabels.card + D.palette = k :=
  S.φ.closedSide_palette D.accessible

private theorem outside_full : D.afterMove.small ∉ D.outsideLabels :=
  fun h => (Finset.mem_sdiff.mp h).2 D.source_mem

theorem palette_ge : 2 ≤ D.palette := by
  have h := Finset.card_pos.mpr ⟨D.source,D.source_mem⟩
  have hb := S.residual_pos
  unfold palette
  omega

theorem palette_lt : D.palette < k := by
  have ha : 0 < D.outsideLabels.card :=
    Finset.card_pos.mpr ⟨_,Finset.mem_sdiff.mpr ⟨S.φ.small_accessible,D.full⟩⟩
  have hn := D.outside_palette
  omega

theorem cls_sub_side {c : Fin k} (hc : c ∈ D.labels) : S.φ.cls c ⊆ D.side :=
  fun v hv => Finset.mem_union_right _
    ((S.φ.mem_verticesOfColors D.labels v).mpr ⟨c,hc,hv⟩)

private theorem outside_eq : D.outside = insert D.witness (S.φ.verticesOfColors D.outsideLabels) := by
  classical
  ext v
  by_cases hv : v = D.witness
  · subst v
    have hO : S.φ.small ∈ D.outsideLabels :=
      Finset.mem_sdiff.mpr ⟨S.φ.small_accessible,D.full⟩
    have he : D.afterMove.color D.witness = some S.φ.small := by
      simp [afterMove,Almost.move,Almost.moveColor]
    exact iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,hO,he⟩)
      (Finset.mem_insert_self _ _)
  · have he : D.afterMove.color v = S.φ.color v := by
      simp [afterMove,Almost.move,Almost.moveColor,hv]
    simp only [outside,Almost.verticesOfColors,Finset.mem_filter,Finset.mem_univ,
      Finset.mem_insert,true_and,hv,false_or,he]

private theorem punctured_compl : D.punctured = Finset.univ \ D.outside := by
  rw [D.outside_eq]
  change (S.φ.closedSide D.labels).erase D.witness = _
  rw [S.φ.closedSide_eq_compl]
  ext v
  simp [outsideLabels]

theorem order (hm : Minimal k s F) : D.graph.order = D.palette * s :=
  D.afterMove.complement_order_of_full hm D.outside_full D.punctured_compl D.outside_palette

theorem not_equitable (hm : Minimal k s F) : ¬ D.graph.Equitable D.palette :=
  D.afterMove.not_equitable_complement_of_full hm D.outside_full D.punctured_compl
    D.outside_palette

theorem degree_bound (hd : ∀ v ∈ D.side, (neighbors F D.side v).card ≤ D.palette) :
    maximumDegree D.graph.graph ≤ D.palette := by
  apply F.induced_maxDegree
  intro v hv
  exact (count_neighbors_mono (Finset.erase_subset _ _) v).trans (hd v (Finset.mem_of_mem_erase hv))

/-- Restrict the original accessible colors and a proper residual coloring
to the smaller graph, retaining each accessible color's fiber. -/
theorem coloring (hm : Minimal k s F) :
    ∃ (g : D.graph.graph.Coloring (Fin D.palette)) (i : D.labels → Fin D.palette),
      ∀ (d : D.labels) (v : D.graph.Vertex), g v = i d ↔ v.val ∈ S.φ.cls d.val := by
  classical
  obtain ⟨r,_⟩ := S.equitable_of_subset_residual hm (Finset.Subset.refl _)
  have hcolor (v : D.graph.Vertex) (hv : v.val ∉ S.φ.B) :
      ∃ d ∈ D.labels, S.φ.color v.val = some d := by
    have hs : v.val ∈ S.φ.B ∪ S.φ.verticesOfColors D.labels :=
      Finset.mem_of_mem_erase v.property
    exact (Finset.mem_filter.mp ((Finset.mem_union.mp hs).resolve_left hv)).2
  let f (v : D.graph.Vertex) : Fin S.φ.b ⊕ D.labels :=
    if hv : v.val ∈ S.φ.B then .inl (r ⟨v.val,hv⟩)
    else .inr ⟨(hcolor v hv).choose,(hcolor v hv).choose_spec.1⟩
  let q : D.graph.graph.Coloring (Fin S.φ.b ⊕ D.labels) :=
    SimpleGraph.Coloring.mk f (by
      intro v w ha he
      change F.graph.Adj v.val w.val at ha
      by_cases hv : v.val ∈ S.φ.B <;> by_cases hw : w.val ∈ S.φ.B
      · exact r.valid (show (F.induced S.φ.B).graph.Adj ⟨v.val,hv⟩ ⟨w.val,hw⟩ from ha)
          (by simpa [f,hv,hw] using he)
      · simp [f,hv,hw] at he
      · simp [f,hv,hw] at he
      · have h : (hcolor v hv).choose = (hcolor w hw).choose := by
          simpa [f,hv,hw,Subtype.ext_iff] using he
        exact S.φ.proper v.val w.val _ ha (hcolor v hv).choose_spec.2
          (h.symm ▸ (hcolor w hw).choose_spec.2))
  have hcard : Fintype.card (Fin S.φ.b ⊕ D.labels) = D.palette := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
    rfl
  let E : (Fin S.φ.b ⊕ D.labels) ≃ Fin D.palette :=
    Fintype.equivOfCardEq (hcard.trans (Fintype.card_fin D.palette).symm)
  let g : D.graph.graph.Coloring (Fin D.palette) :=
    SimpleGraph.Coloring.mk (fun v => E (f v)) (fun ha he => q.valid ha (E.injective he))
  refine ⟨g,fun d => E (.inr d),fun d v => ?_⟩
  change E (f v) = E (.inr d) ↔ v.val ∈ S.φ.cls d.val
  rw [E.apply_eq_iff_eq]
  by_cases hv : v.val ∈ S.φ.B
  · have hnot : v.val ∉ S.φ.cls d.val := fun h =>
      (Finset.mem_sdiff.mp hv).2 (S.φ.cls_sub_A d.val (D.accessible d.property) h)
    simp [f,hv,hnot]
  · have he := (hcolor v hv).choose_spec.2
    have hf : f v = Sum.inr ⟨(hcolor v hv).choose,(hcolor v hv).choose_spec.1⟩ := dite_eq_right hv
    rw [hf,Sum.inr.injEq,Subtype.ext_iff]
    have hcls : v.val ∈ S.φ.cls d.val ↔ S.φ.color v.val = some d.val := by
      simp only [Almost.cls,fiber,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [hcls]
    exact ⟨fun h => he.trans (congrArg some h),fun h => Option.some.inj (he.symm.trans h)⟩

/-- The reduced palette is at least three. With two colors, the graph is
bipartite with shores differing by two, so one component switch suffices. -/
theorem palette_ge_three (hm : Minimal k s F)
    (hd : ∀ v ∈ D.side, (neighbors F D.side v).card ≤ D.palette) : 3 ≤ D.palette := by
  classical
  by_contra hn
  have hp := D.palette_ge
  have hp₂ : D.palette = 2 := by omega
  have hpos := Finset.card_pos.mpr ⟨D.source,D.source_mem⟩
  have hb := S.residual_pos
  have hsum : S.φ.b + D.labels.card = 2 := hp₂
  have hb₁ : S.φ.b = 1 := by omega
  have hcard : D.labels.card = 1 := by omega
  have hsingle : D.labels = {D.source} := by
    apply (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr D.source_mem) _).symm
    rw [hcard,Finset.card_singleton]
  let R := (S.φ.cls D.source).erase D.witness
  have hRsub : R ⊆ S.φ.A :=
    (Finset.erase_subset _ _).trans (S.φ.cls_sub_A _ (D.accessible D.source_mem))
  have hdis : Disjoint S.φ.B R := Finset.disjoint_left.mpr fun _ hv hvR =>
    (Finset.mem_sdiff.mp hv).2 (hRsub hvR)
  have hJ : D.punctured = S.φ.B ∪ R := by
    ext v
    change v ∈ (S.φ.B ∪ S.φ.verticesOfColors D.labels).erase D.witness ↔ _
    rw [hsingle]
    have hmem : v ∈ S.φ.verticesOfColors {D.source} ↔ v ∈ S.φ.cls D.source := by
      simp [Almost.mem_verticesOfColors]
    have hw : D.witness ∉ S.φ.B := fun hv =>
      (Finset.mem_sdiff.mp hv).2 (S.φ.cls_sub_A _ (D.accessible D.source_mem) D.witness_mem)
    simp only [Finset.mem_erase,Finset.mem_union,hmem,R]
    by_cases e : v = D.witness
    · subst v
      simp [hw]
    · simp [e]
  have hL : S.φ.B.card = s+1 := by simp [S.φ.B_card,hb₁]
  have hR : R.card + 1 = s := by
    have hfull : (S.φ.cls D.source).card = s := by
      simpa [Almost.cls,D.source_full] using S.φ.sizes D.source
    have hs := Finset.card_pos.mpr ⟨D.witness,D.witness_mem⟩
    rw [Finset.card_erase_of_mem D.witness_mem,hfull]
    omega
  have hdeg (v : F.Vertex) (hv : v ∈ R) : (neighbors F S.φ.B v).card ≤ 2 := by
    have he := hd v (D.cls_sub_side D.source_mem (Finset.mem_of_mem_erase hv))
    rw [hp₂] at he
    exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)).trans he
  apply D.not_equitable hm
  change (F.induced D.punctured).Equitable D.palette
  rw [hJ,hp₂]
  exact FiniteGraph.equitable_two_of_imbalance S.φ.B R hdis (S.residual_one_independent hm hb₁)
    (fun x hx y hy => S.φ.cls_independent D.source x (Finset.mem_of_mem_erase hx)
      y (Finset.mem_of_mem_erase hy)) hL hR hdeg

end ArcSide

end State
end
end ChenLihWu.Certificate
