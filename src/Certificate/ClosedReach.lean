module

public import Certificate.MoveObstruction
public import Certificate.NeighborCounts

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped SimpleGraph

namespace FiniteGraph

def component (H : FiniteGraph) (C : H.graph.ConnectedComponent) : FiniteGraph :=
  ⟨C.supp, inferInstance, C.toSimpleGraph⟩

def componentVertices (H : FiniteGraph) (D : Finset H.graph.ConnectedComponent) : Finset H.Vertex :=
  Finset.univ.filter (fun v => H.graph.connectedComponentMk v ∈ D)

theorem mem_componentVertices (H : FiniteGraph) (D : Finset H.graph.ConnectedComponent) (v : H.Vertex) :
    v ∈ H.componentVertices D ↔ H.graph.connectedComponentMk v ∈ D := by
  simp [componentVertices]

abbrev componentsInduced (H : FiniteGraph) (D : Finset H.graph.ConnectedComponent) : FiniteGraph :=
  H.induced (H.componentVertices D)

/-- Adding a new component to a union gives a disjoint graph sum. -/
def componentSplit (H : FiniteGraph) {D : Finset H.graph.ConnectedComponent}
    {C : H.graph.ConnectedComponent} (hCD : C ∉ D) :
    (H.componentsInduced (insert C D)).graph ≃g
      ((H.component C).sum (H.componentsInduced D)).graph := by
  have hd : Disjoint C.supp (H.componentVertices D : Set H.Vertex) := by
    refine Set.disjoint_left.mpr fun v hv hD => hCD ?_
    exact (C.mem_supp_iff v).mp hv ▸ (H.mem_componentVertices D v).mp hD
  refine H.inducedUnionIso (X := C.supp) (Y := H.componentVertices D) ?_ hd ?_
  · ext v
    exact (H.mem_componentVertices _ v).trans (Finset.mem_insert.trans
      (or_congr (C.mem_supp_iff v).symm (H.mem_componentVertices D v).symm))
  · exact fun _ hx _ hy ha => Set.disjoint_left.mp hd (C.mem_supp_of_adj_mem_supp hx ha) hy

/-- Decompose a union of components as an admissible disjoint sum. -/
theorem admissible_component_sum (H : FiniteGraph) (p : ℕ) (hp : 0 < p)
    (D : Finset H.graph.ConnectedComponent)
    (hcomponent : ∀ C ∈ D, Admissible p (H.component C)) :
    ∃ J : FiniteGraph, Admissible p J ∧
      Nonempty (H.graph.induce {v | H.graph.connectedComponentMk v ∈ D} ≃g J.graph) := by
  classical
  have vertices : {v : H.Vertex | v ∈ H.componentVertices D} =
      {v | H.graph.connectedComponentMk v ∈ D} := Set.ext (H.mem_componentVertices D)
  rw [← vertices]
  change ∃ J, Admissible p J ∧ Nonempty ((H.componentsInduced D).graph ≃g J.graph)
  clear vertices
  induction D using Finset.induction_on with
  | empty =>
    have hn (v : (H.componentsInduced ∅).Vertex) : False :=
      Finset.notMem_empty _ ((H.mem_componentVertices ∅ _).mp v.property)
    exact ⟨.clique 0, .clique 0 hp, ⟨{
      toEquiv := ⟨fun v => (hn v).elim,Fin.elim0,fun v => (hn v).elim,fun v => Fin.elim0 v⟩
      map_rel_iff' := fun {v} => (hn v).elim }⟩⟩
  | @insert C D hCD ih =>
    obtain ⟨J,hJ,⟨e⟩⟩ := ih (fun E hE => hcomponent E (Finset.mem_insert_of_mem hE))
    refine ⟨(H.component C).sum J, .sum (hcomponent C (Finset.mem_insert_self _ _)) hJ, ⟨?_⟩⟩
    exact (H.componentSplit hCD).trans (SimpleGraph.Iso.sumCongr SimpleGraph.Iso.refl e)

/-- A graph whose components are admissible has an admissible representative. -/
private theorem admissible_of_components (H : FiniteGraph) {p : ℕ} (hp : 0 < p)
    (hcomponent : ∀ C, Admissible p (H.component C)) :
    ∃ J : FiniteGraph, Admissible p J ∧ Nonempty (H.graph ≃g J.graph) := by
  obtain ⟨J, hJ, ⟨e⟩⟩ := H.admissible_component_sum p hp Finset.univ (fun C _ => hcomponent C)
  have hu : {v : H.Vertex | H.graph.connectedComponentMk v ∈ Finset.univ} = Set.univ := by
    ext; simp
  rw [hu] at e
  exact ⟨J, hJ, ⟨H.graph.induceUnivIso.symm.trans e⟩⟩

theorem equitable_of_iso {H J : FiniteGraph} (e : H.graph ≃g J.graph)
    {p : ℕ} (h : J.Equitable p) : H.Equitable p := by
  obtain ⟨f,hf⟩ := h
  let g : H.graph.Coloring (Fin p) := f.comp e.toHom
  exact ⟨g, fun i j => by simpa only [g, colorClassSize_comp_iso] using hf i j⟩

set_option maxHeartbeats 800000 in
/-- A graph satisfying the component exclusions has an admissible representative. -/
theorem admissible_of_exclusions {H : FiniteGraph} {k : ℕ} (hk : 0 < k)
    (hd : maximumDegree H.graph ≤ k)
    (hK : ¬ SimpleGraph.completeGraph (Fin (k+1)) ⊑ H.graph)
    (hB : Odd k → ¬ completeBipartiteGraph (Fin k) (Fin k) ⊑ H.graph) :
    ∃ J : FiniteGraph, Admissible k J ∧ Nonempty (H.graph ≃g J.graph) := by
  classical
  apply H.admissible_of_components hk
  intro C
  apply Admissible.connected _ C.connected_toSimpleGraph
    ((SimpleGraph.Copy.induce H.graph C.supp).maxDegree_mono.trans hd)
  · rintro ⟨e⟩
    change C.toSimpleGraph ≃g SimpleGraph.completeGraph (Fin (k+1)) at e
    exact hK ⟨(SimpleGraph.Copy.induce H.graph C.supp).comp e.symm.toCopy⟩
  · rintro ho ⟨e⟩
    change C.toSimpleGraph ≃g completeBipartiteGraph (Fin k) (Fin k) at e
    exact hB ho ⟨(SimpleGraph.Copy.induce H.graph C.supp).comp e.symm.toCopy⟩

/-- At the same palette, order minimality applies to a divisible graph once
each component satisfies the hypotheses of the conjecture. -/
theorem equitable_of_smaller_order {F H : FiniteGraph} {k s t : ℕ}
    (hm : Minimal k s F) (ho : H.order = k * t) (ht : t < s)
    (hd : maximumDegree H.graph ≤ k)
    (hK : ¬ SimpleGraph.completeGraph (Fin (k+1)) ⊑ H.graph)
    (hB : Odd k → ¬ completeBipartiteGraph (Fin k) (Fin k) ⊑ H.graph) :
    H.Equitable k := by
  have hk : 0 < k := by have := hm.palette_ge; omega
  obtain ⟨J,hJ,⟨q⟩⟩ := admissible_of_exclusions hk hd hK hB
  have hj : J.order = k * t := (Fintype.card_congr q.toEquiv.symm).trans ho
  apply equitable_of_iso q
  by_contra hn
  exact hm.order_min t ht _ ⟨J,hJ,hj,rfl,hn⟩

/-- Palette minimality applies once each connected component satisfies the
conjecture's hypotheses for the smaller palette. -/
private theorem equitable_of_admissible_components {F : FiniteGraph} {k s p : ℕ}
    (hm : Minimal k s F) (hp : 3 ≤ p) (hpk : p < k) (H : FiniteGraph)
    (hcomponent : ∀ C, Admissible p (H.component C)) : H.Equitable p := by
  obtain ⟨J, hJ, ⟨e⟩⟩ := H.admissible_of_components (by omega) hcomponent
  have hJcol : J.Equitable p := by
    by_contra h
    obtain ⟨t,m,hm'⟩ := bad_divisible (by omega) hJ h
    exact hm.palette_min p hp hpk t m hm'
  exact equitable_of_iso e hJcol

private theorem component_degree_le (H : FiniteGraph) {X : Finset H.Vertex} (p : ℕ)
    (hd : ∀ v ∈ X, (neighbors H X v).card ≤ p)
    (C : (H.induced X).graph.ConnectedComponent) :
    maximumDegree ((H.induced X).component C).graph ≤ p := by
  exact (SimpleGraph.Copy.induce (H.induced X).graph C.supp).maxDegree_mono.trans
    (H.induced_maxDegree hd)

/-- The lower-palette conjecture applies to arbitrary finite graphs,
using the component exclusions of the connected formulation. -/
def PaletteConjecture (p : ℕ) : Prop :=
  ∀ H : FiniteGraph, maximumDegree H.graph ≤ p → H.graph.Colorable p →
    (Odd p → ∀ C : H.graph.ConnectedComponent,
      ¬ IsCompleteBipartiteGraph p C.toSimpleGraph) → H.Equitable p

theorem smaller_palette_conjecture {F : FiniteGraph} {k s p : ℕ}
    (hm : Minimal k s F) (hp : 3 ≤ p) (hpk : p < k) :
    PaletteConjecture p := by
  classical
  intro H hdeg hcol hB
  apply equitable_of_admissible_components hm hp hpk H
  intro C
  have hd : maximumDegree (H.component C).graph ≤ p :=
    (SimpleGraph.Copy.induce H.graph C.supp).maxDegree_mono.trans hdeg
  apply Admissible.connected (H.component C) C.connected_toSimpleGraph hd
  · rintro ⟨e⟩
    obtain ⟨f⟩ := hcol
    let g (i : Fin (p+1)) : Fin p := f (e.symm i).val
    have hg : Function.Injective g := by
      intro i j he
      by_contra hij
      have ha : H.graph.Adj (e.symm i).val (e.symm j).val :=
        e.symm.toHom.map_rel (show (SimpleGraph.completeGraph (Fin (p+1))).Adj i j from hij)
      exact f.valid ha he
    have := Fintype.card_le_of_injective g hg
    simp at this
  · exact fun ho => hB ho C

end FiniteGraph

namespace Almost

variable {F : FiniteGraph} {k s : ℕ}

/-- The vertices of the reduced-palette graph in Lemma 5.4. -/
def closedSide (φ : Almost F k s) (U : Finset (Fin k)) : Finset F.Vertex :=
  φ.B ∪ φ.verticesOfColors U

theorem closedSide_eq_compl (φ : Almost F k s) (U : Finset (Fin k)) :
    φ.closedSide U = Finset.univ \ φ.verticesOfColors (φ.accessible \ U) := by
  ext v
  simp only [closedSide, B, A, verticesOfColors, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_filter, Finset.mem_univ, true_and]
  cases hv : φ.color v with
  | none => simp
  | some c => by_cases hc : c ∈ U <;> simp [hc]

theorem card_verticesOfColors_of_full (φ : Almost F k s) (D : Finset (Fin k))
    (hs : φ.small ∉ D) :
    (φ.verticesOfColors D).card = D.card * s := by
  classical
  have he : φ.verticesOfColors D = D.biUnion φ.cls := by
    ext v
    simp [verticesOfColors, cls, fiber]
  have hdis : (D : Set (Fin k)).PairwiseDisjoint φ.cls := fun _ _ _ _ hne =>
    Finset.disjoint_left.mpr fun _ hx hy => hne (φ.classes_eq_of_mem hx hy)
  rw [he,Finset.card_biUnion hdis,Finset.sum_const_nat]
  intro c hc
  have hn : c ≠ φ.small := fun h => hs (h ▸ hc)
  simpa [cls,hn] using φ.sizes c

/-- Colors other than the small color still have size `s` on their union. -/
theorem uniform_coloring_of_labels (φ : Almost F k s) (D : Finset (Fin k))
    (hs : φ.small ∉ D) :
    ∃ l : (F.induced (φ.verticesOfColors D)).graph.Coloring D,
      ∀ d, Nat.card {v // l v = d} = s := by
  obtain ⟨l, hsize⟩ := coloring_of_classes (fun c : D => φ.cls c.val)
    (fun c v hv => (φ.mem_verticesOfColors D v).2 ⟨c.val, c.property, hv⟩)
    (fun v hv => by
      obtain ⟨c, hc, hvc⟩ := (φ.mem_verticesOfColors D v).1 hv
      exact ⟨⟨c, hc⟩, hvc⟩)
    (fun hne => Finset.disjoint_left.mpr fun _ hx hy => hne (Subtype.ext (φ.classes_eq_of_mem hx hy)))
    (fun c => φ.cls_independent c.val)
  refine ⟨l, fun c => (hsize c).trans ?_⟩
  have hfull : c.val ≠ φ.small := fun h => hs (h ▸ c.property)
  simpa [cls, hfull] using φ.sizes c.val

/-- Removing full classes removes exactly one block of size `s` per removed color. -/
theorem complement_order_of_full (φ : Almost F k s) (hm : Minimal k s F)
    {D : Finset (Fin k)} (hfull : φ.small ∉ D) {J : Finset F.Vertex} {p : ℕ}
    (hcompl : J = Finset.univ \ φ.verticesOfColors D) (hpalette : D.card + p = k) :
    (F.induced J).order = p * s := by
  change Fintype.card ↥J = _
  rw [Fintype.card_coe, hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    φ.card_verticesOfColors_of_full D hfull]
  change F.order - D.card * s = _
  have hsum := congrArg (· * s) hpalette
  rw [Nat.add_mul] at hsum
  rw [hm.order_eq]
  omega

/-- An equitable coloring of the complement would glue to the full classes
and color the minimal counterexample. -/
theorem not_equitable_complement_of_full (φ : Almost F k s) (hm : Minimal k s F)
    {D : Finset (Fin k)} (hfull : φ.small ∉ D) {J : Finset F.Vertex} {p : ℕ}
    (hcompl : J = Finset.univ \ φ.verticesOfColors D)
    (hpalette : D.card + p = k) :
    ¬ (F.induced J).Equitable p := by
  intro hrest
  obtain ⟨l, hl⟩ := φ.uniform_coloring_of_labels D hfull
  have hJ : J.card = p * s := by
    have h := φ.complement_order_of_full hm hfull hcompl hpalette
    change Fintype.card ↥J = p * s at h
    simpa only [Fintype.card_coe] using h
  apply hm.bad (glue_equitable _ _ l hl (by simpa using hpalette) hJ hrest)
  · rw [hcompl, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  · rw [hcompl]
    exact Finset.disjoint_sdiff

theorem closedSide_palette (φ : Almost F k s) {U : Finset (Fin k)} (hU : U ⊆ φ.accessible) :
    (φ.accessible \ U).card + (φ.b + U.card) = k := by
  have h : (φ.accessible \ U).card + U.card = φ.a := Finset.card_sdiff_add_card_eq_card hU
  have hab := φ.a_add_b
  omega

theorem closedSide_order (φ : Almost F k s) (hm : Minimal k s F)
    {U : Finset (Fin k)} (hU : U ⊆ φ.accessible) (hs : φ.small ∈ U) :
    (F.induced (φ.closedSide U)).order = (φ.b + U.card) * s :=
  φ.complement_order_of_full hm (fun h => (Finset.mem_sdiff.mp h).2 hs)
    (φ.closedSide_eq_compl U) (φ.closedSide_palette hU)

theorem closedSide_degree (φ : Almost F k s) (hm : Minimal k s F)
    {U : Finset (Fin k)} (hU : U ⊆ φ.accessible)
    (hclosed : ∀ d ∈ U, ∀ e ∈ φ.accessible, φ.Arc d e → e ∈ U)
    (v : F.Vertex) (hv : v ∈ φ.closedSide U) :
    (neighbors F (φ.closedSide U) v).card ≤ φ.b + U.card := by
  classical
  let D := φ.accessible \ U
  let X := φ.verticesOfColors D
  have hsee (d : Fin k) (hd : d ∈ D) : ∃ w ∈ φ.cls d, F.graph.Adj v w := by
    obtain ⟨hda,hdU⟩ := Finset.mem_sdiff.mp hd
    rcases Finset.mem_union.mp hv with hvB | hvU
    · exact φ.residual_sees hm v hvB d hda
    · obtain ⟨e,he,hcol⟩ := (Finset.mem_filter.mp hvU).2
      have hv' : v ∈ φ.cls e := by
        simpa only [cls,fiber,Finset.mem_filter,Finset.mem_univ,true_and] using hcol
      by_contra! h
      exact hdU (hclosed e he d hda ⟨fun h => hdU (h ▸ he),v,hv',h⟩)
  have hX : D.card ≤ (neighbors F X v).card := φ.card_le_neighbors_of_sees v D
    (fun d hd w hw => (φ.mem_verticesOfColors D w).2 ⟨d, hd, hw⟩) hsee
  have hsplit : (neighbors F Finset.univ v).card =
      (neighbors F (φ.closedSide U) v).card + (neighbors F X v).card := by
    rw [φ.closedSide_eq_compl U]
    exact count_neighbors_sdiff (Finset.subset_univ X) v
  have htotal := hm.admissible.degree_bound v
  have hD := Finset.card_sdiff_add_card_eq_card hU
  have hab := φ.a_add_b
  change D.card + U.card = φ.a at hD
  omega

end Almost

namespace State

variable {F : FiniteGraph} {k s : ℕ}

end State

/-- Color a restriction of the reduced side with separate residual and
accessible palettes, retaining the original accessible color labels. -/
theorem Almost.reduced_side_coloring {F : FiniteGraph} {k s : ℕ} (φ : Almost F k s)
    (hcol : (F.induced φ.B).graph.Colorable φ.b)
    {U : Finset (Fin k)} {X : Finset F.Vertex} (hX : X ⊆ φ.closedSide U) :
    ∃ q : (F.induced X).graph.Coloring (Fin φ.b ⊕ U),
      (∀ v, (∃ j, q v = Sum.inl j) ↔ v.val ∈ φ.B) ∧
      (∀ (d : U) v, q v = Sum.inr d ↔ v.val ∉ φ.B ∧ v.val ∈ φ.cls d.val) := by
  classical
  obtain ⟨g⟩ := hcol
  have hcolor (v : {v // v ∈ X}) (hv : v.val ∉ φ.B) :
      ∃ d ∈ U, φ.color v.val = some d :=
    (Finset.mem_filter.mp ((Finset.mem_union.mp (hX v.property)).resolve_left hv)).2
  let f (v : {v // v ∈ X}) : Fin φ.b ⊕ U :=
    if hv : v.val ∈ φ.B then .inl (g ⟨v.val,hv⟩)
    else .inr ⟨(hcolor v hv).choose,(hcolor v hv).choose_spec.1⟩
  let q : (F.induced X).graph.Coloring (Fin φ.b ⊕ U) :=
    SimpleGraph.Coloring.mk f (by
      intro v w ha he
      change F.graph.Adj v.val w.val at ha
      by_cases hv : v.val ∈ φ.B <;> by_cases hw : w.val ∈ φ.B
      · exact g.valid (show (F.induced φ.B).graph.Adj ⟨v.val,hv⟩ ⟨w.val,hw⟩ from ha)
          (by simpa [f,hv,hw] using he)
      · simp [f,hv,hw] at he
      · simp [f,hv,hw] at he
      · have h : (hcolor v hv).choose = (hcolor w hw).choose := by
          simpa [f,hv,hw,Subtype.ext_iff] using he
        exact φ.proper v.val w.val _ ha (hcolor v hv).choose_spec.2
          (h.symm ▸ (hcolor w hw).choose_spec.2))
  refine ⟨q,fun v => ?_,fun d v => ?_⟩
  · change (∃ j, f v = Sum.inl j) ↔ _
    by_cases hv : v.val ∈ φ.B <;> simp [f,hv]
  · change f v = Sum.inr d ↔ _
    by_cases hv : v.val ∈ φ.B
    · simp [f,hv]
    · have he := (hcolor v hv).choose_spec.2
      have hf : f v = Sum.inr ⟨(hcolor v hv).choose,(hcolor v hv).choose_spec.1⟩ := dite_eq_right hv
      rw [hf,Sum.inr.injEq,Subtype.ext_iff]
      simp only [hv,not_false_eq_true,true_and,Almost.cls,fiber,Finset.mem_filter,
        Finset.mem_univ]
      exact ⟨fun h => he.trans (congrArg some h),fun h => Option.some.inj (he.symm.trans h)⟩

namespace State

variable {F : FiniteGraph} {k s : ℕ}

theorem reduced_side_coloring (hm : Minimal k s F) (S : State F k s)
    {U : Finset (Fin k)} {X : Finset F.Vertex} (hX : X ⊆ S.φ.closedSide U) :
    ∃ q : (F.induced X).graph.Coloring (Fin S.φ.b ⊕ U),
      (∀ v, (∃ j, q v = Sum.inl j) ↔ v.val ∈ S.φ.B) ∧
      (∀ (d : U) v, q v = Sum.inr d ↔ v.val ∉ S.φ.B ∧ v.val ∈ S.φ.cls d.val) := by
  obtain ⟨g,_⟩ := S.equitable_of_subset_residual hm (Finset.Subset.refl _)
  exact S.φ.reduced_side_coloring ⟨g⟩ hX

private theorem closed_side_colorable (hm : Minimal k s F) (S : State F k s)
    {U : Finset (Fin k)} :
    (F.induced (S.φ.closedSide U)).graph.Colorable (S.φ.b + U.card) := by
  classical
  obtain ⟨q,_,_⟩ := S.reduced_side_coloring hm (Finset.Subset.refl (S.φ.closedSide U))
  simpa using q.colorable

end State

theorem Almost.closed_side_not_equitable {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (φ : Almost F k s)
    {U : Finset (Fin k)} (hU : U ⊆ φ.accessible) (hs : φ.small ∈ U) :
    ¬ (F.induced (φ.closedSide U)).Equitable (φ.b + U.card) :=
  φ.not_equitable_complement_of_full hm (fun h => (Finset.mem_sdiff.mp h).2 hs)
    (φ.closedSide_eq_compl U) (φ.closedSide_palette hU)

namespace State

variable {F : FiniteGraph} {k s : ℕ}

theorem closed_side_not_equitable (hm : Minimal k s F) (S : State F k s)
    {U : Finset (Fin k)} (hU : U ⊆ S.φ.accessible) (hs : S.φ.small ∈ U) :
    ¬ (F.induced (S.φ.closedSide U)).Equitable (S.φ.b + U.card) :=
  Almost.closed_side_not_equitable hm S.φ hU hs

/-- The smaller-palette graph on a proper closed set containing the small
color has an odd complete bipartite component. -/
theorem closed_side_odd_biclique (hm : Minimal k s F) (S : State F k s)
    (hb : 2 ≤ S.φ.b) {U : Finset (Fin k)} (hU : U ⊂ S.φ.accessible)
    (hs : S.φ.small ∈ U)
    (hclosed : ∀ d ∈ U, ∀ e ∈ S.φ.accessible, S.φ.Arc d e → e ∈ U) :
    let p := S.φ.b + U.card
    let J := F.induced (S.φ.closedSide U)
    Odd p ∧ ∃ C : J.graph.ConnectedComponent, IsCompleteBipartiteGraph p C.toSimpleGraph := by
  classical
  let p := S.φ.b + U.card
  let J := F.induced (S.φ.closedSide U)
  have hp : 3 ≤ p := by
    have := Finset.card_pos.mpr ⟨_,hs⟩
    omega
  have hpk : p < k := by
    have hc := Finset.card_lt_card hU
    have hab := S.φ.a_add_b
    change _ < S.φ.a at hc
    omega
  have hcol : J.graph.Colorable p := S.closed_side_colorable hm
  change Odd p ∧ ∃ C : J.graph.ConnectedComponent, IsCompleteBipartiteGraph p C.toSimpleGraph
  by_contra h
  apply S.closed_side_not_equitable hm hU.subset hs
  apply FiniteGraph.equitable_of_admissible_components hm hp hpk J
  intro C
  let H := J.component C
  have hd : maximumDegree H.graph ≤ p :=
    FiniteGraph.component_degree_le F p (S.φ.closedSide_degree hm hU.subset hclosed) C
  apply Admissible.connected H C.connected_toSimpleGraph hd
  · rintro ⟨e⟩
    obtain ⟨f⟩ := hcol
    let g (i : Fin (p+1)) : Fin p := f (e.symm i).val
    have hg : Function.Injective g := by
      intro i j he
      by_contra hij
      have ha : J.graph.Adj (e.symm i).val (e.symm j).val :=
        e.symm.toHom.map_rel (show (SimpleGraph.completeGraph (Fin (p+1))).Adj i j from hij)
      exact f.valid ha he
    have := Fintype.card_le_of_injective g hg
    simp at this
  · exact fun ho hK => h ⟨ho,C,hK⟩

/-- A missing route makes the colors reachable from the small color a
proper closed set. These are the closed sets for which the biclique repair
in Lemma 5.4 is needed. -/
theorem small_reach_of_closed_side_repair (hm : Minimal k s F) (S : State F k s)
    (hb : 2 ≤ S.φ.b)
    (hrepair : ∀ U : Finset (Fin k), U ⊂ S.φ.accessible → S.φ.small ∈ U →
      (∀ d ∈ U, ∀ e ∈ S.φ.accessible, S.φ.Arc d e → e ∈ U) →
      let p := S.φ.b + U.card
      let J := F.induced (S.φ.closedSide U)
      Odd p → (∃ C : J.graph.ConnectedComponent, IsCompleteBipartiteGraph p C.toSimpleGraph) →
      F.Equitable k)
    (c : Fin k) (hc : c ∈ S.φ.accessible) : S.φ.Reach S.φ.small c := by
  by_contra hn
  let U := S.φ.accessible.filter (S.φ.Reach S.φ.small)
  have hs : S.φ.small ∈ U := Finset.mem_filter.mpr ⟨S.φ.small_accessible,.refl⟩
  have hU : U ⊂ S.φ.accessible := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _,fun he => hn (Finset.mem_filter.mp (he.symm ▸ hc)).2⟩
  have hclosed (d : Fin k) (hd : d ∈ U) (e : Fin k) (he : e ∈ S.φ.accessible)
      (hde : S.φ.Arc d e) : e ∈ U :=
    Finset.mem_filter.mpr ⟨he,((Finset.mem_filter.mp hd).2).tail hde⟩
  obtain ⟨hp,hbiclique⟩ := S.closed_side_odd_biclique hm hb hU hs hclosed
  exact hm.bad (hrepair U hU hs hclosed hp hbiclique)

end State

end
end ChenLihWu.Certificate
