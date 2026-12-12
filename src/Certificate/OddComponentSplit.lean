module

public import Certificate.OddBiclique

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators SimpleGraph

namespace FiniteGraph

variable (H : FiniteGraph)

private def componentsHom (D : Finset H.graph.ConnectedComponent) :
    (H.componentsInduced D).graph →g H.graph :=
  (SimpleGraph.Embedding.induce _).toHom

private theorem reachable_componentsInduced (D : Finset H.graph.ConnectedComponent)
    (u v : (H.componentsInduced D).Vertex) (hr : H.graph.Reachable u.val v.val) :
    (H.componentsInduced D).graph.Reachable u v := by
  obtain ⟨w⟩ := hr
  refine ⟨w.induce _ (fun x hx => ?_)⟩
  have hc := SimpleGraph.ConnectedComponent.sound (w.takeUntil x hx).reachable
  exact (H.mem_componentVertices D x).mpr (hc ▸ (H.mem_componentVertices D _).mp u.property)

/-- Each component of an induced union of components is a whole component of the full graph. -/
private def componentInducedIso (D : Finset H.graph.ConnectedComponent)
    (C : (H.componentsInduced D).graph.ConnectedComponent) :
    C.toSimpleGraph ≃g (C.map (H.componentsHom D)).toSimpleGraph := by
  let u := C.out
  have hu : u ∈ C.supp := C.out_eq
  have hCu : (C.map (H.componentsHom D)) = H.graph.connectedComponentMk u.val := by
    rw [← C.out_eq]
    rfl
  have hin (v : (C.map (H.componentsHom D)).supp) : v.val ∈ H.componentVertices D := by
    apply (H.mem_componentVertices D _).mpr
    rw [((C.map (H.componentsHom D)).mem_supp_iff v.val).mp v.property,hCu]
    exact (H.mem_componentVertices D _).mp u.property
  have hback (v : (C.map (H.componentsHom D)).supp) :
      (⟨v.val,hin v⟩ : (H.componentsInduced D).Vertex) ∈ C.supp := by
    have h : H.graph.Reachable u.val v.val := by
      apply SimpleGraph.ConnectedComponent.exact
      exact hCu.symm.trans (((C.map (H.componentsHom D)).mem_supp_iff _).mp v.property).symm
    exact (C.mem_supp_iff _).mpr
      ((SimpleGraph.ConnectedComponent.sound (H.reachable_componentsInduced D u _ h)).symm.trans
        ((C.mem_supp_iff _).mp hu))
  refine {
    toEquiv := {
      toFun := fun v => ⟨v.val.val, by
        have h := C.reachable_of_mem_supp hu v.property
        have hm := h.map (H.componentsHom D)
        exact ((C.map (H.componentsHom D)).mem_supp_iff _).mpr
          ((SimpleGraph.ConnectedComponent.sound hm).symm.trans hCu.symm)⟩
      invFun := fun v => ⟨⟨v.val,hin v⟩,hback v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    map_rel_iff' := Iff.rfl }

private theorem map_component_mem (D : Finset H.graph.ConnectedComponent)
    (C : (H.componentsInduced D).graph.ConnectedComponent) :
    C.map (H.componentsHom D) ∈ D := by
  nth_rw 1 [← C.out_eq]
  exact (H.mem_componentVertices D _).mp C.out.property

private def componentsUniv :
    H.graph ≃g (H.componentsInduced Finset.univ).graph := {
  toEquiv := ⟨fun v => ⟨v,(H.mem_componentVertices _ _).mpr (Finset.mem_univ _)⟩,
    Subtype.val,fun _ => rfl,fun _ => rfl⟩
  map_rel_iff' := Iff.rfl }

private def componentsCongr {D E : Finset H.graph.ConnectedComponent} (h : D = E) :
    (H.componentsInduced D).graph ≃g (H.componentsInduced E).graph := by
  subst E
  exact SimpleGraph.Iso.refl

theorem induced_degree_bound {X : Finset H.Vertex} {p : ℕ}
    (hd : maximumDegree H.graph ≤ p) : maximumDegree (H.induced X).graph ≤ p :=
  (SimpleGraph.Copy.induce H.graph (X : Set H.Vertex)).maxDegree_mono.trans hd

theorem induced_colorable {X : Finset H.Vertex} {p : ℕ}
    (hg : H.graph.Colorable p) : (H.induced X).graph.Colorable p := by
  obtain ⟨f⟩ := hg
  exact ⟨f.comp (SimpleGraph.Embedding.induce _).toHom⟩

section

variable {H} {p : ℕ}

def exceptionalComponents (H : FiniteGraph) (p : ℕ) : Finset H.graph.ConnectedComponent :=
  Finset.univ.filter (fun C => IsCompleteBipartiteGraph p C.toSimpleGraph)

private theorem mem_exceptional (C : H.graph.ConnectedComponent) :
    C ∈ H.exceptionalComponents p ↔ IsCompleteBipartiteGraph p C.toSimpleGraph := by
  simp [exceptionalComponents]

private theorem equitable_clean_components {D : Finset H.graph.ConnectedComponent}
    (hclean : Disjoint D (H.exceptionalComponents p)) (hlower : PaletteConjecture p)
    (hd : maximumDegree H.graph ≤ p) (hf : H.graph.Colorable p) :
    (H.componentsInduced D).Equitable p := by
  apply hlower _ (H.induced_degree_bound hd) (H.induced_colorable hf)
  intro _ C hC
  obtain ⟨e⟩ := hC
  have hbad : C.map (H.componentsHom D) ∈ H.exceptionalComponents p :=
    (mem_exceptional _).mpr ⟨(H.componentInducedIso D C).symm.trans e⟩
  exact Finset.disjoint_left.mp hclean (H.map_component_mem D C) hbad

private theorem color_add_component (H : FiniteGraph) {D : Finset H.graph.ConnectedComponent}
    {C : H.graph.ConnectedComponent} (hCD : C ∉ D)
    (f : (H.component C).graph.Coloring (Fin p))
    (g : (H.componentsInduced D).graph.Coloring (Fin p)) :
    ∃ h : (H.componentsInduced (insert C D)).graph.Coloring (Fin p), ∀ i,
      colorClassSize h i = colorClassSize f i + colorClassSize g i :=
  coloring_of_sum (H.componentSplit hCD) f g

set_option maxHeartbeats 1600000 in
/-- Add pairs of odd bicliques with opposite defects. If there are three left,
cycle the defects among three labels. -/
private theorem add_exceptional_components (H : FiniteGraph)
    (hp : 3 ≤ p) (ho : Odd p)
    (D E : Finset H.graph.ConnectedComponent) (hne : E.card ≠ 1) (hdis : Disjoint D E)
    (hE : E ⊆ H.exceptionalComponents p)
    (f : (H.componentsInduced D).graph.Coloring (Fin p)) :
    ∃ g : (H.componentsInduced (D ∪ E)).graph.Coloring (Fin p), ∀ i,
      colorClassSize g i = colorClassSize f i + 2 * E.card := by
  classical
  by_cases he : E = ∅
  · subst E
    refine ⟨f.comp (H.componentsCongr (Finset.union_empty D)).toHom,fun i => ?_⟩
    simp only [colorClassSize_comp_iso,Finset.card_empty,mul_zero,add_zero]
  have hc : 1 < E.card := by
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    omega
  obtain ⟨C,hC,T,hT,hct⟩ := Finset.one_lt_card.mp hc
  let R := (E.erase C).erase T
  have hR : R ⊆ E := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have hcR : C ∉ R := fun h => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h)
  have htR : T ∉ R := Finset.notMem_erase _ _
  have hE' : insert C (insert T R) = E := by
    rw [show insert T R = E.erase C from Finset.insert_erase (Finset.mem_erase.mpr ⟨hct.symm,hT⟩),
      Finset.insert_erase hC]
  have hRc : R.card + 2 = E.card := by
    dsimp [R]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hct.symm,hT⟩),
      Finset.card_erase_of_mem hC]
    omega
  let a : Fin p := ⟨0,by omega⟩
  let b : Fin p := ⟨1,by omega⟩
  let c : Fin p := ⟨2,by omega⟩
  have hab : a ≠ b := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have hbc : b ≠ c := fun h => (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val h)
  have hca : c ≠ a := fun h => (by decide : (2 : ℕ) ≠ 0) (congrArg Fin.val h)
  have hcD : C ∉ D := fun h => Finset.disjoint_left.mp hdis h hC
  have htD : T ∉ D := fun h => Finset.disjoint_left.mp hdis h hT
  have hK (X : H.graph.ConnectedComponent) (hx : X ∈ E) :
      IsCompleteBipartiteGraph p (H.component X).graph :=
    (mem_exceptional X).mp (hE hx)
  by_cases hRone : R.card = 1
  · obtain ⟨V,hV⟩ := Finset.card_eq_one.mp hRone
    have hvR : V ∈ R := by rw [hV]; exact Finset.mem_singleton_self _
    have hvD : V ∉ D := fun h => Finset.disjoint_left.mp hdis h (hR hvR)
    obtain ⟨fC,hfC⟩ := odd_biclique_coloring hp ho (hK C hC) a b hab
    obtain ⟨fT,hfT⟩ := odd_biclique_coloring hp ho (hK T hT) b c hbc
    obtain ⟨fV,hfV⟩ := odd_biclique_coloring hp ho (hK V (hR hvR)) c a hca
    obtain ⟨gV,hgV⟩ := color_add_component H hvD fV f
    obtain ⟨gT,hgT⟩ := color_add_component H
      (show T ∉ insert V D by
        simp only [Finset.mem_insert,not_or]; exact ⟨fun h => htR (h ▸ hvR),htD⟩) fT gV
    obtain ⟨gC,hgC⟩ := color_add_component H
      (show C ∉ insert T (insert V D) by
        simp only [Finset.mem_insert,not_or]; exact ⟨hct,fun h => hcR (h ▸ hvR),hcD⟩) fC gT
    have hU : D ∪ E = insert C (insert T (insert V D)) := by
      rw [← hE',hV,Finset.union_insert,Finset.union_insert]
      simp
    refine ⟨gC.comp (H.componentsCongr hU).toHom,fun i => ?_⟩
    rw [colorClassSize_comp_iso,hgC,hgT,hgV,hfC,hfT,hfV]
    by_cases ha : i = a <;> by_cases hb : i = b <;> by_cases hc : i = c <;>
      simp_all <;> omega
  · obtain ⟨g,hg⟩ := H.add_exceptional_components hp ho D R hRone
      (hdis.mono_right hR) (hR.trans hE) f
    obtain ⟨fC,hfC⟩ := odd_biclique_coloring hp ho (hK C hC) a b hab
    obtain ⟨fT,hfT⟩ := odd_biclique_coloring hp ho (hK T hT) b a hab.symm
    obtain ⟨gT,hgT⟩ := color_add_component H
      (show T ∉ D ∪ R from fun h => (Finset.mem_union.mp h).elim htD htR) fT g
    obtain ⟨gC,hgC⟩ := color_add_component H
      (show C ∉ insert T (D ∪ R) from fun h =>
        (Finset.mem_insert.mp h).elim hct (fun h => (Finset.mem_union.mp h).elim hcD hcR)) fC gT
    have hU : D ∪ E = insert C (insert T (D ∪ R)) := by
      rw [← hE',Finset.union_insert,Finset.union_insert]
    refine ⟨gC.comp (H.componentsCongr hU).toHom,fun i => ?_⟩
    rw [colorClassSize_comp_iso,hgC,hgT,hg,hfC,hfT]
    by_cases ha : i = a <;> by_cases hb : i = b <;> simp_all <;> omega
termination_by E.card
decreasing_by
  change R.card < E.card
  omega

theorem unique_exceptional_component (hp : 3 ≤ p) (hlower : PaletteConjecture p)
    (hd : maximumDegree H.graph ≤ p) (hf : H.graph.Colorable p) (hn : ¬ H.Equitable p) :
    Odd p ∧ ∃ C : H.graph.ConnectedComponent,
      H.exceptionalComponents p = {C} ∧ (H.induced (H.outsideComponent C)).Equitable p := by
  classical
  have hodd : Odd p := by
    by_contra h
    exact hn (hlower H hd hf (fun ho => (h ho).elim))
  let E := H.exceptionalComponents p
  let D := Finset.univ \ E
  have hD : Disjoint D E := Finset.disjoint_sdiff.symm
  have hD' : D ∪ E = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
  obtain ⟨f,hfe⟩ := equitable_clean_components hD hlower hd hf
  have hc : E.card = 1 := by
    by_contra h
    obtain ⟨g,hg⟩ := H.add_exceptional_components hp hodd D E h hD (Finset.Subset.refl _) f
    have he : (H.componentsInduced (D ∪ E)).Equitable p :=
      ⟨g,fun i j => by
        rw [hg i,hg j]
        have := hfe i j
        omega⟩
    rw [hD'] at he
    exact hn (equitable_of_iso H.componentsUniv he)
  obtain ⟨C,hC⟩ := Finset.card_eq_one.mp hc
  have hout : H.componentVertices D = H.outsideComponent C := by
    ext v
    simp [mem_componentVertices,D,hC,outsideComponent,SimpleGraph.ConnectedComponent.mem_supp_iff]
  exact ⟨hodd,C,hC,hout ▸ ⟨f,hfe⟩⟩

/-- A nearly equitable coloring has one vertex fewer at one label and one
vertex more at another label. The displayed arithmetic includes unused labels. -/
def IsNearlyEquitable {p : ℕ} (f : H.graph.Coloring (Fin p)) (s : ℕ) : Prop :=
  ∃ a b : Fin p, a ≠ b ∧ ∀ i : Fin p,
    colorClassSize f i + (if i = a then 1 else 0) = s + (if i = b then 1 else 0)

/-- The singleton and triple in the exceptional component cancel a
nearly equitable coloring of the complement. An equitable coloring of
nondivisible order is also enough to absorb both defects. -/
theorem uniform_complement_of_exception {p : ℕ}
    (hp : 3 ≤ p) (hlower : PaletteConjecture p)
    (hd : maximumDegree H.graph ≤ p) (hf : H.graph.Colorable p) (hn : ¬ H.Equitable p) :
    Odd p ∧ ∃ (C : H.graph.ConnectedComponent) (s : ℕ),
      IsCompleteBipartiteGraph p C.toSimpleGraph ∧
      (∃ f : (H.induced (H.outsideComponent C)).graph.Coloring (Fin p),
        ∀ i, colorClassSize f i = s) ∧
      ∀ f : (H.induced (H.outsideComponent C)).graph.Coloring (Fin p),
        ¬ (H.induced (H.outsideComponent C)).IsNearlyEquitable f s := by
  classical
  obtain ⟨ho,C,hC,heq⟩ := H.unique_exceptional_component hp hlower hd hf hn
  have hK : IsCompleteBipartiteGraph p (H.component C).graph :=
    (mem_exceptional C).mp (hC.symm ▸ Finset.mem_singleton_self C)
  let D := Finset.univ.erase C
  let J := H.componentsInduced D
  have hout : H.componentVertices D = H.outsideComponent C := by
    ext v
    simp [mem_componentVertices,D,outsideComponent,SimpleGraph.ConnectedComponent.mem_supp_iff]
  rw [← hout] at heq
  obtain ⟨f,hfe⟩ := heq
  let a : Fin p := ⟨0,by omega⟩
  let s := colorClassSize f a
  have join (f' : J.graph.Coloring (Fin p)) (small large : Fin p) (hsl : small ≠ large) :
      ∃ g : H.graph.Coloring (Fin p), ∀ i, colorClassSize g i =
        colorClassSize f' i + (if i = small then 1 else if i = large then 3 else 2) := by
    obtain ⟨g,hg⟩ := odd_biclique_coloring hp ho hK small large hsl
    have hCD : C ∉ D := Finset.notMem_erase _ _
    obtain ⟨h,hh⟩ := color_add_component H hCD g f'
    have he : insert C D = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
    let e : H.graph ≃g (H.componentsInduced (insert C D)).graph :=
      H.componentsUniv.trans (H.componentsCongr he.symm)
    refine ⟨h.comp e.toHom,fun i => ?_⟩
    rw [colorClassSize_comp_iso,hh,hg,Nat.add_comm]
  have hNoLt (x y : Fin p) : ¬ colorClassSize f x < colorClassSize f y := by
    intro h
    have hxy : x ≠ y := fun he => h.ne (congrArg (colorClassSize f) he)
    obtain ⟨g,hg⟩ := join f y x hxy.symm
    apply hn
    refine ⟨g,fun i j => ?_⟩
    have hdiff : colorClassSize f y = colorClassSize f x + 1 := by
      have := (hfe y x).1
      omega
    have bounds (i : Fin p) : colorClassSize f x + 2 ≤ colorClassSize g i ∧
        colorClassSize g i ≤ colorClassSize f x + 3 := by
      have hlo := (hfe y i).1
      have hhi := (hfe i x).1
      rw [hg]
      by_cases hi : i = y
      · subst i; simp [hdiff]
      · by_cases hj : i = x
        · subst i; simp [hxy]
        · simp only [hi,hj,ite_false]
          omega
    have h₁ := bounds i
    have h₂ := bounds j
    omega
  have hconst (x y : Fin p) : colorClassSize f x = colorClassSize f y :=
    le_antisymm (le_of_not_gt (hNoLt y x)) (le_of_not_gt (hNoLt x y))
  have hnnear (q : J.graph.Coloring (Fin p)) : ¬ J.IsNearlyEquitable q s := by
    rintro ⟨small,large,hsl,hq⟩
    obtain ⟨g,hg⟩ := join q large small hsl.symm
    have hsize (i : Fin p) : colorClassSize g i = s + 2 := by
      have h := hq i
      rw [hg]
      by_cases hi : i = small
      · subst i
        simp only [hsl,ite_false,ite_true,Nat.add_zero] at h ⊢
        omega
      · by_cases hj : i = large
        · subst i
          simp only [hsl.symm,ite_false,ite_true,Nat.add_zero] at h ⊢
          omega
        · simp only [hi,hj,ite_false,Nat.add_zero] at h ⊢
          omega
    exact hn ⟨g,fun i j => by simp [hsize]⟩
  refine ⟨ho,C,s,hK,?_,?_⟩
  · rw [← hout]
    exact ⟨f,fun i => hconst i a⟩
  · rw [← hout]
    exact hnnear

end

end FiniteGraph

end
end ChenLihWu.Certificate
