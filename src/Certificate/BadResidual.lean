module

public import Certificate.ResidualPartition
public import Certificate.ForcedColor

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open SimpleGraph
open scoped BigOperators

variable {F : FiniteGraph} {k s p : ℕ}

private theorem mem_compl_singleton (J : FiniteGraph) (v y : J.Vertex) :
    v ∈ J.compVertices {y} ↔ v ≠ y := by
  classical
  simp [FiniteGraph.compVertices]

def Almost.badVertices (φ : Almost F k s) : Finset F.Vertex :=
  φ.B.filter (fun y => ¬ (F.induced (φ.B.erase y)).Equitable φ.b)

/-- If a proper residual coloring has a bad vertex, the odd biclique
survives deletion at every bad vertex, and the remaining graph is rigid. -/
structure BadResidualCore (φ : Almost F k s) where
  Q : Finset F.Vertex
  component : ComponentOn F φ.B Q
  bipartite : IsCompleteBipartiteGraph φ.b (F.induced Q).graph
  odd : Odd φ.b
  bad_sub : φ.badVertices ⊆ φ.B \ Q
  locked : ∀ y ∈ φ.badVertices,
    (F.induced ((φ.B \ Q).erase y)).UniformNoNear φ.b (s-2)

namespace BadResidualCore

variable {φ : Almost F k s}

def core (D : BadResidualCore φ) : Finset F.Vertex := φ.B \ D.Q

theorem card_Q (D : BadResidualCore φ) : D.Q.card = φ.b*2 :=
  card_of_induced_biclique D.bipartite

end BadResidualCore

private theorem FiniteGraph.uniformNoNear_iso {G H : FiniteGraph}
    (e : H.graph ≃g G.graph) {t : ℕ} (h : G.UniformNoNear p t) :
    H.UniformNoNear p t := by
  obtain ⟨f,hf⟩ := h.uniform
  refine ⟨⟨f.comp e.toHom,fun i => (colorClassSize_comp_iso e f i).trans (hf i)⟩,?_⟩
  rintro g ⟨a,b,hab,hg⟩
  exact h.noNear (g.comp e.symm.toHom) ⟨a,b,hab,fun i => by
    rw [colorClassSize_comp_iso]; exact hg i⟩

private theorem odd_biclique_coloring_avoid {Q : Finset F.Vertex}
    (hp : 3 ≤ p) (ho : Odd p)
    (hQ : IsCompleteBipartiteGraph p (F.induced Q).graph)
    (x : F.Vertex) (hd : (neighbors F Q x).card < p)
    (a b : Fin p) (hab : a ≠ b) :
    ∃ f : (F.induced Q).graph.Coloring (Fin p),
      (∀ i, colorClassSize f i = if i=a then 1 else if i=b then 3 else 2) ∧
      ∀ v : Q, f v = a → ¬ F.graph.Adj x v.val := by
  classical
  obtain ⟨f,hf⟩ := FiniteGraph.odd_biclique_coloring hp ho hQ a b hab
  have hcard : (fiber f a).card = 1 := by
    simpa [FiniteGraph.colorClassSize_eq_fiber] using hf a
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hcard
  have hsing (w : (F.induced Q).Vertex) : f w = a ↔ w = v :=
    (mem_fiber f a w).symm.trans ((Finset.ext_iff.mp hv w).trans Finset.mem_singleton)
  obtain ⟨e⟩ := hQ
  have hchoose (j : Fin p → Fin p ⊕ Fin p) (hj : Function.Injective j) :
      ∃ i, ¬ F.graph.Adj x (e.symm (j i)).val := by
    by_contra! hn
    let g (i : Fin p) : neighbors F Q x := ⟨(e.symm (j i)).val,
      Finset.mem_filter.mpr ⟨(e.symm (j i)).property,hn i⟩⟩
    have hi : Function.Injective g := fun a b h =>
      hj (e.symm.injective (Subtype.ext (congrArg (fun w : neighbors F Q x => w.val) h)))
    have h := Fintype.card_le_of_injective g hi
    rw [Fintype.card_fin,Fintype.card_coe] at h
    omega
  have hw : ∃ w : (F.induced Q).Vertex, ¬ F.graph.Adj x w.val ∧
      ∀ z : (F.induced Q).Vertex, (F.induced Q).graph.Adj v z ↔ (F.induced Q).graph.Adj w z := by
    cases hv : e v with
    | inl i =>
      obtain ⟨j,hj⟩ := hchoose Sum.inl Sum.inl_injective
      refine ⟨e.symm (.inl j),hj,fun z => ?_⟩
      rw [← e.map_rel_iff,← e.map_rel_iff,hv,e.apply_symm_apply]
      cases e z <;> simp
    | inr i =>
      obtain ⟨j,hj⟩ := hchoose Sum.inr Sum.inr_injective
      refine ⟨e.symm (.inr j),hj,fun z => ?_⟩
      rw [← e.map_rel_iff,← e.map_rel_iff,hv,e.apply_symm_apply]
      cases e z <;> simp
  obtain ⟨w,hw,he⟩ := hw
  let E := Equiv.swap v w
  let G := (F.induced Q).graph
  have hswap (u z : (F.induced Q).Vertex) : G.Adj (E u) z ↔ G.Adj u z := by
    by_cases huv : u = v
    · subst u
      rw [Equiv.swap_apply_left]
      exact (he z).symm
    · by_cases huw : u = w
      · subst u
        rw [Equiv.swap_apply_right]
        exact he z
      · have h : E u = u := Equiv.swap_apply_of_ne_of_ne huv huw
        rw [h]
  let q : G ≃g G := {
    toEquiv := E
    map_rel_iff' := fun {u z} =>
      (hswap u (E z)).trans ((G.adj_comm u (E z)).trans ((hswap z u).trans (G.adj_comm z u))) }
  refine ⟨f.comp q.toHom,fun i => (FiniteGraph.colorClassSize_comp_iso q f i).trans (hf i),?_⟩
  intro u hu
  have he : E u = v := (hsing _).mp hu
  have h : u = w := E.injective (he.trans (Equiv.swap_apply_right _ _).symm)
  exact h.symm ▸ hw

theorem Almost.bad_residual_core (φ : Almost F k s) (hm : Minimal k s F)
    (hp : 3 ≤ φ.b) (hf : (F.induced φ.B).graph.Colorable φ.b)
    (hn : φ.badVertices.Nonempty) : Nonempty (BadResidualCore φ) := by
  classical
  have hlower := FiniteGraph.smaller_palette_conjecture hm hp φ.b_lt_k
  let H (y : F.Vertex) := F.induced (φ.B.erase y)
  have hd (y : F.Vertex) : maximumDegree (H y).graph ≤ φ.b :=
    F.induced_maxDegree (fun v hv => (count_neighbors_mono (Finset.erase_subset _ _) v).trans
      (φ.residual_degree hm v (Finset.mem_of_mem_erase hv)))
  let incl (y : F.Vertex) : (H y).graph ↪g (F.induced φ.B).graph :=
    F.graph.induceHomOfLE (Finset.coe_subset.mpr (Finset.erase_subset y φ.B))
  have hcols (y : F.Vertex) : (H y).graph.Colorable φ.b := Colorable.of_hom (incl y).toHom hf
  have hK : ¬ completeGraph (Fin (φ.b+1)) ⊑ (F.induced φ.B).graph :=
    fun h => h.not_cliqueFree (hf.cliqueFree (Nat.lt_succ_self _))
  obtain ⟨z,hz⟩ := hn
  obtain ⟨ho,C,_,⟨e⟩,_,_⟩ := (H z).uniform_complement_of_exception hp hlower (hd z)
    (hcols z) (Finset.mem_filter.mp hz).2
  let j := (incl z).toCopy.comp ((Copy.induce (H z).graph C.supp).comp e.symm.toCopy)
  obtain ⟨Q,hQ,hQiso⟩ := biclique_component_of_copy (by omega) (φ.residual_degree hm) j
  have hbad (y : F.Vertex) (hy : y ∈ φ.badVertices) : y ∈ φ.B \ Q := by
    obtain ⟨hyB,hn⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_sdiff.mpr ⟨hyB,fun hyQ =>
      hn (φ.good_biclique_vertex hm hp hK hQ.sub hQ.closed hQiso hyQ)⟩
  have hcore := (φ.biclique_complement_card (by omega) hQ.sub (card_of_induced_biclique hQiso)).2
  refine ⟨⟨Q,hQ,hQiso,ho,hbad,?_⟩⟩
  intro y hy
  obtain ⟨hyB,hyQ⟩ := Finset.mem_sdiff.mp (hbad y hy)
  have hny : ¬ (H y).Equitable φ.b := (Finset.mem_filter.mp hy).2
  let R := (φ.B \ Q).erase y
  have hsub : Q ⊆ φ.B.erase y := fun v hv => Finset.mem_erase.mpr
    ⟨fun he => hyQ (he ▸ hv),hQ.sub hv⟩
  have hC : ComponentOn F (φ.B.erase y) Q :=
    ⟨hsub,hQ.nonempty,hQ.connected,fun _ hv _ hw ha => hQ.closed _ hv _ (Finset.mem_of_mem_erase hw) ha⟩
  obtain ⟨C,hCmem,⟨q⟩⟩ := hC.as_connectedComponent
  obtain ⟨_,D,t,hD,hU,hNoNear⟩ :=
    (H y).uniform_complement_of_exception hp hlower (hd y) (hcols y) hny
  obtain ⟨_,T,hT,_⟩ := (H y).unique_exceptional_component hp hlower (hd y) (hcols y) hny
  have hCex : C ∈ (H y).exceptionalComponents φ.b := by
    obtain ⟨e⟩ := hQiso
    simp only [FiniteGraph.exceptionalComponents,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨q.symm.trans e⟩
  have hDex : D ∈ (H y).exceptionalComponents φ.b := by
    simp [FiniteGraph.exceptionalComponents,hD]
  have hDC : D = C := (Finset.mem_singleton.mp (hT ▸ hDex)).trans
    (Finset.mem_singleton.mp (hT ▸ hCex)).symm
  have hmem (v : (H y).Vertex) :
      v ∈ (H y).outsideComponent D ↔ v.val ∈ R := by
    have hv := Finset.mem_erase.mp v.property
    simp only [FiniteGraph.outsideComponent,hDC,R,Finset.mem_filter,Finset.mem_univ,
      true_and,Finset.mem_erase,Finset.mem_sdiff,hv.2]
    exact ⟨fun h => ⟨hv.1,fun h' => h ((hCmem v).mpr h')⟩,
      fun h h' => h.2 ((hCmem v).mp h')⟩
  have hRJ : R ⊆ φ.B.erase y := Finset.erase_subset_erase y Finset.sdiff_subset
  let eR := (F.inducedInducedIso hRJ hmem).symm
  have hlocked : (F.induced R).UniformNoNear φ.b t :=
    FiniteGraph.uniformNoNear_iso eR ⟨hU,hNoNear⟩
  have hcardR : R.card = φ.b*(s-2) := by
    rw [Finset.card_erase_of_mem (hbad y hy), hcore, Nat.add_sub_cancel]
  obtain ⟨g,hg⟩ := hlocked.uniform
  have hgt := (F.induced R).sum_colorClassSize g
  simp_rw [hg] at hgt
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at hgt
  have hgr : φ.b * t = R.card := hgt.trans (Fintype.card_coe _)
  have ht : t = s-2 := Nat.eq_of_mul_eq_mul_left (by omega) (hgr.trans hcardR)
  exact ht ▸ hlocked

namespace BadResidualCore

variable {φ : Almost F k s} (D : BadResidualCore φ)

private theorem locked_inside (y : D.core) (hy : y.val ∈ φ.badVertices) :
    ((F.induced D.core).induced ((F.induced D.core).compVertices {y})).UniformNoNear φ.b (s-2) := by
  classical
  let J := F.induced D.core
  let X := J.compVertices {y}
  have hm (v : J.Vertex) : v ∈ X ↔ v.val ∈ D.core.erase y.val :=
    (mem_compl_singleton J v y).trans ⟨fun h => Finset.mem_erase.mpr
      ⟨fun he => h (Subtype.ext he),v.property⟩,
      fun h he => (Finset.mem_erase.mp h).1 (congrArg Subtype.val he)⟩
  exact FiniteGraph.uniformNoNear_iso (F.inducedInducedIso (Finset.erase_subset _ _) hm) (D.locked y.val hy)

private theorem core_degree (hm : Minimal k s F) :
    maximumDegree (F.induced D.core).graph ≤ φ.b :=
  F.induced_maxDegree (fun v hv => (count_neighbors_mono Finset.sdiff_subset v).trans
    (φ.residual_degree hm v (Finset.mem_sdiff.mp hv).1))

theorem core_color_profile (hm : Minimal k s F) (hp : 3 ≤ φ.b)
    (g : (F.induced D.core).graph.Coloring (Fin φ.b)) (y : D.core) (hy : y.val ∈ φ.badVertices) :
    ∀ i, colorClassSize g i = s-2 + if i = g y then 1 else 0 := by
  classical
  let J := F.induced D.core
  let X := J.compVertices {y}
  have H := D.locked_inside y hy
  have hdeg : maximumDegree (J.induced X).graph ≤ φ.b := J.induced_degree_bound (D.core_degree hm)
  have hr := H.rigid_odd hdeg hp D.odd (J.inducedColoring g X)
  intro i
  have h := FiniteGraph.colorClassSize_add_compl g {y} i
  rw [hr i] at h
  have hsingle : colorClassSize (J.inducedColoring g {y}) i = if i = g y then 1 else 0 := by
    rw [FiniteGraph.colorClassSize_eq_fiber]
    have he : fiber (J.inducedColoring g {y}) i =
        if i = g y then Finset.univ else ∅ := by
      ext w
      have hw : w.val = y := Finset.mem_singleton.mp w.property
      have hgi : (J.inducedColoring g {y}) w = g y :=
        congrArg g hw
      by_cases hi : i = g y <;> simp [hi,fiber,hgi,eq_comm]
    rw [he]
    by_cases hi : i = g y
    · simp only [hi]
      change (Finset.univ : Finset ↥({y} : Finset D.core)).card = 1
      simp
    · simp [hi]
  rw [hsingle] at h
  omega

theorem core_mono (hm : Minimal k s F) (hp : 3 ≤ φ.b)
    (g : (F.induced D.core).graph.Coloring (Fin φ.b)) (u v : D.core)
    (hu : u.val ∈ φ.badVertices) (hv : v.val ∈ φ.badVertices) : g u = g v := by
  by_contra h
  have hh := (D.core_color_profile hm hp g u hu (g u)).symm.trans (D.core_color_profile hm hp g v hv (g u))
  simp [h] at hh

theorem core_sees (hm : Minimal k s F) (hp : 3 ≤ φ.b) (hbad : 1 < φ.badVertices.card)
    (g : (F.induced D.core).graph.Coloring (Fin φ.b)) (v : D.core) (i : Fin φ.b) (hi : i ≠ g v) :
    ∃ w : D.core, F.graph.Adj v.val w.val ∧ g w = i := by
  classical
  let J := F.induced D.core
  obtain ⟨y,hy,hyv⟩ := Finset.exists_mem_ne (s := φ.badVertices) hbad v.val
  let y' : D.core := ⟨y,D.bad_sub hy⟩
  let X := J.compVertices {y'}
  have hv : v ∈ X := by
    have hn : v ≠ y' := fun h => hyv (congrArg Subtype.val h).symm
    exact (mem_compl_singleton J v y').mpr hn
  have H := D.locked_inside y' hy
  have hdeg : maximumDegree (J.induced X).graph ≤ φ.b := J.induced_degree_bound (D.core_degree hm)
  let f := J.inducedColoring g X
  have hr := H.rigid_odd hdeg hp D.odd f
  obtain ⟨w,hw,hc⟩ := H.sees f hr ⟨v,hv⟩ i hi
  exact ⟨w.val,hw,hc⟩

include D in
theorem bad_card_le_four (hm : Minimal k s F) (hp : 3 ≤ φ.b)
    (hf : (F.induced φ.B).graph.Colorable φ.b) : φ.badVertices.card ≤ 4 := by
  classical
  by_cases hn : 1 < φ.badVertices.card
  swap
  · omega
  let J := F.induced D.core
  let Y := Finset.univ.filter (fun v : D.core => v.val ∈ φ.badVertices)
  obtain ⟨g⟩ := hf
  let f : J.graph.Coloring (Fin φ.b) := g.comp
    ⟨fun v => ⟨v.val,(Finset.mem_sdiff.mp v.property).1⟩,fun h => h⟩
  have hY : Y.image Subtype.val = φ.badVertices := by
    ext v
    constructor
    · rintro hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hu).2
    · intro hv
      exact Finset.mem_image.mpr ⟨⟨v,D.bad_sub hv⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
  rw [← hY,Finset.card_image_of_injective _ Subtype.val_injective]
  exact forced_color_card_le_four hp (J.neighbors_card_le (D.core_degree hm)) f
    (D.core_sees hm hp hn f)
    (fun g v hv w hw => D.core_mono hm hp g v w (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2)

include D in
theorem bad_neighbors_le_two (hm : Minimal k s F) (hp : 3 ≤ φ.b)
    (hf : (F.induced φ.B).graph.Colorable φ.b) (v : F.Vertex) (hv : v ∈ φ.B) :
    (neighbors F φ.badVertices v).card ≤ 2 := by
  classical
  by_cases hbad : 1 < φ.badVertices.card
  swap
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
  by_cases hvQ : v ∈ D.Q
  · have he : neighbors F φ.badVertices v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hwY,hw⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwB,hwn⟩ := Finset.mem_sdiff.mp (D.bad_sub hwY)
      exact hwn (D.component.closed v hvQ w hwB hw)
    simp [he]
  let J := F.induced D.core
  obtain ⟨g⟩ := hf
  let f : J.graph.Coloring (Fin φ.b) := g.comp
    ⟨fun v => ⟨v.val,(Finset.mem_sdiff.mp v.property).1⟩,fun h => h⟩
  let v' : J.Vertex := ⟨v,Finset.mem_sdiff.mpr ⟨hv,hvQ⟩⟩
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by omega : 0 < φ.badVertices.card)
  let y' : D.core := ⟨y,D.bad_sub hy⟩
  let a := f y'
  have hmono (w : D.core) (hw : w.val ∈ φ.badVertices) : f w = a :=
    D.core_mono hm hp f w y' hw hy
  let P := ClassPartition.ofColoring f
  have hmem (w : J.Vertex) (i : Fin φ.b) : w ∈ P.cls i ↔ f w = i := mem_fiber f i w
  let emb : ↥(neighbors F φ.badVertices v) ↪ J.Vertex :=
    ⟨fun w => ⟨w.val,D.bad_sub (Finset.mem_filter.mp w.property).1⟩,
      fun _ _ h => Subtype.ext (congrArg (fun u : D.core => u.val) h)⟩
  let N := (Finset.univ : Finset ↥(neighbors F φ.badVertices v)).map emb
  have hsub : N ⊆ neighbors J (P.cls a) v' := by
    intro w hw
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨hz,ha⟩ := Finset.mem_filter.mp z.property
    exact Finset.mem_filter.mpr ⟨(hmem _ _).mpr (hmono _ hz),ha⟩
  have hN : N.card = (neighbors F φ.badVertices v).card := by
    rw [Finset.card_map,Finset.card_univ,Fintype.card_coe]
  have hcap : (neighbors J (P.cls a) v').card ≤ 2 := by
    by_cases h : a = f v'
    · have he : neighbors J (P.cls a) v' = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨hw,ha⟩ := Finset.mem_filter.mp hw
        exact f.valid ha (h.symm.trans ((hmem _ _).mp hw).symm)
      simp [he]
    · let L := (Finset.univ.erase (f v')).erase a
      have hL : L.card = φ.b-2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
        omega
      have h := P.degree_budget (J.neighbors_card_le (D.core_degree hm)) L (P.cls a) v'
        (fun d hd => P.disjoint (Finset.mem_erase.mp hd).1) (fun d hd => by
          have hne := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hd)).1
          obtain ⟨w,ha,hw⟩ := D.core_sees hm hp hbad f v' d hne
          exact ⟨w,(hmem _ _).mpr hw,ha⟩)
      omega
  exact hN ▸ (Finset.card_le_card hsub).trans hcap

include D in
/-- Three bad neighbors have the same color in the core. Removing two
of them and adding their neighbor lets the odd biclique absorb the
opposite deficits. -/
theorem replace_bad_pair (hm : Minimal k s F) (hp : 3 ≤ φ.b)
    (hf : (F.induced φ.B).graph.Colorable φ.b)
    {x u v w : F.Vertex} (hx : x ∉ φ.B)
    (hu : u ∈ φ.badVertices) (hv : v ∈ φ.badVertices) (hw : w ∈ φ.badVertices)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hxu : F.graph.Adj x u) (hxv : F.graph.Adj x v) (hxw : F.graph.Adj x w)
    (hd : (neighbors F φ.B x).card ≤ φ.b+1) :
    (F.induced (insert x (φ.B \ {u,v}))).Equitable φ.b := by
  classical
  let J := F.induced D.core
  obtain ⟨g⟩ := hf
  let f : J.graph.Coloring (Fin φ.b) :=
    g.comp ⟨fun v => ⟨v.val,(Finset.mem_sdiff.mp v.property).1⟩,fun ha => ha⟩
  let u' : D.core := ⟨u,D.bad_sub hu⟩
  let v' : D.core := ⟨v,D.bad_sub hv⟩
  let w' : D.core := ⟨w,D.bad_sub hw⟩
  let a := f u'
  have hva : f v' = a := D.core_mono hm hp f v' u' hv hu
  have hwa : f w' = a := D.core_mono hm hp f w' u' hw hu
  let T : Finset F.Vertex := {u,v,w}
  have hT : T ⊆ D.core := Finset.insert_subset (D.bad_sub hu) (Finset.insert_subset
    (D.bad_sub hv) (Finset.singleton_subset_iff.mpr (D.bad_sub hw)))
  have hTB : T ⊆ φ.B := hT.trans Finset.sdiff_subset
  have hNt : neighbors F T x = T := by
    apply Finset.filter_eq_self.mpr
    intro z hz
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hTc : T.card = 3 := by simp [T,huv,huw,hvw]
  have hdeg : (neighbors F (φ.B \ T) x).card ≤ φ.b-2 := by
    have h := count_neighbors_sdiff hTB x
    rw [hNt,hTc] at h
    omega
  have hNQ : (neighbors F D.Q x).card < φ.b := by
    have hsub : D.Q ⊆ φ.B \ T := by
      intro z hz
      exact Finset.mem_sdiff.mpr ⟨D.component.sub hz,fun h => (Finset.mem_sdiff.mp (hT h)).2 hz⟩
    have h := (count_neighbors_mono hsub x).trans hdeg
    omega
  let N := neighbors F (D.core \ T) x
  let L := N.attach.image (fun z => f ⟨z.val,(Finset.mem_sdiff.mp (Finset.mem_filter.mp z.property).1).1⟩)
  have hL : L.card ≤ φ.b-2 := by
    have hc : L.card ≤ N.card := (Finset.card_image_le).trans_eq Finset.card_attach
    have hs : (D.core \ T) ⊆ φ.B \ T :=
      Finset.sdiff_subset_sdiff (Finset.sdiff_subset : D.core ⊆ φ.B) (Finset.Subset.refl _)
    exact hc.trans ((count_neighbors_mono hs x).trans hdeg)
  have hLa : (insert a L).card < (Finset.univ : Finset (Fin φ.b)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    have h := Finset.card_insert_le (s := L) a
    omega
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hLa
  have hba : b ≠ a := fun h => hb (h.symm ▸ Finset.mem_insert_self _ _)
  have hbL : b ∉ L := fun h => hb (Finset.mem_insert_of_mem h)
  have hmiss (z : D.core) (hz : f z = b) : ¬ F.graph.Adj x z.val := by
    intro ha
    have hzt : z.val ∉ T := by
      intro ht
      simp only [T,Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · exact hba (hz.symm.trans (congrArg f (Subtype.ext h)))
      · exact hba (hz.symm.trans ((congrArg f (Subtype.ext h)).trans hva))
      · exact hba (hz.symm.trans ((congrArg f (Subtype.ext h)).trans hwa))
    have hN : z.val ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨z.property,hzt⟩,ha⟩
    exact hbL (Finset.mem_image.mpr ⟨⟨z.val,hN⟩,Finset.mem_attach _ _,hz⟩)
  obtain ⟨P,hP,hPc,hPv⟩ := ClassPartition.of_induced_profile f
  let P' := (P.erase u).erase v
  have hP' : P'.used = (D.core.erase u).erase v := by
    rw [ClassPartition.erase_used,ClassPartition.erase_used,hP]
  have hxD : x ∉ D.core := fun h => hx (Finset.mem_sdiff.mp h).1
  have hsingle : Independent F ({x} : Finset F.Vertex) := by
    intro z hz t ht ha
    exact ha.ne ((Finset.mem_singleton.mp hz).trans (Finset.mem_singleton.mp ht).symm)
  have hmiss' : ∀ z ∈ ({x} : Finset F.Vertex), ∀ w ∈ P'.cls b, ¬ F.graph.Adj z w := by
    intro z hz t ht
    have ht0 : t ∈ P.cls b := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)
    let t' : D.core := ⟨t,hP ▸ P.cls_sub_used b ht0⟩
    exact (Finset.mem_singleton.mp hz).symm ▸ hmiss t' ((hPv t' b).mp ht0)
  obtain ⟨S,hS,hSb,hSd⟩ := P'.add_set b {x}
    (Finset.disjoint_singleton_left.mpr (fun h => hxD
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hP' ▸ h))))) hsingle hmiss'
  have hsizes (i : Fin φ.b) : (P.cls i).card = s-2 + if i = a then 1 else 0 :=
    (hPc i).trans ((FiniteGraph.colorClassSize_eq_fiber f i).symm.trans (D.core_color_profile hm hp f u' hu i))
  have hua : u ∈ P.cls a := (hPv u' a).mpr rfl
  have hva' : v ∈ P.cls a := (hPv v' a).mpr hva
  have hs : 3 ≤ s := by
    have hc := Finset.card_pos.mpr ⟨u,hua⟩
    have hsub : ({u,v} : Finset F.Vertex) ⊆ P.cls a :=
      Finset.insert_subset hua (Finset.singleton_subset_iff.mpr hva')
    have hcard := Finset.card_le_card hsub
    simp [huv,hsizes] at hcard
    omega
  have hSr (i : Fin φ.b) : (S.cls i).card +
      (if i = b then 1 else if i = a then 3 else 2) = s := by
    have hnot (i : Fin φ.b) (hi : i ≠ a) : P'.cls i = P.cls i := by
      have hun : u ∉ P.cls i := fun h => Finset.disjoint_left.mp (P.disjoint hi) h hua
      have hvn : v ∉ P.cls i := fun h => Finset.disjoint_left.mp (P.disjoint hi) h hva'
      dsimp [P',ClassPartition.erase]
      rw [Finset.erase_eq_of_notMem hun,Finset.erase_eq_of_notMem hvn]
    by_cases hib : i = b
    · subst i
      rw [hSb,hnot b hba,Finset.singleton_union,Finset.card_insert_of_notMem
        (fun h => hxD (hP ▸ P.cls_sub_used _ h)),hsizes]
      simp [hba]
      omega
    · rw [hSd _ hib,ite_eq_right hib]
      by_cases hia : i = a
      · subst i
        dsimp only [P',ClassPartition.erase]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm,hva'⟩),
          Finset.card_erase_of_mem hua,hsizes]
        simp
        omega
      · rw [hnot i hia,hsizes,ite_eq_right hia,ite_eq_right hia]
        omega
  obtain ⟨fQ,hfQ,hfM⟩ := odd_biclique_coloring_avoid hp D.odd D.bipartite x hNQ b a hba
  obtain ⟨Q,hQ,hQc,hQv⟩ := ClassPartition.of_induced_profile fQ
  have hSQ : Disjoint S.used Q.used := by
    rw [hS,hP',hQ]
    apply Finset.disjoint_union_left.mpr
    refine ⟨Finset.disjoint_left.mpr (fun z hz hw => ?_),
      Finset.disjoint_singleton_left.mpr (fun h => hx (D.component.sub h))⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))).2 hw
  have hmS (i : Fin φ.b) (z : F.Vertex) (hz : z ∈ S.cls i) (t : F.Vertex) (ht : t ∈ Q.cls i) :
      ¬ F.graph.Adj z t := by
    intro ha
    have hz' : z ∈ (D.core.erase u).erase v ∨ z = x := by
      -- The only vertex added to the core is x.
      have h := S.cls_sub_used i hz
      rw [hS,hP'] at h
      exact (Finset.mem_union.mp h).imp id Finset.mem_singleton.mp
    have htQ := hQ ▸ Q.cls_sub_used i ht
    rcases hz' with hz | hzx
    · have hz := Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
      exact hz.2 (D.component.closed t htQ z hz.1 ha.symm)
    · subst z
      have hi : i = b := by
        by_contra h
        rw [hSd i h] at hz
        exact hxD (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
          (show x ∈ (D.core.erase u).erase v from hP' ▸ P'.cls_sub_used i hz)))
      exact hfM ⟨t,htQ⟩ ((hQv ⟨t,htQ⟩ b).mp (hi ▸ ht)) ha
  obtain ⟨U,hU,hUc⟩ := S.join_on Q hSQ (Equiv.refl _) hmS
  have hcover : U.used = insert x (φ.B \ {u,v}) := by
    rw [hU,hS,hP',hQ]
    have huQ := (Finset.mem_sdiff.mp (D.bad_sub hu)).2
    have hvQ := (Finset.mem_sdiff.mp (D.bad_sub hv)).2
    ext z
    by_cases h : z = x
    · simp [h]
    · by_cases hz : z ∈ D.Q
      · have hzB := D.component.sub hz
        have hzv : z ≠ v := fun h => hvQ (h ▸ hz)
        have hzu : z ≠ u := fun h => huQ (h ▸ hz)
        simp [BadResidualCore.core,h,hz,hzB,hzv,hzu]
      · simp [BadResidualCore.core,h,hz,and_assoc,and_left_comm,and_comm]
  exact U.induced_equitable hcover (fun i => by
    rw [hUc,Equiv.refl_apply,hQc,← FiniteGraph.colorClassSize_eq_fiber,hfQ]
    exact hSr i)

end BadResidualCore

end
end ChenLihWu.Certificate
