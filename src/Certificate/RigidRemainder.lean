module

public import Certificate.RigidClique
public import Certificate.SoloCubic
public import Certificate.SoloFive

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace FiniteGraph

variable {F : FiniteGraph} {p s : ℕ}

namespace FiveRing

variable (D : F.FiveRing)

def vertices : Finset F.Vertex := (Finset.univ : Finset (Fin 5)).biUnion D.pair

theorem part_sub (i : Fin 5) : D.pair i ⊆ D.vertices :=
  Finset.subset_biUnion_of_mem _ (Finset.mem_univ _)

theorem card_vertices : D.vertices.card = 10 := by
  unfold vertices
  rw [Finset.card_biUnion D.disjoint]
  simp_rw [fun i => (D.fork i).center_card]
  decide

theorem closed {f : F.graph.Coloring (Fin 5)} (G : F.SoloRegular f)
    {v w : F.Vertex} (hv : v ∈ D.vertices) (hvw : F.graph.Adj v w) : w ∈ D.vertices := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
  have hz : w ∈ neighbors F Finset.univ v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvw⟩
  rw [(D.fork i).neighbors_center G hi] at hz
  rcases Finset.mem_union.mp hz with hz | hz
  · exact D.part_sub i (Finset.mem_of_mem_erase hz)
  · exact (Finset.mem_union.mp hz).elim (fun h => D.part_sub (i - 1) h)
      (fun h => D.part_sub (i + 1) h)

theorem uniform (f : (F.induced D.vertices).graph.Coloring (Fin 5)) (i : Fin 5) :
    colorClassSize f i = 2 := by
  classical
  have pair (i j : Fin 5) {x y : ↥D.vertices} (hx : x.val ∈ D.pair i) (hy : y.val ∈ D.pair j)
      (hne : x ≠ y) (he : f x = f y) : i ≠ j ∧ j ≠ i + 1 ∧ j ≠ i - 1 := by
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    · subst j
      exact f.valid ((D.fork i).center_clique _ hx _ hy (fun e => hne (Subtype.ext e))) he
    · exact f.valid ((D.fork i).between_right hx (h ▸ hy)) he
    · exact f.valid ((D.fork i).between_left hx (h ▸ hy)) he
  have hcap (i : Fin 5) : (fiber f i).card ≤ 2 := by
    by_contra! h
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card.mp h
    obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp x.property
    obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp y.property
    obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp z.property
    have hx' : f x = i := by simpa [fiber] using hx
    have hy' : f y = i := by simpa [fiber] using hy
    have hz' : f z = i := by simpa [fiber] using hz
    have hsmall : ∀ r s t : Fin 5,
        (r ≠ s ∧ s ≠ r + 1 ∧ s ≠ r - 1) →
        (r ≠ t ∧ t ≠ r + 1 ∧ t ≠ r - 1) →
        (s ≠ t ∧ t ≠ s + 1 ∧ t ≠ s - 1) → False := by decide
    exact hsmall r s t (pair r s hr hs hxy (hx'.trans hy'.symm))
      (pair r t hr ht hxz (hx'.trans hz'.symm)) (pair s t hs ht hyz (hy'.trans hz'.symm))
  have hsum := sum_fiber_card f
  change (∑ j : Fin 5, (fiber f j).card) = Fintype.card D.vertices at hsum
  rw [Fintype.card_coe,D.card_vertices] at hsum
  rw [colorClassSize_eq_fiber]
  by_contra h
  have hi := lt_of_le_of_ne (hcap i) h
  have h' := Finset.sum_lt_sum (s := Finset.univ) (g := fun _ : Fin 5 => 2)
    (fun j _ => hcap j) ⟨i,Finset.mem_univ _,hi⟩
  simp [hsum] at h'

end FiveRing

private theorem join_without_edges {Q : Finset F.Vertex}
    (hq : ∀ x ∈ Q, ∀ y : F.Vertex, F.graph.Adj x y → y ∈ Q)
    (g : (F.induced Q).graph.Coloring (Fin p))
    (h : (F.induced (F.compVertices Q)).graph.Coloring (Fin p)) :
    ∃ f : F.graph.Coloring (Fin p), ∀ i, colorClassSize f i = colorClassSize g i + colorClassSize h i := by
  classical
  let c (v : F.Vertex) := if hv : v ∈ Q then g ⟨v,hv⟩ else h ⟨v,by simp [hv]⟩
  let f : F.graph.Coloring (Fin p) := SimpleGraph.Coloring.mk c (by
    intro v w he
    by_cases hv : v ∈ Q
    · have hw := hq v hv w he
      simp only [c,dite_eq_left hv,dite_eq_left hw]
      exact g.valid (show (F.induced Q).graph.Adj ⟨v,hv⟩ ⟨w,hw⟩ from he)
    · have hw : w ∉ Q := fun hw => hv (hq w hw v he.symm)
      simp only [c,dite_eq_right hv,dite_eq_right hw]
      exact h.valid (show (F.induced (F.compVertices Q)).graph.Adj
        ⟨v,by simp [hv]⟩ ⟨w,by simp [hw]⟩ from he))
  have hg : F.inducedColoring f Q = g := by
    apply DFunLike.ext
    intro v
    exact dite_eq_left v.property
  have hh : F.inducedColoring f (F.compVertices Q) = h := by
    apply DFunLike.ext
    intro v
    exact dite_eq_right (Finset.mem_sdiff.mp v.property).2
  exact ⟨f,fun i => by rw [colorClassSize_add_compl f Q,hg,hh]⟩

private theorem peel_five_ring (H : F.UniformNoNear 5 s) (hd : maximumDegree F.graph ≤ 5)
    (D : F.FiveRing) {f : F.graph.Coloring (Fin 5)} (G : F.SoloRegular f)
    (ih : ∀ (J : FiniteGraph) (t : ℕ), J.order < F.order →
      maximumDegree J.graph ≤ 5 → J.UniformNoNear 5 t →
        ∀ q : J.graph.Coloring (Fin 5), ∀ i, colorClassSize q i = t)
    (q : F.graph.Coloring (Fin 5)) (i : Fin 5) : colorClassSize q i = s := by
  classical
  let A := D.vertices
  let R := F.compVertices A
  let J := F.induced R
  have hsmall : J.order < F.order := order_compl_lt (Finset.card_pos.mp (by
    rw [D.card_vertices]; decide))
  obtain ⟨g,hg⟩ := H.uniform
  have hgs (j : Fin 5) : 2 + colorClassSize (F.inducedColoring g R) j = s := by
    have h := colorClassSize_add_compl g A j
    rw [D.uniform (F.inducedColoring g A),hg] at h
    exact h.symm
  have hJR : J.UniformNoNear 5 (s - 2) := by
    refine ⟨⟨F.inducedColoring g R,fun j => by have := hgs j; omega⟩,?_⟩
    rintro d ⟨a,b,hab,hd'⟩
    obtain ⟨r,hr⟩ := join_without_edges (fun _ hx _ h => D.closed G hx h) (F.inducedColoring g A) d
    apply H.noNear r
    refine ⟨a,b,hab,fun j => ?_⟩
    have h := hd' j
    have hs := hgs j
    rw [hr,D.uniform]
    omega
  have h := ih J (s-2) hsmall (F.induced_degree_bound hd) hJR (F.inducedColoring q R) i
  have hh := colorClassSize_add_compl q A i
  rw [D.uniform (F.inducedColoring q A)] at hh
  change colorClassSize q i = 2 + colorClassSize (F.inducedColoring q R) i at hh
  have hs := hgs i
  omega

/-- The rigidity direction of Kierstead–Kostochka's criterion for odd
palettes. The proof uses their core argument and an induction on the
remainder after removing a clique or the five-color core. -/
theorem UniformNoNear.rigid_odd {F : FiniteGraph} {p s : ℕ} (H : F.UniformNoNear p s)
    (hd : maximumDegree F.graph ≤ p) (hp : 3 ≤ p) (ho : Odd p)
    (q : F.graph.Coloring (Fin p)) (i : Fin p) : colorClassSize q i = s := by
  classical
  have smaller (J : FiniteGraph) (t : ℕ) (_hsmall : J.order < F.order)
      (hdeg : maximumDegree J.graph ≤ p) (hJ : J.UniformNoNear p t) :
      ∀ f : J.graph.Coloring (Fin p), ∀ j, colorClassSize f j = t :=
    fun f j => hJ.rigid_odd hdeg hp ho f j
  cases isEmpty_or_nonempty F.Vertex with
  | inl hempty =>
    let := hempty
    obtain ⟨g, hg⟩ := H.uniform
    have zero (f : F.graph.Coloring (Fin p)) : colorClassSize f i = 0 := Fintype.card_eq_zero
    exact (zero q).trans ((zero g).symm.trans (hg i))
  | inr hV =>
    by_cases hcl : ∃ Q : Finset F.Vertex, Clique F Q ∧ Q.card = p
    · obtain ⟨Q, hQ, hc⟩ := hcl
      exact H.rigid_of_clique hd (by omega) hQ hc smaller q i
    push Not at hcl
    by_cases he : p = 3
    · subst p
      obtain ⟨Q, hQ, hc⟩ := H.has_triangle hd hV
      exact (hcl Q hQ hc).elim
    have hp' : 5 ≤ p := by
      obtain ⟨a, ha⟩ := ho
      omega
    obtain ⟨D⟩ := H.has_overlap_of_no_clique hd (by omega) hV hcl
    obtain ⟨g, hg⟩ := H.uniform
    have G := H.soloRegular_of_no_clique hd hp g hg hcl
    have h5 := (D.five G hp' hcl).1
    subst p
    obtain ⟨W⟩ := (D.fork G hcl).ring H hd hg G
    exact peel_five_ring H hd W G smaller q i
termination_by F.order

end FiniteGraph

open FiniteGraph

theorem odd_component_with_rigid_remainder (H : FiniteGraph) (p : ℕ)
    (hp : 3 ≤ p) (hlower : PaletteConjecture p)
    (hd : maximumDegree H.graph ≤ p)
    (hcolor : H.graph.Colorable p) (hnot : ¬ H.Equitable p) :
    H.RigidOddComponent p := by
  obtain ⟨ho,C,s,hK,hU,hn⟩ := H.uniform_complement_of_exception hp hlower hd hcolor hnot
  refine ⟨ho,C,hK,fun f i j => ?_⟩
  let J := H.induced (H.outsideComponent C)
  have H' : J.UniformNoNear p s := ⟨hU,hn⟩
  have h₁ := H'.rigid_odd (H.induced_degree_bound hd) hp ho f i
  have h₂ := H'.rigid_odd (H.induced_degree_bound hd) hp ho f j
  rw [h₁,h₂]
  omega

end
end ChenLihWu.Certificate
