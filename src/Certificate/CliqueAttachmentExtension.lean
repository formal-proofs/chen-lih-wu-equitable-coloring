module

public import Certificate.CliqueAttachmentCut

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

variable {F : FiniteGraph} {k s : ℕ}

/-- Colors unused on the neighbors of a vertex in an already colored set. -/
def availableColors {Y : Finset F.Vertex} (g : (F.induced Y).graph.Coloring (Fin k))
    (v : F.Vertex) : Finset (Fin k) :=
  Finset.univ \ ((Finset.univ : Finset Y).filter (fun w => F.graph.Adj v w.val)).image g

theorem mem_availableColors {Y : Finset F.Vertex} (g : (F.induced Y).graph.Coloring (Fin k))
    (v : F.Vertex) (c : Fin k) :
    c ∈ availableColors g v ↔ ∀ w : Y, F.graph.Adj v w.val → g w ≠ c := by
  constructor
  · intro h w ha he
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_image.mpr
      ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,he⟩)
  · intro h
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    rintro hc
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hc
    exact h w (Finset.mem_filter.mp hw).2 he

theorem availableColors_card {Y : Finset F.Vertex} (g : (F.induced Y).graph.Coloring (Fin k))
    (v : F.Vertex) : k ≤ (availableColors g v).card + (neighbors F Y v).card := by
  classical
  let N := (Finset.univ : Finset Y).filter (fun w => F.graph.Adj v w.val)
  have hN : N.card = (neighbors F Y v).card := by
    rw [← Finset.card_image_of_injective N Subtype.val_injective]
    congr 1
    ext w
    simp only [N,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun ⟨u,hu,he⟩ => Finset.mem_filter.mpr ⟨he ▸ u.property,he ▸ hu⟩,
      fun h => ⟨⟨w,(Finset.mem_filter.mp h).1⟩,(Finset.mem_filter.mp h).2,rfl⟩⟩
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (N.image g))
  change (availableColors g v).card + (N.image g).card = _ at h
  rw [Finset.card_univ,Fintype.card_fin] at h
  rw [← hN]
  exact h.symm.trans_le (Nat.add_le_add_left Finset.card_image_le _)

namespace FiniteGraph

abbrev compVertices (F : FiniteGraph) (Q : Finset F.Vertex) := Finset.univ \ Q

def inducedColoring (f : F.graph.Coloring (Fin k)) (Q : Finset F.Vertex) :
    (F.induced Q).graph.Coloring (Fin k) :=
  f.comp (SimpleGraph.Embedding.induce _).toHom

theorem colorClassSize_add_compl (f : F.graph.Coloring (Fin k)) (Q : Finset F.Vertex) (i : Fin k) :
    colorClassSize f i = colorClassSize (F.inducedColoring f Q) i +
      colorClassSize (F.inducedColoring f (F.compVertices Q)) i := by
  classical
  let R := F.compVertices Q
  have h (v : F.Vertex) : v ∈ R ↔ v ∉ Q := by simp [R]
  let e : Q ⊕ R ≃ F.Vertex :=
    ((Equiv.refl Q).sumCongr (Equiv.subtypeEquiv (Equiv.refl F.Vertex) h)).trans
      (Equiv.sumCompl (· ∈ Q))
  have hc (v : Q ⊕ R) : f (e v) = Sum.elim (F.inducedColoring f Q)
      (F.inducedColoring f R) v := by
    cases v <;> rfl
  let P (v : Q ⊕ R) := Sum.elim (F.inducedColoring f Q) (F.inducedColoring f R) v = i
  have E : {v // P v} ≃ {v // f v = i} :=
    e.subtypeEquiv (fun v => by rw [hc])
  simp only [colorClassSize,← Nat.card_eq_fintype_card]
  exact (Nat.card_congr E.symm).trans ((Nat.card_congr (Equiv.subtypeSum (p := P))).trans Nat.card_sum)

theorem colorClassSize_eq_one_of_injective {W : Type} [Fintype W] {G : SimpleGraph W}
    {k : ℕ} (f : G.Coloring (Fin k)) (hf : Function.Injective f)
    (hn : Fintype.card W = k) (i : Fin k) : colorClassSize f i = 1 := by
  have hs : Fintype.card W = Fintype.card (Fin k) := by simpa using hn
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hs⟩)
  exact (Fintype.card_congr (e.subtypeEquiv (q := fun j => j = i)
    (fun _ => Iff.rfl))).trans (Fintype.card_subtype_eq i)

/-- A Hall matching for the available colors extends the complement coloring
with one new vertex of each color. -/
theorem rainbow_extension_of_hall {Q : Finset F.Vertex} (hc : Q.card = k)
    (g : (F.induced (F.compVertices Q)).graph.Coloring (Fin k))
    (hHall : ∀ U : Finset Q, U.card ≤ (U.biUnion (fun v => availableColors g v.val)).card) :
    ∃ f : F.graph.Coloring (Fin k), ∀ i, colorClassSize f i = colorClassSize g i + 1 := by
  classical
  let R := F.compVertices Q
  obtain ⟨z,hz,hzg⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun v : Q => availableColors g v.val)).mp hHall
  let h (v : F.Vertex) := if hv : v ∈ Q then z ⟨v,hv⟩ else g ⟨v,by simp [hv]⟩
  let f : F.graph.Coloring (Fin k) := SimpleGraph.Coloring.mk h (by
    intro v w ha
    by_cases hv : v ∈ Q <;> by_cases hw : w ∈ Q
    · simp only [h,dite_eq_left hv,dite_eq_left hw]
      exact fun he => ha.ne (congrArg Subtype.val (hz he))
    · simpa only [h,dite_eq_left hv,dite_eq_right hw] using
        ((mem_availableColors g _ _).mp (hzg ⟨v,hv⟩) ⟨w,by simp [hw]⟩ ha).symm
    · simpa only [h,dite_eq_right hv,dite_eq_left hw] using
        (mem_availableColors g _ _).mp (hzg ⟨w,hw⟩) ⟨v,by simp [hv]⟩ ha.symm
    · simpa [h,hv,hw] using g.valid (show (F.induced R).graph.Adj
        ⟨v,by simp [R,hv]⟩ ⟨w,by simp [R,hw]⟩ from ha))
  have hg : F.inducedColoring f R = g := by
    apply DFunLike.ext
    intro w
    have hw : w.val ∉ Q := (Finset.mem_sdiff.mp w.property).2
    change h w.val = g w
    exact dite_eq_right hw
  have hF (v : Q) : (F.inducedColoring f Q) v = z v := dite_eq_left v.property
  have hinj : Function.Injective (F.inducedColoring f Q) := by
    intro v w he
    apply hz
    exact (hF v).symm.trans (he.trans (hF w))
  refine ⟨f,fun i => ?_⟩
  rw [colorClassSize_add_compl f Q, hg,colorClassSize_eq_one_of_injective _ hinj
    (by change Fintype.card Q = k; rw [Fintype.card_coe,hc]),
    Nat.add_comm]

end FiniteGraph

theorem Minimal.complement_card (hm : Minimal k s F) {X : Finset F.Vertex}
    (hX : X.card = k) : (Finset.univ \ X).card = k*(s-1) ∧ 0 < s := by
  classical
  have hp : 0 < k := by have := hm.palette_ge; omega
  have horder : (Finset.univ : Finset F.Vertex).card = k*s := Finset.card_univ.trans hm.order_eq
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
  rw [hX,horder] at h
  have hs : 0 < s := by
    by_contra! hs
    simp [Nat.eq_zero_of_le_zero hs] at h
    omega
  exact ⟨by rw [Nat.mul_sub_left_distrib,Nat.mul_one]; omega,hs⟩

/-- Distinct available colors on a deleted block extend a uniform coloring. -/
theorem Minimal.extend_rainbow (hm : Minimal k s F) {X : Finset F.Vertex} (hX : X.card = k)
    (g : (F.induced (Finset.univ \ X)).graph.Coloring (Fin k))
    (hg : ∀ c, (fiber g c).card = s-1)
    (hHall : ∀ U : Finset X, U.card ≤ (U.biUnion (fun v => availableColors g v.val)).card) :
    F.Equitable k := by
  obtain ⟨f,hf⟩ := FiniteGraph.rainbow_extension_of_hall hX g hHall
  have hs := (hm.complement_card hX).2
  have hsize (c : Fin k) : colorClassSize f c = s := by
    rw [hf, FiniteGraph.colorClassSize_eq_fiber, hg]
    exact Nat.sub_add_cancel hs
  exact ⟨f, fun i j => by
    rw [hsize i, hsize j]
    exact ⟨Nat.le_succ _, Nat.le_succ _⟩⟩

/-- If each vertex has at least all but one color available, only Hall's
condition on the full block needs an additional check. -/
theorem hall_of_large_lists {X : Finset F.Vertex} (hX : X.card = k)
    (L : X → Finset (Fin k)) (hL : ∀ x, k ≤ (L x).card + 1)
    (hfull : (Finset.univ : Finset X).biUnion L = Finset.univ) :
    ∀ U : Finset X, U.card ≤ (U.biUnion L).card := by
  classical
  intro U
  have hX' : (Finset.univ : Finset X).card = k := by rw [Finset.card_univ,Fintype.card_coe,hX]
  by_cases hU : U = Finset.univ
  · rw [hU,hfull,hX',Finset.card_univ,Fintype.card_fin]
  by_cases h : U.Nonempty
  · obtain ⟨x,hx⟩ := h
    have hh := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ U,hU⟩)
    rw [hX'] at hh
    have hi := Finset.card_le_card (Finset.subset_biUnion_of_mem L hx)
    have := hL x
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

end
end ChenLihWu.Certificate
