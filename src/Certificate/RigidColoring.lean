module

public import Certificate.OddComponentSplit

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace FiniteGraph

variable {F : FiniteGraph} {p s : ℕ}

/-- The coloring data on a complement from which neither defect can be absorbed. -/
structure UniformNoNear (F : FiniteGraph) (p s : ℕ) : Prop where
  uniform : ∃ f : F.graph.Coloring (Fin p), ∀ i, colorClassSize f i = s
  noNear : ∀ f : F.graph.Coloring (Fin p), ¬ F.IsNearlyEquitable f s

theorem colorClassSize_reindex_vertices (f g : F.graph.Coloring (Fin p)) (e : F.Vertex ≃ F.Vertex)
    (he : ∀ v, g v = f (e v)) (i : Fin p) : colorClassSize g i = colorClassSize f i :=
  Fintype.card_congr (e.subtypeEquiv (fun v => by rw [he]))

/-- To check a recoloring on a set, only edges incident to that set need checking. -/
def recolorOn (f : F.graph.Coloring (Fin p)) (S : Finset F.Vertex) (c : F.Vertex → Fin p)
    (outside : ∀ v ∉ S, c v = f v)
    (incident : ∀ v ∈ S, ∀ w, F.graph.Adj v w → c v ≠ c w) : F.graph.Coloring (Fin p) :=
  SimpleGraph.Coloring.mk c (by
    intro v w hvw
    by_cases hv : v ∈ S
    · exact incident v hv w hvw
    by_cases hw : w ∈ S
    · exact (incident w hw v hvw.symm).symm
    · rw [outside v hv, outside w hw]
      exact f.valid hvw)

/-- Permuting vertices preserves class sizes. If one vertex changes color after
the permutation, its old and new colors account for the entire change. -/
theorem color_counts_move (f g : F.graph.Coloring (Fin p)) (e : Equiv.Perm F.Vertex)
    (x : F.Vertex) (outside : ∀ v, v ≠ x → g v = f (e v)) (i : Fin p) :
    colorClassSize g i + (if i = f (e x) then 1 else 0) =
      colorClassSize f i + (if i = g x then 1 else 0) := by
  classical
  let indicator (j : Fin p) : ℕ := if i = j then 1 else 0
  have card_sum (d : F.graph.Coloring (Fin p)) : colorClassSize d i = ∑ v, indicator (d v) := by
    rw [colorClassSize_eq_fiber]
    simp only [fiber, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : i = d v <;> simp [indicator, h, eq_comm]
  have unchanged : (∑ v ∈ Finset.univ.erase x, indicator (g v)) =
      ∑ v ∈ Finset.univ.erase x, indicator (f (e v)) :=
    Finset.sum_congr rfl (fun v hv => congrArg indicator (outside v (Finset.ne_of_mem_erase hv)))
  have before := Finset.sum_erase_add Finset.univ (fun v => indicator (f (e v))) (Finset.mem_univ x)
  have after := Finset.sum_erase_add Finset.univ (fun v => indicator (g v)) (Finset.mem_univ x)
  rw [Equiv.sum_comp e (fun v => indicator (f v))] at before
  rw [unchanged] at after
  rw [card_sum, card_sum]
  change _ + indicator (f (e x)) = _ + indicator (g x)
  omega

/-- An equitable coloring is locked if a nearly equitable coloring is
impossible. An omitted neighbor color would allow a single-vertex move. -/
theorem UniformNoNear.sees (H : F.UniformNoNear p s) (f : F.graph.Coloring (Fin p))
    (hf : ∀ i, colorClassSize f i = s) (v : F.Vertex) (a : Fin p) (ha : a ≠ f v) :
    ∃ w, F.graph.Adj v w ∧ f w = a := by
  classical
  by_contra! hn
  let m := Function.update f v a
  have outside (x : F.Vertex) (hx : x ≠ v) : m x = f x := Function.update_of_ne hx ..
  let g := recolorOn f {v} m (fun x hx => outside x (by simpa using hx)) (by
    intro x hx w hxw
    obtain rfl := Finset.mem_singleton.mp hx
    simpa [m, Function.update_of_ne hxw.ne.symm, eq_comm] using hn w hxw)
  refine H.noNear g ⟨f v,a,ha.symm,fun i => ?_⟩
  have hc := color_counts_move f g (Equiv.refl _) v outside i
  have gv : g v = a := by
    change Function.update f v a v = a
    exact Function.update_self ..
  rw [Equiv.refl_apply, gv, hf] at hc
  convert hc using 1

/-- A directed solo edge for the given ordinary coloring. -/
def SoloArc (f : F.graph.Coloring (Fin p)) (x y : F.Vertex) : Prop :=
  F.graph.Adj x y ∧ ∀ z, F.graph.Adj x z → f z = f y → z = y

theorem SoloArc.adj {f : F.graph.Coloring (Fin p)} {x y : F.Vertex} (h : F.SoloArc f x y) :
    F.graph.Adj x y := h.1

def colorNeighbors (F : FiniteGraph) (f : F.graph.Coloring (Fin p)) (x : F.Vertex) (i : Fin p) :=
  neighbors F (fiber f i) x

theorem mem_colorNeighbors {f : F.graph.Coloring (Fin p)} {x y : F.Vertex} {i : Fin p} :
    y ∈ F.colorNeighbors f x i ↔ F.graph.Adj x y ∧ f y = i := by
  simp only [colorNeighbors,neighbors,Finset.mem_filter,fiber,Finset.mem_univ,true_and,and_comm]

theorem solo_iff_neighbors {f : F.graph.Coloring (Fin p)} {x y : F.Vertex} :
    F.SoloArc f x y ↔ F.colorNeighbors f x (f y) = {y} := by
  constructor
  · intro h
    ext v
    exact ⟨fun hv => Finset.mem_singleton.mpr (h.2 v (mem_colorNeighbors.mp hv).1
      (mem_colorNeighbors.mp hv).2),fun hv => mem_colorNeighbors.mpr
      ⟨(Finset.mem_singleton.mp hv).symm ▸ h.1,congrArg f (Finset.mem_singleton.mp hv)⟩⟩
  · intro h
    have hy : y ∈ F.colorNeighbors f x (f y) := h.symm ▸ Finset.mem_singleton_self _
    exact ⟨(mem_colorNeighbors.mp hy).1,fun z hz he =>
       Finset.mem_singleton.mp (h ▸ mem_colorNeighbors.mpr ⟨hz,he⟩)⟩

/-- The only slack after accounting for one neighbor of each other color
is one extra neighbor in total. -/
theorem UniformNoNear.neighbor_excess (H : F.UniformNoNear p s) (hd : maximumDegree F.graph ≤ p)
    (f : F.graph.Coloring (Fin p)) (hf : ∀ i, colorClassSize f i = s) (v : F.Vertex)
    (hp : 0 < p) :
    ∑ i ∈ Finset.univ.erase (f v), ((F.colorNeighbors f v i).card - 1) ≤ 1 := by
  classical
  let P := Finset.univ.erase (f v)
  let N := neighbors F Finset.univ v
  have hsum : ∑ i ∈ P, (F.colorNeighbors f v i).card = N.card := by
    have h := Finset.card_eq_sum_card_fiberwise (s := N) (t := P) (f := f) (by
      intro w hw
      exact Finset.mem_erase.mpr ⟨(f.valid (Finset.mem_filter.mp hw).2).symm,Finset.mem_univ _⟩)
    rw [h]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    ext w
    simp [N,mem_colorNeighbors,neighbors]
  have hpos (i : Fin p) (hi : i ∈ P) : 1 ≤ (F.colorNeighbors f v i).card := by
    obtain ⟨w,hw⟩ := H.sees f hf v i (Finset.mem_erase.mp hi).1
    exact Finset.card_pos.mpr ⟨w,mem_colorNeighbors.mpr hw⟩
  have hc : P.card = p - 1 := by
    simp [P,Finset.card_erase_of_mem]
  change ∑ i ∈ P, ((F.colorNeighbors f v i).card - 1) ≤ 1
  rw [Finset.sum_tsub_distrib P (g := fun _ => 1) hpos,hsum,Finset.sum_const_nat (fun _ _ => rfl),
    hc,mul_one]
  have he := F.neighbors_card_le hd v
  change N.card ≤ p at he
  omega

theorem UniformNoNear.colorNeighbors_le_two (H : F.UniformNoNear p s)
    (hd : maximumDegree F.graph ≤ p) (f : F.graph.Coloring (Fin p))
    (hf : ∀ i, colorClassSize f i = s) (v : F.Vertex) (i : Fin p) :
    (F.colorNeighbors f v i).card ≤ 2 := by
  classical
  have hp : 0 < p := Nat.zero_lt_of_lt (f v).isLt
  by_cases h : i = f v
  · subst i
    have he : F.colorNeighbors f v (f v) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact f.valid (mem_colorNeighbors.mp hx).1 (mem_colorNeighbors.mp hx).2.symm
    simp [he]
  · have hl := Finset.single_le_sum (f := fun c => (F.colorNeighbors f v c).card - 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
    have hu := hl.trans (H.neighbor_excess hd f hf v hp)
    omega

theorem UniformNoNear.one_solo_of_two_colors (H : F.UniformNoNear p s)
    (hd : maximumDegree F.graph ≤ p) (f : F.graph.Coloring (Fin p))
    (hf : ∀ i, colorClassSize f i = s) {v x y : F.Vertex} (hx : F.graph.Adj v x)
    (hy : F.graph.Adj v y) (hc : f x ≠ f y) : F.SoloArc f v x ∨ F.SoloArc f v y := by
  classical
  by_contra! hbad
  let P := Finset.univ.erase (f v)
  let g (i : Fin p) := (F.colorNeighbors f v i).card - 1
  have hnon (z : F.Vertex) (hz : F.graph.Adj v z) (hn : ¬ F.SoloArc f v z) : 1 ≤ g (f z) := by
    by_contra! he
    have hcard : (F.colorNeighbors f v (f z)).card ≤ 1 := by dsimp [g] at he; omega
    exact hn (solo_iff_neighbors.mpr (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (mem_colorNeighbors.mpr ⟨hz,rfl⟩))
      (by simpa using hcard)).symm)
  have hsub : ({f x,f y} : Finset (Fin p)) ⊆ P := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_erase.mpr ⟨(f.valid hx).symm,Finset.mem_univ _⟩,
      Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨(f.valid hy).symm,Finset.mem_univ _⟩)⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := g) hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simp [hc]),Finset.sum_singleton] at hle
  have hsum : ∑ i ∈ P, g i ≤ 1 := H.neighbor_excess hd f hf v (Nat.zero_lt_of_lt (f v).isLt)
  have h₁ := hnon x hx hbad.1
  have h₂ := hnon y hy hbad.2
  omega

end FiniteGraph

end
end ChenLihWu.Certificate
