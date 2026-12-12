module

public import Certificate.RigidColoring
public import Certificate.CliqueAttachmentDense

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace FiniteGraph

variable {F : FiniteGraph} {p s : ℕ}

/-- Swap the colors of two vertices that are each other's unique neighbor of
the other's color. -/
theorem solo_swap {f : F.graph.Coloring (Fin p)} {x y : F.Vertex}
    (hxy : F.SoloArc f x y) (hyx : F.SoloArc f y x) :
    ∃ g : F.graph.Coloring (Fin p), ∀ v, g v = f (Equiv.swap x y v) := by
  classical
  let c (v : F.Vertex) := f (Equiv.swap x y v)
  have at_endpoint {a b : F.Vertex} (h : F.SoloArc f a b) (v : F.Vertex) (ha : F.graph.Adj a v) :
      f (Equiv.swap a b a) ≠ f (Equiv.swap a b v) := by
    rw [Equiv.swap_apply_left]
    by_cases hv : v = b
    · subst v
      simpa using (f.valid h.adj).symm
    · rw [Equiv.swap_apply_of_ne_of_ne ha.ne.symm hv]
      exact fun he => hv (h.2 v ha he.symm)
  refine ⟨recolorOn f {x,y} c ?_ ?_,fun _ => rfl⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp only [c, Equiv.swap_apply_of_ne_of_ne hv.1 hv.2]
  · intro v hv w hvw
    rcases Finset.mem_insert.mp hv with hx | hy
    · subst v
      exact at_endpoint hxy w hvw
    · have hv := Finset.mem_singleton.mp hy
      subst v
      simpa only [c, Equiv.swap_comm y x] using at_endpoint hyx w hvw

private theorem recolor_solo_pair (f : F.graph.Coloring (Fin p)) {x y v : F.Vertex}
    (hx : F.SoloArc f x v) (hy : F.SoloArc f y v) (hxy : x ≠ y)
    (hind : ¬ F.graph.Adj x y)
    (hcolor : ∀ z, F.graph.Adj v z → f z = f x → z = x ∨ z = y) :
    ∃ g : F.graph.Coloring (Fin p), ∀ i,
      colorClassSize g i + (if i = f y then 1 else 0) =
        colorClassSize f i + (if i = f v then 1 else 0) := by
  classical
  let P : Finset F.Vertex := {x,y}
  -- Swap v with x, then move y from its old color into the original color of v.
  let c := Function.update (fun a => f (Equiv.swap v x a)) y (f v)
  have cv : c v = f x := by simp [c, Function.update_of_ne hy.adj.ne.symm]
  have pair_solo {a : F.Vertex} (ha : a ∈ P) : F.SoloArc f a v := by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  have pair_color {a : F.Vertex} (ha : a ∈ P) : c a = f v := by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [c, Function.update_of_ne hxy]
  have rest {a : F.Vertex} (hav : a ≠ v) (ha : a ∉ P) : c a = f a := by
    obtain ⟨hax, hay⟩ : a ≠ x ∧ a ≠ y := by simpa [P] using ha
    simp [c, Function.update_of_ne hay, Equiv.swap_apply_of_ne_of_ne hav hax]
  have pair_independent {a b : F.Vertex} (ha : a ∈ P) (hb : b ∈ P) : ¬ F.graph.Adj a b := by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [fun h => h.ne rfl, hind, fun h => hind h.symm, fun h => h.ne rfl]
  let g := recolorOn f (insert v P) c (by
    intro a ha
    simp only [Finset.mem_insert, not_or] at ha
    exact rest ha.1 ha.2) (by
    intro a ha b hab
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rw [cv]
      by_cases hb : b ∈ P
      · rw [pair_color hb]
        exact f.valid hx.adj
      · rw [rest hab.ne.symm hb]
        exact fun he => hb (by simpa [P] using hcolor b hab he.symm)
    · rw [pair_color ha]
      by_cases hb : b = v
      · subst b
        rw [cv]
        exact (f.valid hx.adj).symm
      · have hout : b ∉ P := fun h => pair_independent ha h hab
        rw [rest hb hout]
        exact fun he => hb ((pair_solo ha).2 b hab he.symm))
  have outside (a : F.Vertex) (hay : a ≠ y) : g a = f (Equiv.swap v x a) := by
    change c a = _
    exact Function.update_of_ne hay ..
  have gy : g y = f v := pair_color (by simp [P])
  refine ⟨g, fun i => ?_⟩
  simpa only [gy, Equiv.swap_apply_of_ne_of_ne hy.adj.ne hxy.symm] using
    color_counts_move f g (Equiv.swap v x) y outside i

theorem UniformNoNear.solo_in_clique (H : F.UniformNoNear p s)
    (hd : maximumDegree F.graph ≤ p) (f : F.graph.Coloring (Fin p))
    (hf : ∀ i, colorClassSize f i = s) {v x y : F.Vertex} (hx : F.SoloArc f x v)
    (hy : F.SoloArc f y v) (hne : x ≠ y) : F.graph.Adj x y := by
  by_contra hn
  have fix (u w : F.Vertex) (hu : F.SoloArc f u v) (hw : F.SoloArc f w v)
      (hne : u ≠ w) (hn : ¬ F.graph.Adj u w)
      (hc : ∀ z, F.graph.Adj v z → f z = f u → z = u ∨ z = w) : False := by
    obtain ⟨g,hg⟩ := recolor_solo_pair f hu hw hne hn hc
    exact H.noNear g ⟨f w,f v,f.valid hw.adj,fun i => by rw [hg,hf]⟩
  by_cases he : f x = f y
  · apply fix x y hx hy hne hn
    intro z hz hzf
    by_contra! h
    have hsub : ({x,y,z} : Finset F.Vertex) ⊆ F.colorNeighbors f v (f x) := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_colorNeighbors]
      exact ⟨⟨hx.adj.symm,True.intro⟩,⟨hy.adj.symm,he.symm⟩,⟨hz,hzf⟩⟩
    have hcard := (Finset.card_le_card hsub).trans (H.colorNeighbors_le_two hd f hf v (f x))
    simp [hne,h.1.symm,h.2.symm] at hcard
  · rcases H.one_solo_of_two_colors hd f hf hx.adj.symm hy.adj.symm he with hv | hv
    · exact fix x y hx hy hne hn (fun z hz h => Or.inl (hv.2 z hz h))
    · exact fix y x hy hx hne.symm (fun h => hn h.symm) (fun z hz h => Or.inl (hv.2 z hz h))

def soloOut (F : FiniteGraph) (f : F.graph.Coloring (Fin p)) (x : F.Vertex) :=
  Finset.univ.filter (fun y => F.SoloArc f x y)

def soloIn (F : FiniteGraph) (f : F.graph.Coloring (Fin p)) (x : F.Vertex) :=
  Finset.univ.filter (fun y => F.SoloArc f y x)

@[simp] theorem mem_soloOut {f : F.graph.Coloring (Fin p)} {x y : F.Vertex} :
    y ∈ F.soloOut f x ↔ F.SoloArc f x y := by simp [soloOut]

@[simp] theorem mem_soloIn {f : F.graph.Coloring (Fin p)} {x y : F.Vertex} :
    y ∈ F.soloIn f x ↔ F.SoloArc f y x := by simp [soloIn]

/-- The local structure of a coloring with no nearly equitable perturbation
when a palette-sized clique is absent. -/
structure SoloRegular (F : FiniteGraph) (f : F.graph.Coloring (Fin p)) : Prop where
  degree (v : F.Vertex) : (neighbors F Finset.univ v).card = p
  out_card (v : F.Vertex) : (F.soloOut f v).card = p - 2
  in_card (v : F.Vertex) : (F.soloIn f v).card = p - 2
  in_clique (v : F.Vertex) : Clique F (F.soloIn f v)
  sees (v : F.Vertex) (i : Fin p) : i ≠ f v → ∃ w, F.graph.Adj v w ∧ f w = i
  non_solo_eq (v x y : F.Vertex) (hx : F.graph.Adj v x) (hy : F.graph.Adj v y) :
    ¬ F.SoloArc f v x → ¬ F.SoloArc f v y → f x = f y

theorem SoloRegular.out_subset_neighbors {f : F.graph.Coloring (Fin p)} (v : F.Vertex) :
    F.soloOut f v ⊆ neighbors F Finset.univ v := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_soloOut.mp hx).adj⟩

theorem SoloRegular.nonsolo_card {f : F.graph.Coloring (Fin p)} (G : F.SoloRegular f)
    (hp : 2 ≤ p) (v : F.Vertex) :
    (neighbors F Finset.univ v \ F.soloOut f v).card = 2 := by
  rw [Finset.card_sdiff_of_subset (out_subset_neighbors v),G.degree,G.out_card]
  omega

private theorem solo_sum (f : F.graph.Coloring (Fin p)) :
    (∑ v : F.Vertex, (F.soloOut f v).card) = ∑ v : F.Vertex, (F.soloIn f v).card := by
  classical
  simp only [soloOut,soloIn,Finset.card_filter]
  exact Finset.sum_comm

private theorem UniformNoNear.out_card_lower (H : F.UniformNoNear p s)
    (hd : maximumDegree F.graph ≤ p) (hp : 2 ≤ p)
    (f : F.graph.Coloring (Fin p)) (hf : ∀ i, colorClassSize f i = s) (v : F.Vertex) :
    p - 2 ≤ (F.soloOut f v).card := by
  classical
  let P := Finset.univ.erase (f v)
  let T := P.filter (fun i => (F.colorNeighbors f v i).card = 1)
  have hP : P.card = p - 1 := by simp [P,Finset.card_erase_of_mem]
  have hsee (i : Fin p) (hi : i ∈ P) : 1 ≤ (F.colorNeighbors f v i).card :=
    Finset.card_pos.mpr (by
      obtain ⟨w,hw⟩ := H.sees f hf v i (Finset.mem_erase.mp hi).1
      exact ⟨w,mem_colorNeighbors.mpr hw⟩)
  have hb (i : Fin p) (hi : i ∈ P \ T) : 1 ≤ (F.colorNeighbors f v i).card - 1 := by
    have h := hsee i (Finset.mem_sdiff.mp hi).1
    have hn : (F.colorNeighbors f v i).card ≠ 1 := fun h =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,h⟩)
    omega
  have hsum := H.neighbor_excess hd f hf v (show 0 < p by omega)
  have hbound : (P \ T).card ≤ 1 := by
    calc
      _ = ∑ i ∈ P \ T, (1 : ℕ) := by simp
      _ ≤ ∑ i ∈ P \ T, ((F.colorNeighbors f v i).card - 1) := Finset.sum_le_sum hb
      _ ≤ ∑ i ∈ P, ((F.colorNeighbors f v i).card - 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)
      _ ≤ 1 := hsum
  have hTc : p - 2 ≤ T.card := by
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (s := P)
      (fun i => (F.colorNeighbors f v i).card = 1))
    change (P \ T).card + T.card = P.card at hc
    omega
  have hsub : T ⊆ (F.soloOut f v).image f := by
    intro i hi
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hi).2
    have hfx : f x = i := (mem_colorNeighbors.mp (hx.symm ▸ Finset.mem_singleton_self x)).2
    exact Finset.mem_image.mpr ⟨x,mem_soloOut.mpr (solo_iff_neighbors.mpr (hfx.symm ▸ hx)),hfx⟩
  exact hTc.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)

theorem UniformNoNear.soloRegular_of_no_clique (H : F.UniformNoNear p s)
    (hd : maximumDegree F.graph ≤ p) (hp : 3 ≤ p)
    (f : F.graph.Coloring (Fin p)) (hf : ∀ i, colorClassSize f i = s)
    (hn : ∀ Q : Finset F.Vertex, Clique F Q → Q.card ≠ p) : F.SoloRegular f := by
  classical
  have out_lower (v : F.Vertex) := H.out_card_lower hd (by omega) f hf v
  have in_cl (v : F.Vertex) : Clique F (F.soloIn f v) := fun x hx y hy hxy =>
    H.solo_in_clique hd f hf (mem_soloIn.mp hx) (mem_soloIn.mp hy) hxy
  have in_upper (v : F.Vertex) : (F.soloIn f v).card ≤ p - 2 := by
    have hv : v ∉ F.soloIn f v := fun h => (mem_soloIn.mp h).adj.ne rfl
    have hc : Clique F (insert v (F.soloIn f v)) :=
      clique_insert_of_adjacent (in_cl v) (fun _ h => (mem_soloIn.mp h).adj.symm)
    by_contra! h
    have h' : p ≤ (insert v (F.soloIn f v)).card := by
      rw [Finset.card_insert_of_notMem hv]
      omega
    obtain ⟨Q,hQ,hcard⟩ := Finset.exists_subset_card_eq h'
    exact hn Q (fun a ha b hb hab => hc a (hQ ha) b (hQ hb) hab) hcard
  have hsum := solo_sum f
  -- Total in-degree equals total out-degree, so every pointwise bound is tight.
  have lower := Finset.sum_le_sum (s := Finset.univ) (fun v _ => out_lower v)
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun v _ => in_upper v)
  have hcOut (v : F.Vertex) : (F.soloOut f v).card = p - 2 :=
    ((Finset.sum_eq_sum_iff_of_le (fun u _ => out_lower u)).mp
      (le_antisymm lower (hsum ▸ upper)) v (Finset.mem_univ _)).symm
  have hcIn (v : F.Vertex) : (F.soloIn f v).card = p - 2 :=
    (Finset.sum_eq_sum_iff_of_le (fun u _ => in_upper u)).mp
      (le_antisymm upper (hsum ▸ lower)) v (Finset.mem_univ _)
  have heq (v x y : F.Vertex) (hx : F.graph.Adj v x) (hy : F.graph.Adj v y)
      (hnx : ¬ F.SoloArc f v x) (hny : ¬ F.SoloArc f v y) : f x = f y := by
    by_contra h
    exact (H.one_solo_of_two_colors hd f hf hx hy h).elim hnx hny
  refine ⟨?_,hcOut,hcIn,in_cl,H.sees f hf,heq⟩
  intro v
  let N := neighbors F Finset.univ v
  let e := N.image f
  have he : e = Finset.univ.erase (f v) := by
    ext i
    constructor
    · rintro hi
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_erase.mpr ⟨(f.valid (Finset.mem_filter.mp hw).2).symm,Finset.mem_univ _⟩
    · intro hi
      obtain ⟨w,hw,hc⟩ := H.sees f hf v i (Finset.mem_erase.mp hi).1
      exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩,hc⟩
  have hec : e.card = p - 1 := by simp [he,Finset.card_erase_of_mem]
  have hdv : N.card ≤ p := F.neighbors_card_le hd v
  have hN : e.card ≤ N.card := Finset.card_image_le
  change N.card = p
  by_contra h
  have hinj : Set.InjOn f (N : Set F.Vertex) := by
    apply Finset.card_image_iff.mp
    change e.card = N.card
    omega
  have hsub : N ⊆ F.soloOut f v := by
    intro x hx
    have hAdj := (Finset.mem_filter.mp hx).2
    exact mem_soloOut.mpr ⟨hAdj,fun z hz he =>
      hinj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩) hx he⟩
  have hcard := Finset.card_le_card hsub
  rw [hcOut] at hcard
  omega

end FiniteGraph

end
end ChenLihWu.Certificate
