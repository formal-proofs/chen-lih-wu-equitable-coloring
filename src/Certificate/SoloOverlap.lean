module

public import Certificate.SoloCore

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace FiniteGraph

variable {F : FiniteGraph} {p s : ℕ}

structure CliqueOverlap (F : FiniteGraph) (p : ℕ) where
  left : Finset F.Vertex
  right : Finset F.Vertex
  left_clique : Clique F left
  right_clique : Clique F right
  left_card : left.card = p - 1
  right_card : right.card = p - 1
  different : left ≠ right
  overlap : (left ∩ right).Nonempty

private theorem CliqueOverlap.vertices_right_le_two
    {f : F.graph.Coloring (Fin p)} (G : F.SoloRegular f) (D : F.CliqueOverlap p)
    (hp : 2 ≤ p) (hNo : ∀ Q : Finset F.Vertex, Clique F Q → Q.card ≠ p)
    {x : F.Vertex} (hx : x ∉ D.right) :
    (neighbors F D.right x).card ≤ 2 := by
  classical
  let Y := neighbors F D.right x
  let U := Y.filter (F.SoloArc f x)
  have hU : U.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra hne
    obtain ⟨huY,huS⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvY,hvS⟩ := Finset.mem_filter.mp hv
    have hUR := (Finset.mem_filter.mp huY).1
    have hVR := (Finset.mem_filter.mp hvY).1
    have ha (z : F.Vertex) (hz : z ∈ D.right) : F.graph.Adj x z := by
      by_cases he : z = u
      · exact he.symm ▸ huS.adj
      by_cases he' : z = v
      · exact he'.symm ▸ hvS.adj
      have hzU := D.right_clique _ hz _ hUR he
      have hzV := D.right_clique _ hz _ hVR he'
      by_cases hzu : F.SoloArc f z u
      · exact G.in_clique u x (mem_soloIn.mpr huS) z (mem_soloIn.mpr hzu)
          (fun h => hx (h.symm ▸ hz))
      · have hzv : F.SoloArc f z v := by
          by_contra hbad
          exact f.valid (D.right_clique _ hUR _ hVR hne) (G.non_solo_eq z u v hzU hzV hzu hbad)
        exact G.in_clique v x (mem_soloIn.mpr hvS) z (mem_soloIn.mpr hzv)
          (fun h => hx (h.symm ▸ hz))
    exact hNo _ (clique_insert_of_adjacent D.right_clique ha)
      (by rw [Finset.card_insert_of_notMem hx,D.right_card]; omega)
  have hR : (Y \ U).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra hne
    obtain ⟨hu,hu'⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hv,hv'⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨huR,ha⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvR,hb⟩ := Finset.mem_filter.mp hv
    exact f.valid (D.right_clique _ huR _ hvR hne)
      (G.non_solo_eq x u v ha hb
        (fun h => hu' (Finset.mem_filter.mpr ⟨hu,h⟩))
        (fun h => hv' (Finset.mem_filter.mpr ⟨hv,h⟩)))
  have hs := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (s := Y) (F.SoloArc f x))
  change Y.card ≤ 2
  change (Y \ U).card + U.card = Y.card at hs
  omega

def CliqueOverlap.swap (D : F.CliqueOverlap p) : F.CliqueOverlap p :=
  ⟨D.right,D.left,D.right_clique,D.left_clique,D.right_card,D.left_card,D.different.symm,
    Finset.inter_comm D.left D.right ▸ D.overlap⟩

theorem CliqueOverlap.five {f : F.graph.Coloring (Fin p)} (G : F.SoloRegular f)
    (D : F.CliqueOverlap p) (hp : 5 ≤ p)
    (hNo : ∀ Q : Finset F.Vertex, Clique F Q → Q.card ≠ p) :
    p = 5 ∧ (D.left ∩ D.right).card = 2 ∧
    ∀ x ∈ D.left \ D.right, ∀ y ∈ D.right \ D.left, ¬ F.graph.Adj x y := by
  classical
  have hnot : ¬ D.left ⊆ D.right :=
    fun h => D.different (Finset.eq_of_subset_of_card_le h (D.left_card.trans D.right_card.symm).ge)
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp hnot
  have hsub (x : F.Vertex) (hx : x ∈ D.left) (hx' : x ∉ D.right) :
      D.left ∩ D.right ⊆ neighbors F D.right x := by
    intro v hv
    obtain ⟨hvl,hvr⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_filter.mpr ⟨hvr,D.left_clique _ hx _ hvl (fun h => hx' (h.symm ▸ hvr))⟩
  have hcap := (Finset.card_le_card (hsub x hx hx')).trans
    (D.vertices_right_le_two G (by omega) hNo hx')
  obtain ⟨v,hv⟩ := D.overlap
  have hvL := (Finset.mem_inter.mp hv).1
  have hvR := (Finset.mem_inter.mp hv).2
  have hsub' : (D.left ∪ D.right).erase v ⊆ neighbors F Finset.univ v := by
    intro u hu
    obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_union.mp hu).elim (fun hi => D.left_clique v hvL u hi hne.symm)
        (fun hi => D.right_clique v hvR u hi hne.symm)⟩
  have hUC := (Finset.card_le_card hsub').trans_eq (G.degree v)
  rw [Finset.card_erase_of_mem (Finset.mem_union_left _ hvL)] at hUC
  have hsum := Finset.card_union_add_card_inter D.left D.right
  rw [D.left_card,D.right_card] at hsum
  have hI : (D.left ∩ D.right).card = 2 := by omega
  refine ⟨by omega,hI,?_⟩
  intro x hx y hy ha
  have hxL := (Finset.mem_sdiff.mp hx).1
  have hxR := (Finset.mem_sdiff.mp hx).2
  have hN : D.left ∩ D.right = neighbors F D.right x :=
    Finset.eq_of_subset_of_card_le (hsub x hxL hxR)
      ((D.vertices_right_le_two G (by omega) hNo hxR).trans_eq hI.symm)
  have hyN : y ∈ neighbors F D.right x := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1,ha⟩
  exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp (hN.symm ▸ hyN)).1

/-- In the absence of large overlapping cliques, solo edges would be
symmetric. A switch on a mutual solo edge produces the forbidden overlap. -/
theorem UniformNoNear.has_overlap_of_no_clique (H : F.UniformNoNear p s)
    (hd : maximumDegree F.graph ≤ p) (hp : 4 ≤ p) (hV : Nonempty F.Vertex)
    (hNo : ∀ Q : Finset F.Vertex, Clique F Q → Q.card ≠ p) :
    Nonempty (F.CliqueOverlap p) := by
  classical
  by_contra hnone
  -- Adding its center to the incoming solo neighbors gives a clique of size p−1.
  -- In the absence of an overlap, two such cliques meeting at any vertex coincide.
  have overlap_eq {f g : F.graph.Coloring (Fin p)} (G : F.SoloRegular f) (G' : F.SoloRegular g)
      (x y : F.Vertex) (hI : (insert x (F.soloIn f x) ∩ insert y (F.soloIn g y)).Nonempty) :
      insert x (F.soloIn f x) = insert y (F.soloIn g y) := by
    have cl {c : F.graph.Coloring (Fin p)} (R : F.SoloRegular c) (v : F.Vertex) :
        Clique F (insert v (F.soloIn c v)) :=
      clique_insert_of_adjacent (R.in_clique v) (fun _ h => (mem_soloIn.mp h).adj.symm)
    have size {c : F.graph.Coloring (Fin p)} (R : F.SoloRegular c) (v : F.Vertex) :
        (insert v (F.soloIn c v)).card = p - 1 := by
      rw [Finset.card_insert_of_notMem (fun h => (mem_soloIn.mp h).adj.ne rfl), R.in_card]
      omega
    by_contra h
    exact hnone ⟨⟨_, _, cl G x, cl G' y, size G x, size G' y, h, hI⟩⟩
  have reverseSolo (f : F.graph.Coloring (Fin p)) (G : F.SoloRegular f)
      {x y : F.Vertex} (he : F.SoloArc f x y) : F.SoloArc f y x := by
    have hXY := overlap_eq G G x y
      ⟨x,Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,Finset.mem_insert_of_mem (mem_soloIn.mpr he)⟩⟩
    have hyX : y ∈ insert x (F.soloIn f x) := hXY.symm ▸ Finset.mem_insert_self _ _
    exact mem_soloIn.mp ((Finset.mem_insert.mp hyX).resolve_left he.adj.ne.symm)
  obtain ⟨f,hf⟩ := H.uniform
  have G := H.soloRegular_of_no_clique hd (by omega) f hf hNo
  obtain ⟨v⟩ := hV
  let M := neighbors F Finset.univ v \ F.soloOut f v
  have hM : M.card = 2 := G.nonsolo_card (by omega) v
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < M.card by rw [hM]; decide)
  obtain ⟨hxN,hxOut⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyN,hyOut⟩ := Finset.mem_sdiff.mp hy
  have hxA := (Finset.mem_filter.mp hxN).2
  have hyA := (Finset.mem_filter.mp hyN).2
  have hcolorxy : f x = f y := G.non_solo_eq v x y hxA hyA
    (fun h => hxOut (mem_soloOut.mpr h)) (fun h => hyOut (mem_soloOut.mpr h))
  have hcan (z : F.Vertex) (hz : F.graph.Adj v z) (he : f z = f x) : z = x ∨ z = y := by
    have hzM : z ∈ M := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,fun h =>
      hxOut (((mem_soloOut.mp h).2 x hxA he.symm).symm ▸ h)⟩
    have hh : M = {x,y} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩) (by simp [hM,hxy])).symm
    simpa [hh] using hzM
  obtain ⟨z,hz,hzv⟩ : ∃ z ∈ F.soloIn f x, f z ≠ f v := by
    by_contra! all_same
    have hcard : (F.soloIn f x).card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb => by
      by_contra h
      exact f.valid (G.in_clique x a ha b hb h) ((all_same a ha).trans (all_same b hb).symm))
    rw [G.in_card] at hcard
    omega
  have hzx := mem_soloIn.mp hz
  have hzy : z ≠ y := fun h => f.valid hzx.adj (h.symm ▸ hcolorxy.symm)
  have hzv' : z ≠ v := fun h => hzv (congrArg f h)
  have hnAdj : ¬ F.graph.Adj v z := by
    intro ha
    by_cases hh : F.SoloArc f v z
    · have hV : v ∈ F.soloIn f z := mem_soloIn.mpr hh
      have hX : x ∈ F.soloIn f z := mem_soloIn.mpr (reverseSolo f G hzx)
      have CX := overlap_eq G G v z
        ⟨v,Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,Finset.mem_insert_of_mem hV⟩⟩
      have h := CX.symm ▸ (show x ∈ insert z (F.soloIn f z) from Finset.mem_insert_of_mem hX)
      exact hxOut (mem_soloOut.mpr (reverseSolo f G
        (mem_soloIn.mp ((Finset.mem_insert.mp h).resolve_left hxA.ne.symm))))
    · exact f.valid hzx.adj (G.non_solo_eq v z x ha hxA hh (fun h => hxOut (mem_soloOut.mpr h)))
  obtain ⟨g,hg⟩ := solo_swap hzx (reverseSolo f G hzx)
  have hgU (c : Fin p) := (colorClassSize_reindex_vertices f g _ hg c).trans (hf c)
  have G' := H.soloRegular_of_no_clique hd (by omega) g hgU hNo
  have hyNew : g y = f y := (hg y).trans (congrArg f
    (Equiv.swap_apply_of_ne_of_ne hzy.symm hxy.symm))
  have hs : F.SoloArc g v y := ⟨hyA,fun w hw he => by
    have hwz : w ≠ z := fun h => hnAdj (h ▸ hw)
    have hwx : w ≠ x := by
      intro h
      subst w
      rw [hg,Equiv.swap_apply_right,hyNew] at he
      exact f.valid hzx.adj (he.trans hcolorxy.symm)
    have hn := (hg w).trans (congrArg f (Equiv.swap_apply_of_ne_of_ne hwz hwx))
    exact (hcan w hw (hn.symm.trans (he.trans (hyNew.trans hcolorxy.symm)))).resolve_left hwx⟩
  have hXY := overlap_eq G G' v v
      ⟨v,Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,Finset.mem_insert_self _ _⟩⟩
  have hyX : y ∈ insert v (F.soloIn f v) := hXY.symm ▸ (Finset.mem_insert_of_mem (mem_soloIn.mpr (reverseSolo g G' hs)))
  exact hyOut (mem_soloOut.mpr (reverseSolo f G
    (mem_soloIn.mp ((Finset.mem_insert.mp hyX).resolve_left hyA.ne.symm))))

end FiniteGraph

end
end ChenLihWu.Certificate
