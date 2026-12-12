module

public import Certificate.ColoringGlue
public import Certificate.CountListColor
public import Certificate.ParitySwap

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

variable {F : FiniteGraph}

abbrev TwoColorableOn (F : FiniteGraph) (X : Finset F.Vertex) : Prop :=
  ∃ f : F.Vertex → Fin 2, ProperFromLists F X (fun _ => Finset.univ) f

theorem twoColorable_of_equitable {X : Finset F.Vertex} (h : (F.induced X).Equitable 2) :
    TwoColorableOn F X := by
  obtain ⟨g,_⟩ := h
  let f (v : F.Vertex) : Fin 2 := if hv : v ∈ X then g ⟨v,hv⟩ else 0
  exact ⟨f,fun _ _ => Finset.mem_univ _,fun x hx y hy ha => by
    simpa [f,hx,hy] using g.valid (show (F.induced X).graph.Adj ⟨x,hx⟩ ⟨y,hy⟩ from ha)⟩

private structure BalancedShore (F : FiniteGraph) (X : Finset F.Vertex) where
  left : Finset F.Vertex
  right : Finset F.Vertex
  disjoint : Disjoint left right
  cover : left ∪ right = X
  left_independent : Independent F left
  right_independent : Independent F right
  left_le : left.card ≤ right.card + 1
  right_le : right.card ≤ left.card + 1

namespace BalancedShore

private def swap {X : Finset F.Vertex} (P : BalancedShore F X) : BalancedShore F X :=
  ⟨P.right,P.left,P.disjoint.symm,(Finset.union_comm _ _).trans P.cover,
    P.right_independent,P.left_independent,P.right_le,P.left_le⟩

private theorem left_sub {X : Finset F.Vertex} (P : BalancedShore F X) : P.left ⊆ X :=
  fun _ hv => P.cover ▸ Finset.mem_union_left P.right hv

private theorem right_sub {X : Finset F.Vertex} (P : BalancedShore F X) : P.right ⊆ X :=
  fun _ hv => P.cover ▸ Finset.mem_union_right P.left hv

private theorem union {X Y : Finset F.Vertex} (P : BalancedShore F X) (R : BalancedShore F Y)
    (hXY : Disjoint X Y) (hn : ∀ u ∈ X, ∀ v ∈ Y, ¬ F.graph.Adj u v)
    (hP : P.right.card ≤ P.left.card) (hR : R.left.card ≤ R.right.card) :
    Nonempty (BalancedShore F (X ∪ Y)) := by
  classical
  let L := P.left ∪ R.left
  let K := P.right ∪ R.right
  have hdL := hXY.mono P.left_sub R.left_sub
  have hdR := hXY.mono P.right_sub R.right_sub
  refine ⟨⟨L,K,?_,?_,?_,?_,?_,?_⟩⟩
  · apply Finset.disjoint_union_left.mpr
    exact ⟨Finset.disjoint_union_right.mpr ⟨P.disjoint,hXY.mono P.left_sub R.right_sub⟩,
      Finset.disjoint_union_right.mpr ⟨hXY.symm.mono R.left_sub P.right_sub,R.disjoint⟩⟩
  · change (P.left ∪ R.left) ∪ (P.right ∪ R.right) = X ∪ Y
    rw [Finset.union_union_union_comm,P.cover,R.cover]
  · exact Independent.union P.left_independent R.left_independent
      (fun u hu v hv => hn u (P.left_sub hu) v (R.left_sub hv))
  · exact Independent.union P.right_independent R.right_independent
      (fun u hu v hv => hn u (P.right_sub hu) v (R.right_sub hv))
  · change (P.left ∪ R.left).card ≤ (P.right ∪ R.right).card + 1
    rw [Finset.card_union_of_disjoint hdL,Finset.card_union_of_disjoint hdR]
    have := P.left_le
    omega
  · change (P.right ∪ R.right).card ≤ (P.left ∪ R.left).card + 1
    rw [Finset.card_union_of_disjoint hdL,Finset.card_union_of_disjoint hdR]
    have := R.right_le
    omega

end BalancedShore

set_option maxHeartbeats 800000 in
private theorem balanced_on_connected {X : Finset F.Vertex} (hX : ConnectedOn F X)
    (hd : ∀ x ∈ X, (neighbors F X x).card ≤ 2)
    (f : F.Vertex → Fin 2) (hf : ProperFromLists F X (fun _ => Finset.univ) f) :
    Nonempty (BalancedShore F X) := by
  classical
  let L := X.filter (fun v => f v = 0)
  let R := X.filter (fun v => f v ≠ 0)
  have hdLR : Disjoint L R := Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
  have hcover : L ∪ R = X := Finset.filter_union_filter_not_eq _ X
  have mono_independent {Y : Finset F.Vertex} (hY : Y ⊆ X) (color : Fin 2)
      (hcolor : ∀ v ∈ Y, f v = color) : Independent F Y :=
    fun a ha b hb adj => hf.2 a (hY ha) b (hY hb) adj ((hcolor a ha).trans (hcolor b hb).symm)
  have hLi : Independent F L :=
    mono_independent (Finset.filter_subset _ _) 0 (fun _ hv => (Finset.mem_filter.mp hv).2)
  have hRi : Independent F R := by
    apply mono_independent (Finset.filter_subset _ _) 1
    intro v hv
    have h : f v ≠ 0 := (Finset.mem_filter.mp hv).2
    omega
  by_cases hn : R.Nonempty
  · obtain ⟨r,hr⟩ := hn
    obtain ⟨P⟩ := swap_component L R hdLR hr
    have hPU : P.left ∪ P.right = X := by
      apply hX.closed_subset_eq ((Finset.union_subset_union P.left_sub P.right_sub).trans hcover.subset)
        ⟨r,Finset.mem_union_right _ P.anchor⟩
      intro a ha b hb h
      have hb' : b ∈ L ∪ R := hcover.symm ▸ hb
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb' with hb | hb
      · exact (hLi a (P.left_sub ha) b hb h).elim
      · by_cases ht : b ∈ P.right
        · exact Finset.mem_union_right _ ht
        · exact (P.left_misses a ha b (Finset.mem_sdiff.mpr ⟨hb,ht⟩) h).elim
      · by_cases ht : b ∈ P.left
        · exact Finset.mem_union_left _ ht
        · exact (P.right_misses a ha b (Finset.mem_sdiff.mpr ⟨hb,ht⟩) h).elim
      · exact (hRi a (P.right_sub ha) b hb h).elim
    have shore_eq {A B U V : Finset F.Vertex} (hA : A ⊆ U) (hB : B ⊆ V)
        (hdis : Disjoint U V) (h : A ∪ B = U ∪ V) : A = U := by
      refine Finset.Subset.antisymm hA (fun x hx => ?_)
      have hxAB : x ∈ A ∪ B := h.symm ▸ Finset.mem_union_left V hx
      exact (Finset.mem_union.mp hxAB).resolve_right (fun hb => Finset.disjoint_left.mp hdis hx (hB hb))
    have hboth := hPU.trans hcover.symm
    have hPL := shore_eq P.left_sub P.right_sub hdLR hboth
    have hPR := shore_eq P.right_sub P.left_sub hdLR.symm (by rwa [Finset.union_comm P.right, Finset.union_comm R])
    -- Counting edges at either shore gives at most two edges per vertex on that shore.
    have edge_bound {U V : Finset F.Vertex} (hU : U ⊆ X) (hV : V ⊆ X)
        (total : ∑ x ∈ U, (neighbors F V x).card = P.edges) : P.edges ≤ 2 * U.card := by
      rw [← total]
      simpa [Nat.mul_comm] using Finset.sum_le_sum (s := U) (g := fun _ => 2)
        (fun x hx => (count_neighbors_mono hV x).trans (hd x (hU hx)))
    have hleft := edge_bound (U := L) (V := R) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (by simpa only [hPL] using P.left_sum)
    have hright := edge_bound (U := R) (V := L) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (by simpa only [hPR] using P.right_sum)
    have hs := P.size_le
    rw [hPL,hPR] at hs
    exact ⟨⟨L,R,hdLR,hcover,hLi,hRi,by omega,by omega⟩⟩
  · have hR : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hL : L = X := by simpa [hR] using hcover
    have hsmall : L.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have hclosed : ({a} : Finset F.Vertex) = X := hX.closed_subset_eq
        (Finset.singleton_subset_iff.mpr (hL ▸ ha)) (Finset.singleton_nonempty a)
        (fun u hu v hv adj => (hLi u ((Finset.mem_singleton.mp hu).symm ▸ ha) v (hL.symm ▸ hv) adj).elim)
      exact (Finset.mem_singleton.mp (hclosed.symm ▸ (hL ▸ hb))).symm
    exact ⟨⟨L,R,hdLR,hcover,hLi,hRi,by simp [hR,hsmall],by simp [hR]⟩⟩

private theorem balanced_on (X : Finset F.Vertex) (hd : ∀ x ∈ X, (neighbors F X x).card ≤ 2)
    (f : F.Vertex → Fin 2) (hf : ProperFromLists F X (fun _ => Finset.univ) f) :
    Nonempty (BalancedShore F X) := by
  classical
  by_cases hn : X.Nonempty
  · obtain ⟨a,ha⟩ := hn
    let Y := piece F X a
    let Z := X \ Y
    have hYX : Y ⊆ X := piece_sub _ _
    have hZX : Z ⊆ X := Finset.sdiff_subset
    have hYZ : Disjoint Y Z := Finset.disjoint_sdiff
    have hno (x : F.Vertex) (hx : x ∈ Y) (y : F.Vertex) (hy : y ∈ Z) : ¬ F.graph.Adj x y :=
      fun e => (Finset.mem_sdiff.mp hy).2 (piece_closed hx (hZX hy) e)
    obtain ⟨P⟩ := balanced_on_connected (piece_connected ha)
      (fun x hx => (count_neighbors_mono hYX x).trans (hd x (hYX hx))) f (hf.mono hYX)
    obtain ⟨Q⟩ := balanced_on Z (fun x hx => (count_neighbors_mono hZX x).trans (hd x (hZX hx))) f (hf.mono hZX)
    have hU : Y ∪ Z = X := by rw [Finset.union_comm]; exact Finset.sdiff_union_of_subset hYX
    have hp : ∃ P' : BalancedShore F Y, P'.right.card ≤ P'.left.card :=
      if hp : P.right.card ≤ P.left.card then ⟨P,hp⟩ else ⟨P.swap,le_of_not_ge hp⟩
    have hq : ∃ Q' : BalancedShore F Z, Q'.left.card ≤ Q'.right.card :=
      if hq : Q.left.card ≤ Q.right.card then ⟨Q,hq⟩ else ⟨Q.swap,le_of_not_ge hq⟩
    obtain ⟨P',hP'⟩ := hp
    obtain ⟨Q',hQ'⟩ := hq
    rw [← hU]
    exact P'.union Q' hYZ hno hP' hQ'
  · have h : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    subst X
    exact ⟨⟨∅,∅,by simp,by simp,by simp [Independent],by simp [Independent],by simp,by simp⟩⟩
termination_by X.card
decreasing_by
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hZX,?_⟩)
  intro he
  change Z = X at he
  have haz : a ∈ Z := by rw [he]; exact ha
  exact (Finset.mem_sdiff.mp haz).2 (mem_piece_self ha)

theorem equitable_two_of_colorable {X : Finset F.Vertex} (hc : TwoColorableOn F X)
    (hd : ∀ x ∈ X, (neighbors F X x).card ≤ 2) : (F.induced X).Equitable 2 := by
  classical
  obtain ⟨f,hf⟩ := hc
  obtain ⟨P⟩ := balanced_on X hd f hf
  exact FiniteGraph.equitable_two_of_shores P.cover P.disjoint
    P.left_independent P.right_independent P.left_le P.right_le

/-- Vertices outside a prescribed two-colorable set can be restored at
degree at most one. -/
theorem twoColorable_of_low_outside (X Y : Finset F.Vertex) (hc : TwoColorableOn F Y)
    (hd : ∀ x ∈ X \ Y, (neighbors F X x).card < 2) : TwoColorableOn F X := by
  classical
  by_cases he : X ⊆ Y
  · obtain ⟨f,hf⟩ := hc
    exact ⟨f,hf.mono he⟩
  · obtain ⟨a,ha,han⟩ := Finset.not_subset.mp he
    have hsub := Finset.erase_subset a X
    obtain ⟨f,hf⟩ := twoColorable_of_low_outside (X.erase a) Y hc (fun x hx =>
      (count_neighbors_mono hsub x).trans_lt (hd x (Finset.mem_sdiff.mpr
        ⟨hsub (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩)))
    have hroom := (count_neighbors_mono hsub a).trans_lt (hd a (Finset.mem_sdiff.mpr ⟨ha,han⟩))
    exact Finset.insert_erase ha ▸ hf.insert_color (Finset.notMem_erase _ _)
      (by simpa only [Finset.card_univ,Fintype.card_fin] using hroom)
termination_by (X \ Y).card
decreasing_by
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.sdiff_subset_sdiff (Finset.erase_subset _ _) (Finset.Subset.refl _),?_⟩)
  intro he
  have hmem : a ∈ X \ Y := Finset.mem_sdiff.mpr ⟨ha,han⟩
  exact Finset.notMem_erase a X (Finset.mem_sdiff.mp (he.symm ▸ hmem)).1

end
end ChenLihWu.Certificate
