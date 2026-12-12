module

public import Certificate.ArcSide
public import Certificate.FamilyRecolor

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace FiniteGraph

def outsideComponent (H : FiniteGraph) (C : H.graph.ConnectedComponent) : Finset H.Vertex :=
  Finset.univ.filter (fun v => v ∉ C.supp)

/-- Deleting a component of an induced graph leaves the original vertices outside its support. -/
def outsideComponentIso (F : FiniteGraph) {J W : Finset F.Vertex}
    (C : (F.induced J).graph.ConnectedComponent)
    (hC : ∀ v : J, v ∈ C.supp ↔ v.val ∈ W) :
    ((F.induced J).induced ((F.induced J).outsideComponent C)).graph ≃g (F.induced (J \ W)).graph := by
  apply F.inducedInducedIso Finset.sdiff_subset
  intro v
  have outside (H : FiniteGraph) (D : H.graph.ConnectedComponent) (x : H.Vertex) :
      x ∈ H.outsideComponent D ↔ x ∉ D.supp := by simp [outsideComponent]
  exact (outside _ C v).trans ((not_congr (hC v)).trans
    (Finset.mem_sdiff.trans (and_iff_right v.property)).symm)

/-- Removing two vertices per color from a side of order `p * s` leaves
`s - 2` vertices in every class of an equitable coloring. -/
theorem fiber_card_outsideComponent (F : FiniteGraph) {J W : Finset F.Vertex} {p s : ℕ}
    (C : (F.induced J).graph.ConnectedComponent) (hC : ∀ v : J, v ∈ C.supp ↔ v.val ∈ W)
    (hW : W ⊆ J) (hWcard : W.card = p * 2) (hJ : J.card = p * s)
    (f : ((F.induced J).induced ((F.induced J).outsideComponent C)).graph.Coloring (Fin p))
    (hf : IsEquitableColoring f) (d : Fin p) : (fiber f d).card = s - 2 := by
  apply equal_classes_of_divisible f hf _ d
  calc
    _ = Fintype.card ↥(J \ W) := Fintype.card_congr (F.outsideComponentIso C hC).toEquiv
    _ = p * (s - 2) := by
      rw [Fintype.card_coe, Finset.card_sdiff_of_subset hW, hJ, hWcard, Nat.mul_sub_left_distrib]

/-- The rigid-remainder conclusion of Kierstead–Kostochka, Corollary 25.
The isomorphism retains the actual component. -/
def RigidOddComponent (H : FiniteGraph) (p : ℕ) : Prop :=
  Odd p ∧ ∃ C : H.graph.ConnectedComponent, IsCompleteBipartiteGraph p C.toSimpleGraph ∧
    ∀ f : (H.induced (H.outsideComponent C)).graph.Coloring (Fin p),
      IsEquitableColoring f

/-- A complete bipartite component saturates all its vertices in any larger
induced side with the same degree cap. Its shores are sets of original vertices. -/
theorem saturated_biclique_shores (F : FiniteGraph) {J X : Finset F.Vertex} {p : ℕ}
    (hsub : J ⊆ X) (hd : ∀ v ∈ X, (neighbors F X v).card ≤ p)
    (C : (F.induced J).graph.ConnectedComponent)
    (hK : IsCompleteBipartiteGraph p C.toSimpleGraph) :
    ∃ L R : Finset F.Vertex, L ⊆ J ∧ R ⊆ J ∧ Disjoint L R ∧
      L.card = p ∧ R.card = p ∧
      (∀ v ∈ L, neighbors F X v = R) ∧ (∀ v ∈ R, neighbors F X v = L) ∧
      (∀ v : (F.induced J).Vertex, v ∈ C.supp ↔ v.val ∈ L ∪ R) := by
  classical
  obtain ⟨e⟩ := hK
  let f (i : Fin p ⊕ Fin p) : F.Vertex := (e.symm i).val.val
  have hf : Function.Injective f := fun _ _ h =>
    e.symm.injective (Subtype.ext (Subtype.ext h))
  let L : Finset F.Vertex := Finset.univ.image (fun i => f (.inl i))
  let R : Finset F.Vertex := Finset.univ.image (fun i => f (.inr i))
  have hLc : L.card = p := by
    have hi : Function.Injective (fun i : Fin p => f (.inl i)) :=
      fun _ _ h => Sum.inl_injective (hf h)
    change ((Finset.univ : Finset (Fin p)).image (fun i => f (.inl i))).card = _
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]
  have hRc : R.card = p := by
    have hi : Function.Injective (fun i : Fin p => f (.inr i)) :=
      fun _ _ h => Sum.inr_injective (hf h)
    change ((Finset.univ : Finset (Fin p)).image (fun i => f (.inr i))).card = _
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]
  have hL : L ⊆ J := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (e.symm (Sum.inl i)).val.property
  have hR : R ⊆ J := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (e.symm (Sum.inr i)).val.property
  have hdis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro v hvL hvR
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hvL
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hvR
    have h : (Sum.inr j : Fin p ⊕ Fin p) = Sum.inl i := hf he
    cases h
  have hcross (x : F.Vertex) (hx : x ∈ L) (y : F.Vertex) (hy : y ∈ R) :
      F.graph.Adj x y := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact e.symm.toHom.map_rel (by simp)
  have hside (v : F.Vertex) (hv : v ∈ J) : v ∈ X := hsub hv
  have hLN (v : F.Vertex) (hv : v ∈ L) : neighbors F X v = R :=
    (Finset.eq_of_subset_of_card_le
      (fun w hw => Finset.mem_filter.mpr ⟨hside w (hR hw),hcross v hv w hw⟩)
      (by rw [hRc]; exact hd v (hside v (hL hv)))).symm
  have hRN (v : F.Vertex) (hv : v ∈ R) : neighbors F X v = L :=
    (Finset.eq_of_subset_of_card_le
      (fun w hw => Finset.mem_filter.mpr ⟨hside w (hL hw),(hcross w hw v hv).symm⟩)
      (by rw [hLc]; exact hd v (hside v (hR hv)))).symm
  have hmem (v : (F.induced J).Vertex) : v ∈ C.supp ↔ v.val ∈ L ∪ R := by
    constructor
    · intro hv
      let u : C := ⟨v,hv⟩
      have he : f (e u) = v.val := congrArg (fun z : C => z.val.val) (e.symm_apply_apply u)
      rcases hh : e u with i | i
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hh ▸ he⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hh ▸ he⟩)
    · intro hv
      rcases Finset.mem_union.mp hv with hl | hr
      · obtain ⟨i,_,he⟩ := Finset.mem_image.mp hl
        exact (Subtype.ext he : (e.symm (.inl i)).val = v) ▸ (e.symm (.inl i)).property
      · obtain ⟨i,_,he⟩ := Finset.mem_image.mp hr
        exact (Subtype.ext he : (e.symm (.inr i)).val = v) ▸ (e.symm (.inr i)).property
  exact ⟨L,R,hL,hR,hdis,hLc,hRc,hLN,hRN,hmem⟩

end FiniteGraph

/-- A shore with one singleton class and pairs in all other classes has
one fewer vertex than twice its number of colors. -/
theorem Almost.card_of_singleton_and_pairs {F : FiniteGraph} {k s : ℕ} (φ : Almost F k s)
    {U : Finset (Fin k)} {t : Fin k} (ht : t ∈ U) {X : Finset F.Vertex}
    (hX : ∀ v ∈ X, ∃ c ∈ U, v ∈ φ.cls c)
    (hcount : ∀ c ∈ U, (φ.cls c ∩ X).card = if c = t then 1 else 2) :
    X.card + 1 = 2 * U.card := by
  have hpairs : (∑ c ∈ U.erase t, (φ.cls c ∩ X).card) = (U.erase t).card * 2 :=
    Finset.sum_const_nat fun c hc =>
      (hcount c (Finset.mem_of_mem_erase hc)).trans (ite_eq_right (Finset.mem_erase.mp hc).1)
  have hs := Finset.sum_erase_add U (fun c => (φ.cls c ∩ X).card) ht
  rw [hpairs,hcount t ht,ite_eq_left rfl,Finset.card_erase_of_mem ht,← φ.card_eq_sum_class_counts U hX] at hs
  have := Finset.card_pos.mpr ⟨_,ht⟩
  omega

namespace State

variable {F : FiniteGraph} {k s : ℕ}

/-- If all but one class meet a saturated biclique twice and the remaining
class meets it once, its two shores are the accessible and residual vertices. -/
theorem split_saturated_shores (hm : Minimal k s F) (S : State F k s)
    {U : Finset (Fin k)} (hU : U ⊆ S.φ.accessible) {t : Fin k} (htU : t ∈ U)
    (L R : Finset F.Vertex) (hL : L ⊆ S.φ.closedSide U) (hR : R ⊆ S.φ.closedSide U)
    (hdis : Disjoint L R) (hLc : L.card = S.φ.b + U.card) (hRc : R.card = S.φ.b + U.card)
    (hLN : ∀ v ∈ L, neighbors F (S.φ.closedSide U) v = R)
    (hRN : ∀ v ∈ R, neighbors F (S.φ.closedSide U) v = L)
    (hcount : ∀ c ∈ U, (S.φ.cls c ∩ (L ∪ R)).card = if c = t then 1 else 2) :
    let W := L ∪ R
    let X := W \ S.φ.B
    let Q := W ∩ S.φ.B
    U.card = S.φ.b + 1 ∧ X.card = 2 * S.φ.b + 1 ∧ Q.card = 2 * S.φ.b + 1 ∧
      (∀ v ∈ X, neighbors F (S.φ.closedSide U) v = Q) ∧
      (∀ v ∈ Q, neighbors F (S.φ.closedSide U) v = X) ∧
      (∀ c ∈ U, (S.φ.cls c ∩ X).card = if c = t then 1 else 2) := by
  classical
  let W := L ∪ R
  let X := W \ S.φ.B
  let Q := W ∩ S.φ.B
  have hWsub : W ⊆ S.φ.closedSide U := Finset.union_subset hL hR
  have hclass (c : Fin k) (hc : c ∈ U) : S.φ.cls c ⊆ S.φ.closedSide U :=
    fun v hv => Finset.mem_union_right _ ((S.φ.mem_verticesOfColors U v).mpr ⟨c,hc,hv⟩)
  have hlabels (v : F.Vertex) (hv : v ∈ X) : ∃ c ∈ U, v ∈ S.φ.cls c := by
    obtain ⟨hvW,hvB⟩ := Finset.mem_sdiff.mp hv
    exact (S.φ.mem_verticesOfColors U v).mp ((Finset.mem_union.mp (hWsub hvW)).resolve_left hvB)
  have hcount' (c : Fin k) (hc : c ∈ U) :
      (S.φ.cls c ∩ X).card = if c = t then 1 else 2 := by
    have he : S.φ.cls c ∩ X = S.φ.cls c ∩ W := by
      ext v
      simp only [X,Finset.mem_inter,Finset.mem_sdiff]
      constructor
      · exact fun hv => ⟨hv.1,hv.2.1⟩
      · exact fun hv => ⟨hv.1,hv.2,fun h =>
          (Finset.mem_sdiff.mp h).2 (S.φ.cls_sub_A _ (hU hc) hv.1)⟩
    rw [he]
    exact hcount c hc
  have hXcount := S.φ.card_of_singleton_and_pairs htU hlabels hcount'
  have hWcount : W.card = 2 * (S.φ.b + U.card) := by
    rw [Finset.card_union_of_disjoint hdis,hLc,hRc]
    omega
  have hQcount : Q.card = 2 * S.φ.b + 1 := by
    have hs : X.card + Q.card = W.card := Finset.card_sdiff_add_card_inter W S.φ.B
    rw [hWcount] at hs
    omega
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp (show (S.φ.cls t ∩ W).card = 1 by
    rw [hcount _ htU,ite_eq_left rfl])
  have hwW := (Finset.mem_inter.mp (hw.symm ▸ Finset.mem_singleton_self w)).2
  let A := if w ∈ L then L else R
  let B := if w ∈ L then R else L
  have hdata : w ∈ A ∧ A ∪ B = W ∧ Disjoint A B ∧
      (∀ v ∈ A, neighbors F (S.φ.closedSide U) v = B) ∧ (∀ v ∈ B, neighbors F (S.φ.closedSide U) v = A) := by
    by_cases hwL : w ∈ L
    · simp only [A,B,ite_eq_left hwL]
      exact ⟨hwL,rfl,hdis,hLN,hRN⟩
    · have hwR := (Finset.mem_union.mp hwW).resolve_left hwL
      simp only [A,B,ite_eq_right hwL]
      exact ⟨hwR,Finset.union_comm R L,hdis.symm,hRN,hLN⟩
  obtain ⟨hwA,hAB,hABdis,hAN,hBN⟩ := hdata
  have hQS : Q ⊆ B := by
    intro y hy
    have hyB := (Finset.mem_inter.mp hy).2
    obtain ⟨z,hzt,ha⟩ := S.φ.residual_sees hm y hyB t (hU htU)
    have hzN : z ∈ neighbors F (S.φ.closedSide U) y := Finset.mem_filter.mpr
      ⟨hclass t htU hzt,ha⟩
    have hy' : y ∈ A ∪ B := hAB.symm ▸ (Finset.mem_inter.mp hy).1
    rcases Finset.mem_union.mp hy' with hyA | hyB'
    · have hzB : z ∈ B := hAN y hyA ▸ hzN
      have hzW : z ∈ W := hAB ▸ Finset.mem_union_right _ hzB
      have he := Finset.mem_singleton.mp (hw ▸ Finset.mem_inter.mpr ⟨hzt,hzW⟩)
      exact (Finset.disjoint_left.mp hABdis hwA (he ▸ hzB)).elim
    · exact hyB'
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
  have hXS : X ⊆ A := by
    intro v hv
    have hv' := Finset.mem_sdiff.mp hv
    obtain ⟨c,hc,hvc⟩ := hlabels v hv
    have hyB := (Finset.mem_inter.mp hy).2
    obtain ⟨z,hzc,hayz⟩ := S.φ.residual_sees hm y hyB c (hU hc)
    have hzN : z ∈ neighbors F (S.φ.closedSide U) y := Finset.mem_filter.mpr ⟨hclass c hc hzc,hayz⟩
    have hzA : z ∈ A := hBN y (hQS hy) ▸ hzN
    rcases Finset.mem_union.mp (hAB.symm ▸ hv'.1) with hvA | hvB
    · exact hvA
    · have ha : z ∈ neighbors F (S.φ.closedSide U) v := (hBN v hvB).symm ▸ hzA
      exact (S.φ.cls_independent c v hvc z hzc (Finset.mem_filter.mp ha).2).elim
  have hXeq : X = A := by
    apply Finset.Subset.antisymm hXS
    intro v hv
    have hvW : v ∈ W := hAB ▸ Finset.mem_union_left _ hv
    apply Finset.mem_sdiff.mpr
    refine ⟨hvW,fun hvB => ?_⟩
    exact Finset.disjoint_left.mp hABdis hv (hQS (Finset.mem_inter.mpr ⟨hvW,hvB⟩))
  have hQeq : Q = B := by
    apply Finset.Subset.antisymm hQS
    intro v hv
    have hvW : v ∈ W := hAB ▸ Finset.mem_union_right _ hv
    apply Finset.mem_inter.mpr
    refine ⟨hvW,?_⟩
    by_contra hn
    exact Finset.disjoint_left.mp hABdis (hXS (Finset.mem_sdiff.mpr ⟨hvW,hn⟩)) hv
  have hXcard : X.card = 2 * S.φ.b + 1 := by
    rw [hXeq]
    have he : A.card = B.card := by by_cases h : w ∈ L <;> simp [A,B,h,hLc,hRc]
    rw [he,← hQeq,hQcount]
  refine ⟨by omega,hXcard,hQcount,?_,?_,hcount'⟩
  · intro v hv
    exact (hAN v (hXS hv)).trans hQeq.symm
  · intro v hv
    exact (hBN v (hQS hv)).trans hXeq.symm

end State

namespace State.ArcSide

variable {F : FiniteGraph} {k s : ℕ} {S : State F k s} (D : S.ArcSide)

/-- The Corollary 5.2 configuration with its distinguished class still
full and its witness into the small class carried by `D`. -/
structure Biclique where
  selected : Finset F.Vertex
  residual : Finset F.Vertex
  selected_sub : selected ⊆ D.punctured \ S.φ.B
  residual_sub : residual ⊆ S.φ.B
  selected_card : selected.card = 2 * S.φ.b + 1
  residual_card : residual.card = 2 * S.φ.b + 1
  selected_neighbors : ∀ x ∈ selected, neighbors F D.side x = residual
  residual_neighbors : ∀ y ∈ residual, neighbors F D.side y = selected
  counts : ∀ c ∈ D.labels,
    (S.φ.cls c ∩ selected).card = if c = D.source then 1 else 2
  balanced_remainder : (F.induced (S.φ.B \ residual)).Equitable S.φ.b

private theorem rigid_component_counts (hm : Minimal k s F)
    (C : D.graph.graph.ConnectedComponent)
    (hrigid : ∀ f : (D.graph.induced (D.graph.outsideComponent C)).graph.Coloring (Fin D.palette),
      ∀ d, (fiber f d).card = s-2)
    (W : Finset F.Vertex) (hW : W ⊆ D.punctured)
    (hmem : ∀ v : D.graph.Vertex, v ∈ C.supp ↔ v.val ∈ W)
    (hs : 2 ≤ s) :
    ∀ c ∈ D.labels, (S.φ.cls c ∩ W).card = if c = D.source then 1 else 2 := by
  classical
  obtain ⟨g,i,hg⟩ := D.coloring hm
  let R := D.graph.outsideComponent C
  let f : (D.graph.induced R).graph.Coloring (Fin D.palette) :=
    g.comp ⟨fun v => v.val, fun ha => ha⟩
  intro c hc
  let T := (S.φ.cls c).erase D.witness
  let d : D.labels := ⟨c,hc⟩
  have hrest : (T \ W).card = s-2 := by
    have hf (v : {v // v ∈ R}) : f v = i d ↔ v.val.val ∈ S.φ.cls c :=
      hg d v.val
    let e : {v // f v = i d} ≃ {v // v ∈ T \ W} := {
      toFun v := by
        have hvT : v.val.val.val ∈ T := Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp v.val.val.property).1,(hf v.val).mp v.property⟩
        have hvC : v.val.val ∉ C.supp := (Finset.mem_filter.mp v.val.property).2
        exact ⟨v.val.val.val,Finset.mem_sdiff.mpr ⟨hvT,fun h => hvC ((hmem _).mpr h)⟩⟩
      invFun v := by
        have hvT := (Finset.mem_sdiff.mp v.property).1
        have hvW := (Finset.mem_sdiff.mp v.property).2
        have hvJ : v.val ∈ D.punctured := Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hvT).1,D.cls_sub_side hc (Finset.mem_of_mem_erase hvT)⟩
        let u : D.graph.Vertex := ⟨v.val,hvJ⟩
        have huR : u ∈ R := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,fun hu => hvW ((hmem u).mp hu)⟩
        exact ⟨⟨u,huR⟩,(hf ⟨u,huR⟩).mpr (Finset.mem_of_mem_erase hvT)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    have hcard := hrigid f (i d)
    rw [fiber_card,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe] at hcard
    exact hcard
  have he : T ∩ W = S.φ.cls c ∩ W := by
    ext v
    simp only [T,Finset.mem_erase,Finset.mem_inter]
    constructor
    · exact fun hv => ⟨hv.1.2,hv.2⟩
    · exact fun hv => ⟨⟨(Finset.mem_erase.mp (hW hv.2)).1,hv.1⟩,hv.2⟩
  have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : T ∩ W ⊆ T)
  rw [show T \ (T ∩ W) = T \ W by ext v; simp,hrest,he] at hsplit
  have hfull : (S.φ.cls c).card = s := by
    have hn : c ≠ S.φ.small := fun h => D.full (h ▸ hc)
    simpa [Almost.cls,hn] using S.φ.sizes c
  by_cases h : c = D.source
  · subst c
    have hT : T.card = s-1 := by
      change ((S.φ.cls D.source).erase D.witness).card = _
      rw [Finset.card_erase_of_mem D.witness_mem,hfull]
    rw [hT] at hsplit
    rw [ite_eq_left rfl]
    omega
  · have hn : D.witness ∉ S.φ.cls c :=
      fun hw => h (S.φ.classes_eq_of_mem hw D.witness_mem)
    have hT : T.card = s := by
      change ((S.φ.cls c).erase D.witness).card = _
      rw [Finset.erase_eq_of_notMem hn,hfull]
    rw [hT] at hsplit
    rw [ite_eq_right h]
    omega

private theorem split_arc_shores (hm : Minimal k s F)
    (L R : Finset F.Vertex) (hL : L ⊆ D.punctured) (hR : R ⊆ D.punctured)
    (hdis : Disjoint L R) (hLc : L.card = D.palette) (hRc : R.card = D.palette)
    (hLN : ∀ v ∈ L, neighbors F D.side v = R)
    (hRN : ∀ v ∈ R, neighbors F D.side v = L)
    (hcount : ∀ c ∈ D.labels,
      (S.φ.cls c ∩ (L ∪ R)).card = if c = D.source then 1 else 2) :
    Nonempty D.Biclique := by
  obtain ⟨_,hX,hQ,hXN,hQN,hcounts⟩ :=
    S.split_saturated_shores hm D.accessible D.source_mem L R
      (hL.trans (Finset.erase_subset _ _)) (hR.trans (Finset.erase_subset _ _))
      hdis hLc hRc hLN hRN hcount
  let X := (L ∪ R) \ S.φ.B
  let Q := (L ∪ R) ∩ S.φ.B
  have hsub : X ⊆ D.punctured \ S.φ.B :=
    Finset.sdiff_subset_sdiff (Finset.union_subset hL hR) (Finset.Subset.refl _)
  have hbalance : (F.induced (S.φ.B \ Q)).Equitable S.φ.b :=
    S.equitable_of_subset_residual hm Finset.sdiff_subset
  exact ⟨⟨X,Q,hsub,Finset.inter_subset_right,hX,hQ,hXN,hQN,hcounts,hbalance⟩⟩

/-- Saturation in the graph before deletion, together with rigidity after
deletion, identifies the actual two shores required by Corollary 5.2. -/
theorem biclique_of_rigid (hm : Minimal k s F)
    (hd : ∀ v ∈ D.side, (neighbors F D.side v).card ≤ D.palette)
    (h : D.graph.RigidOddComponent D.palette) : Nonempty D.Biclique := by
  classical
  obtain ⟨_,C,hK,hrigid⟩ := h
  obtain ⟨L,R,hL,hR,hdis,hLc,hRc,hLN,hRN,hmem⟩ :=
    F.saturated_biclique_shores (Finset.erase_subset _ _) hd C hK
  have hWcard : (L ∪ R).card = D.palette * 2 := by
    rw [Finset.card_union_of_disjoint hdis,hLc,hRc,Nat.mul_two]
  have hWsub : L ∪ R ⊆ D.punctured := Finset.union_subset hL hR
  have ho : D.punctured.card = D.palette * s := by
    have hu := D.order hm
    change Fintype.card {v // v ∈ D.punctured} = _ at hu
    rwa [Fintype.card_coe] at hu
  have hs : 2 ≤ s := by
    have hc := Finset.card_le_card hWsub
    rw [hWcard,ho] at hc
    exact Nat.le_of_mul_le_mul_left hc (by have := D.palette_ge; omega)
  have hcounts (g : (D.graph.induced (D.graph.outsideComponent C)).graph.Coloring (Fin D.palette))
      (d : Fin D.palette) := F.fiber_card_outsideComponent C hmem hWsub hWcard ho g (hrigid g) d
  exact D.split_arc_shores hm L R hL hR hdis hLc hRc hLN hRN
    (D.rigid_component_counts hm C hcounts _ hWsub hmem hs)

/-- Lemma 5.3's arc case follows from the lower-palette rigid remainder
theorem and the parity repair of the derived biclique. -/
theorem degree_obstruction_of_repairs (hm : Minimal k s F)
    (hclassify : ∀ (H : FiniteGraph) (p : ℕ), 3 ≤ p → FiniteGraph.PaletteConjecture p →
      maximumDegree H.graph ≤ p → H.graph.Colorable p → ¬ H.Equitable p → H.RigidOddComponent p)
    (hrepair : ∀ A : S.ArcSide, A.Biclique → F.Equitable k) :
    S.φ.DegreeObstruction := by
  classical
  intro U hU hsmall hArc
  obtain ⟨t,ht,_,w,hw,hmiss⟩ := hArc
  let A : S.ArcSide := ⟨U,hU.subset,hsmall,t,ht,w,hw,hmiss⟩
  by_contra! hd
  change ∀ v ∈ A.side, (neighbors F A.side v).card ≤ A.palette at hd
  have hp := A.palette_ge_three hm hd
  obtain ⟨f,_,_⟩ := A.coloring hm
  have hrigid := hclassify A.graph A.palette hp
    (FiniteGraph.smaller_palette_conjecture hm hp A.palette_lt)
    (A.degree_bound hd) ⟨f⟩ (A.not_equitable hm)
  obtain ⟨W⟩ := A.biclique_of_rigid hm hd hrigid
  exact hm.bad (hrepair A W)

end State.ArcSide

end
end ChenLihWu.Certificate
