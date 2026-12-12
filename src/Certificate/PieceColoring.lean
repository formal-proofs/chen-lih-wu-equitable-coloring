module

public import Certificate.EqualExceptionPieces
public import Certificate.SparseHighEdgeColor
public import Certificate.BalanceTwoColors

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open SimpleGraph

private theorem color_neighbors_le_of_two_cliques {H : FiniteGraph} {p : ℕ}
    (g : H.graph.Coloring (Fin p)) (v : H.Vertex) (i : Fin p)
    (U V : Finset H.Vertex) (hU : Clique H U) (hV : Clique H V)
    (hcover : ∀ w, H.graph.Adj v w → w ∈ U ∪ V) :
    (neighbors H (fiber g i) v).card ≤ 2 := by
  classical
  let L := U.filter (fun w => g w = i)
  let R := V.filter (fun w => g w = i)
  have hL : L.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy => by
    obtain ⟨hx,hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hyi⟩ := Finset.mem_filter.mp hy
    by_contra h
    exact g.valid (hU x hx y hy h) (hxi.trans hyi.symm))
  have hR : R.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy => by
    obtain ⟨hx,hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hyi⟩ := Finset.mem_filter.mp hy
    by_contra h
    exact g.valid (hV x hx y hy h) (hxi.trans hyi.symm))
  have hsub : neighbors H (fiber g i) v ⊆ L ∪ R := by
    intro w hw
    have ⟨hc,ha⟩ := Finset.mem_filter.mp hw
    have he : g w = i := by simpa [fiber] using hc
    exact (Finset.mem_union.mp (hcover w ha)).elim
      (fun h => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,he⟩))
      (fun h => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,he⟩))
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)

namespace CliqueBicliquePieces

variable {F : FiniteGraph} {d : ℕ} {C : Finset F.Vertex} (P : CliqueBicliquePieces F d C)

include P in
theorem equitable (hd : 3 ≤ d) : (F.induced C).Equitable (2*d) := by
  classical
  let T := ↥P.pieces
  have hpair (v : C) : ∃ a b : T, a ≠ b ∧ ∀ u : T, v.val ∈ u.val ↔ u = a ∨ u = b := by
    obtain ⟨a,ha,b,hb,hab,hm⟩ := P.two v.val v.property
    refine ⟨⟨a,ha⟩,⟨b,hb⟩,fun h => hab (congrArg Subtype.val h),?_⟩
    intro u
    constructor
    · exact fun h => ((hm u.val u.property).mp h).imp Subtype.ext Subtype.ext
    · exact fun h => (hm u.val u.property).mpr (h.imp (congrArg Subtype.val) (congrArg Subtype.val))
  choose left right hne ht using hpair
  let e (v : C) : Sym2 T := s(left v,right v)
  have hm (v : C) (u : T) : u ∈ e v ↔ v.val ∈ u.val := by
    rw [ht,Sym2.mem_iff]
  have hinj : Function.Injective e := by
    intro v w h
    apply Subtype.ext
    have hl : left v ∈ e v := (Sym2.mem_iff).mpr (Or.inl rfl)
    have hr : right v ∈ e v := (Sym2.mem_iff).mpr (Or.inr rfl)
    exact P.intersect (left v).val (left v).property (right v).val (right v).property
      (fun h => hne v (Subtype.ext h)) v.val ((hm v _).mp hl) ((hm v _).mp hr)
      w.val ((hm w _).mp (h ▸ hl)) ((hm w _).mp (h ▸ hr))
  let E := Finset.univ.image e
  have hdiag (a : Sym2 T) (ha : a ∈ E) : ¬ a.IsDiag := by
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha
    simpa [e] using hne v
  have hdegree (u : T) : (EdgeColor.incident E u).card = u.val.card := by
    let U := Finset.univ.filter (fun v : C => v.val ∈ u.val)
    have he : EdgeColor.incident E u = U.image e := by
      ext a
      simp only [EdgeColor.mem_incident,Finset.mem_image,E]
      constructor
      · rintro ⟨⟨v,_,rfl⟩,hu⟩
        exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hm v u).mp hu⟩,rfl⟩
      · rintro ⟨v,hv,rfl⟩
        exact ⟨⟨v,Finset.mem_univ _,rfl⟩,(hm v u).mpr (Finset.mem_filter.mp hv).2⟩
    rw [he,Finset.card_image_of_injective _ hinj,← Finset.card_image_of_injective U Subtype.val_injective]
    congr 1
    ext v
    constructor
    · rintro hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hw).2
    · intro hv
      have hvC := P.sub u.val u.property hv
      exact Finset.mem_image.mpr ⟨⟨v,hvC⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
  have hD (u : T) : (EdgeColor.incident E u).card ≤ 2*d := by
    rw [hdegree]
    rcases P.sizes u.val u.property with h | h <;> omega
  have hL (u w : T) (h : s(u,w) ∈ E) :
      (EdgeColor.incident E u).card ≤ d+1 ∨ (EdgeColor.incident E w).card ≤ d+1 := by
    rw [hdegree,hdegree]
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp h
    have hu : u ∈ e v := hv.symm ▸ Sym2.mem_iff.mpr (Or.inl rfl)
    have hw : w ∈ e v := hv.symm ▸ Sym2.mem_iff.mpr (Or.inr rfl)
    have huw : u.val ≠ w.val := fun h' => hdiag _ h (by simp [Subtype.ext h'])
    exact (P.low u.val u.property w.val w.property huw
      ⟨v.val,Finset.mem_inter.mpr ⟨(hm v u).mp hu,(hm v w).mp hw⟩⟩).imp Eq.le Eq.le
  obtain ⟨f,hf⟩ := EdgeColor.exists_proper hd E hdiag hD hL
  let H : FiniteGraph := ⟨C,inferInstance,{
    Adj := fun u v => u ≠ v ∧ ∃ Q : T, u.val ∈ Q.val ∧ v.val ∈ Q.val
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.imp (fun _ h' => ⟨h'.2,h'.1⟩)⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }⟩
  have hf' : H.graph.Colorable (2*d) := by
    let g (v : C) : Fin (2*d) := f (e v)
    refine ⟨SimpleGraph.Coloring.mk g ?_⟩
    intro u v h he
    obtain ⟨huv,Q,hu,hv⟩ := h
    have hmem (v : C) (hv : v.val ∈ Q.val) : e v ∈ EdgeColor.incident E Q := EdgeColor.mem_incident.mpr
      ⟨Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩,(hm v Q).mpr hv⟩
    exact huv (hinj (hf Q (hmem u hu) (hmem v hv) he))
  have hdeg (g : H.graph.Coloring (Fin (2*d))) (v : H.Vertex) (i : Fin (2*d)) :
      (neighbors H (fiber g i) v).card ≤ 2 := by
    let A (Q : T) := (Finset.univ : Finset H.Vertex).filter (fun w => w.val ∈ Q.val)
    have hA (Q : T) : Clique H (A Q) := by
      intro x hx y hy hne
      exact ⟨hne,⟨Q,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2⟩⟩
    apply color_neighbors_le_of_two_cliques g v i (A (left v)) (A (right v))
      (hA (left v)) (hA (right v))
    intro w hw
    obtain ⟨_,Q,hvQ,hwQ⟩ := hw
    simp only [A,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases (ht v Q).mp hvQ with he | he
    · left
      rw [← he]
      exact hwQ
    · right
      rw [← he]
      exact hwQ
  obtain ⟨g,hg⟩ := equitable_of_two_color_degree hf' hdeg
  let f' : (F.induced C).graph.Coloring (Fin (2*d)) := SimpleGraph.Coloring.mk g (fun {u v} ha => by
    change F.graph.Adj u.val v.val at ha
    obtain ⟨Q,hQ,hu,hv⟩ := P.share u.val u.property v.val v.property ha
    exact g.valid (show H.graph.Adj u v from
      ⟨fun he => ha.ne (congrArg Subtype.val he),⟨⟨Q,hQ⟩,hu,hv⟩⟩))
  exact ⟨f',hg⟩

end CliqueBicliquePieces
end
end ChenLihWu.Certificate
