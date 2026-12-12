module

public import Certificate.SoloFiveFork

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

namespace FiniteGraph.FiveFork

variable {F : FiniteGraph} {f : F.graph.Coloring (Fin 5)}
variable {L P R : Finset F.Vertex}

theorem colors_card {T : Finset F.Vertex} (h : Clique F T) (hc : T.card = 2) : (T.image f).card = 2 := by
  rw [Finset.card_image_iff.mpr (fun x hx y hy e => Classical.byContradiction
    (fun hn => f.valid (h x hx y hy hn) e)),hc]

theorem images_disjoint_left (D : F.FiveFork L P R) : Disjoint (P.image f) (L.image f) := by
  apply Finset.disjoint_left.mpr
  intro i hi hi'
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨y,hy,h⟩ := Finset.mem_image.mp hi'
  exact f.valid (D.between_left hx hy) h.symm

theorem images_disjoint_right (D : F.FiveFork L P R) : Disjoint (P.image f) (R.image f) :=
  D.swap.images_disjoint_left

theorem cover_colors (D : F.FiveFork L P R) (G : F.SoloRegular f) :
    P.image f ∪ (L.image f ∪ R.image f) = Finset.univ := by
  apply Finset.Subset.antisymm (Finset.subset_univ _)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < P.card by rw [D.center_card]; decide)
  intro i _
  by_cases he : i = f x
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,hx,he.symm⟩)
  obtain ⟨y,hy,hiy⟩ := G.sees x i he
  have hy' : y ∈ neighbors F Finset.univ x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
  rw [D.neighbors_center G hx] at hy'
  rcases Finset.mem_union.mp hy' with hy' | hy'
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y,Finset.mem_of_mem_erase hy',hiy⟩)
  rcases Finset.mem_union.mp hy' with hy' | hy'
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y,hy',hiy⟩))
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,hy',hiy⟩))

theorem outer_colors_share_one (D : F.FiveFork L P R) (G : F.SoloRegular f) :
    (L.image f ∩ R.image f).card = 1 := by
  have h := Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
    ⟨D.images_disjoint_left (f := f),D.images_disjoint_right (f := f)⟩)
  rw [D.cover_colors G,Finset.card_univ,Fintype.card_fin,colors_card D.center_clique D.center_card] at h
  have h' := Finset.card_union_add_card_inter (L.image f) (R.image f)
  rw [colors_card D.left_is_clique D.left_card,colors_card D.right_is_clique D.right_card] at h'
  omega

theorem no_color_three_alternate (G : F.SoloRegular f) {A B C D E : Finset F.Vertex}
    (P : F.FiveFork A B C) (Q : F.FiveFork B C D) (R : F.FiveFork C D E) :
    Disjoint (A.image f ∩ C.image f) (C.image f ∩ E.image f) := by
  apply Finset.disjoint_left.mpr
  intro c hcA hcE
  obtain ⟨hcA,hcC⟩ := Finset.mem_inter.mp hcA
  have hcE := (Finset.mem_inter.mp hcE).2
  obtain ⟨a,ha,hac⟩ := Finset.exists_mem_ne (s := C.image f)
    (show 1 < (C.image f).card by rw [colors_card Q.center_clique Q.center_card]; decide) c
  have haA : a ∉ A.image f := fun h => hac (Finset.card_le_one.mp (P.outer_colors_share_one G).le _
    (Finset.mem_inter.mpr ⟨h,ha⟩) _ (Finset.mem_inter.mpr ⟨hcA,hcC⟩))
  have haE : a ∉ E.image f := fun h => hac (Finset.card_le_one.mp (R.outer_colors_share_one G).le _
    (Finset.mem_inter.mpr ⟨ha,h⟩) _ (Finset.mem_inter.mpr ⟨hcC,hcE⟩))
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < B.card by rw [Q.left_card]; decide)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < D.card by rw [Q.right_card]; decide)
  have sx : F.SoloArc f x v := by
    refine ⟨P.between_right hx hv,fun w hwa hw => ?_⟩
    have hxN : w ∈ neighbors F Finset.univ x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwa⟩
    rw [P.neighbors_center G hx] at hxN
    rcases Finset.mem_union.mp hxN with hn | h
    · exact (f.valid (P.between_right (Finset.mem_of_mem_erase hn) hv) hw).elim
    rcases Finset.mem_union.mp h with h | h
    · exact (haA (Finset.mem_image.mpr ⟨w,h,hw⟩)).elim
    · by_contra hn
      exact f.valid (Q.center_clique _ h _ hv hn) hw
  have sy : F.SoloArc f y v := by
    refine ⟨R.between_left hy hv,fun w hwa hw => ?_⟩
    have hyN : w ∈ neighbors F Finset.univ y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwa⟩
    rw [R.neighbors_center G hy] at hyN
    rcases Finset.mem_union.mp hyN with hn | h
    · exact (f.valid (R.between_left (Finset.mem_of_mem_erase hn) hv) hw).elim
    rcases Finset.mem_union.mp h with h | h
    · by_contra hn
      exact f.valid (Q.center_clique _ h _ hv hn) hw
    · exact (haE (Finset.mem_image.mpr ⟨w,h,hw⟩)).elim
  exact Q.misses x hx y hy (G.in_clique v _ (mem_soloIn.mpr sx) _ (mem_soloIn.mpr sy)
    (fun h => Finset.disjoint_left.mp Q.left_right (h ▸ hx) hy))

end FiniteGraph.FiveFork
end
end ChenLihWu.Certificate
