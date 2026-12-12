module

public import Certificate.SoloFiveColors

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace FiniteGraph

variable {F : FiniteGraph} {s : ℕ} {f : F.graph.Coloring (Fin 5)}

/-- The five pairs of the saturated five-color core. -/
structure FiveRing (F : FiniteGraph) where
  pair : Fin 5 → Finset F.Vertex
  fork (i : Fin 5) : F.FiveFork (pair (i - 1)) (pair i) (pair (i + 1))
  disjoint : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint pair

namespace FiveFork

variable {L P R : Finset F.Vertex}

private theorem solo_to_right (D : F.FiveFork L P R) (G : F.SoloRegular f)
    {g : F.graph.Coloring (Fin 5)} {u v : F.Vertex} (hu : u ∈ P) (hv : v ∈ R)
    (hmiss : ∀ w ∈ L, g w ≠ g v) : F.SoloArc g u v := by
  refine ⟨D.between_right hu hv,fun w hwa hw => ?_⟩
  have hn : w ∈ neighbors F Finset.univ u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwa⟩
  rw [D.neighbors_center G hu] at hn
  rcases Finset.mem_union.mp hn with ht | hh
  · exact (g.valid (D.between_right (Finset.mem_of_mem_erase ht) hv) hw).elim
  rcases Finset.mem_union.mp hh with hL | hR
  · exact (hmiss w hL hw).elim
  · by_contra hne
    exact g.valid (D.right_is_clique _ hR _ hv hne) hw

private theorem eq_pair {T : Finset (Fin 5)} (hT : T.card = 2) {a b : Fin 5}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) : T = {a,b} :=
  (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩)
    (by simp [hab,hT])).symm

private theorem mem_other {A B C : Finset (Fin 5)} (hU : A ∪ (B ∪ C) = Finset.univ)
    {a : Fin 5} (ha : a ∉ A) (hb : a ∉ B) : a ∈ C :=
  (Finset.mem_union.mp ((Finset.mem_union.mp (hU.symm ▸ Finset.mem_univ a)).resolve_left ha)).resolve_left hb

/-- A vertex swap fixes the coloring on a part disjoint from both swapped parts. -/
private theorem swap_fixed_on {g : F.graph.Coloring (Fin 5)} {x y : F.Vertex} {A B Z : Finset F.Vertex}
    (hg : ∀ v, g v = f (Equiv.swap x y v)) (hx : x ∈ A) (hy : y ∈ B)
    (hA : Disjoint A Z) (hB : Disjoint B Z) : Set.EqOn g f Z := by
  intro u hu
  have hux : u ≠ x := fun h => Finset.disjoint_left.mp hA (h.symm ▸ hx) hu
  have huy : u ≠ y := fun h => Finset.disjoint_left.mp hB (h.symm ▸ hy) hu
  rw [hg, Equiv.swap_apply_of_ne_of_ne hux huy]

set_option maxHeartbeats 2500000 in
theorem ring (D : F.FiveFork L P R) (H : F.UniformNoNear 5 s)
    (hd : maximumDegree F.graph ≤ 5) (hf : ∀ i, colorClassSize f i = s) (G : F.SoloRegular f) :
    Nonempty F.FiveRing := by
  classical
  let Pm := L
  let P₀ := P
  let P₁ := R
  have D₀ : F.FiveFork Pm P₀ P₁ := D
  obtain ⟨P₂,D₁⟩ := D₀.extend_right H hd hf G
  obtain ⟨P₃,D₂⟩ := D₁.extend_right H hd hf G
  obtain ⟨P₄,D₃⟩ := D₂.extend_right H hd hf G
  obtain ⟨P₅,D₄⟩ := D₃.extend_right H hd hf G
  obtain ⟨P₆,D₅⟩ := D₄.extend_right H hd hf G
  let I₀ := P₀.image f
  let I₁ := P₁.image f
  let I₂ := P₂.image f
  let I₃ := P₃.image f
  let I₄ := P₄.image f
  let I₅ := P₅.image f
  let Im := Pm.image f
  have h₀ : I₀.card = 2 := colors_card D₀.center_clique D₀.center_card
  have h₁ : I₁.card = 2 := colors_card D₁.center_clique D₁.center_card
  have h₂ : I₂.card = 2 := colors_card D₂.center_clique D₂.center_card
  have h₃ : I₃.card = 2 := colors_card D₃.center_clique D₃.center_card
  have h₄ : I₄.card = 2 := colors_card D₄.center_clique D₄.center_card
  have h₅ : I₅.card = 2 := colors_card D₅.center_clique D₅.center_card
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (I₀ ∩ I₂).card by
    rw [D₁.outer_colors_share_one G]; decide)
  obtain ⟨ha₀,ha₂⟩ := Finset.mem_inter.mp ha
  obtain ⟨b,hb₀,hba⟩ := Finset.exists_mem_ne (s := I₀) (by rw [h₀]; decide) a
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < (I₁ ∩ I₃).card by
    rw [D₂.outer_colors_share_one G]; decide)
  obtain ⟨hc₁,hc₃⟩ := Finset.mem_inter.mp hc
  obtain ⟨d,hd₁,hdc⟩ := Finset.exists_mem_ne (s := I₁) (by rw [h₁]; decide) c
  have h01 : Disjoint I₀ I₁ := D₀.images_disjoint_right
  have hb₂ : b ∉ I₂ := fun h => hba (Finset.card_le_one.mp (D₁.outer_colors_share_one G).le _
    (Finset.mem_inter.mpr ⟨hb₀,h⟩) _ (Finset.mem_inter.mpr ⟨ha₀,ha₂⟩))
  have hb₁ : b ∉ I₁ := fun h => Finset.disjoint_left.mp h01 hb₀ h
  have hb₃ : b ∈ I₃ := mem_other (D₂.cover_colors G) hb₂ hb₁
  have hd₃ : d ∉ I₃ := fun h => hdc (Finset.card_le_one.mp (D₂.outer_colors_share_one G).le _
    (Finset.mem_inter.mpr ⟨hd₁,h⟩) _ (Finset.mem_inter.mpr ⟨hc₁,hc₃⟩))
  have h12 : Disjoint I₁ I₂ := D₁.images_disjoint_right
  have hd₂ : d ∉ I₂ := fun h => Finset.disjoint_left.mp h12 hd₁ h
  have hd₄ : d ∈ I₄ := mem_other (D₃.cover_colors G) hd₃ hd₂
  have hI₀ := eq_pair h₀ ha₀ hb₀ hba.symm
  have hI₁ := eq_pair h₁ hc₁ hd₁ hdc.symm
  have hbc : b ≠ c := fun h => hb₁ (h.symm ▸ hc₁)
  have hI₃ := eq_pair h₃ hb₃ hc₃ hbc
  have hab : a ≠ b := hba.symm
  have hac : a ≠ c := fun h => Finset.disjoint_left.mp h01 ha₀ (h.symm ▸ hc₁)
  have had : a ≠ d := fun h => Finset.disjoint_left.mp h01 ha₀ (h.symm ▸ hd₁)
  have hbd : b ≠ d := fun h => hb₁ (h.symm ▸ hd₁)
  let S := Finset.univ \ (I₀ ∪ I₁)
  have hS : S.card = 1 := by
    dsimp [S]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_union_of_disjoint h01,h₀,h₁]
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < S.card by rw [hS]; decide)
  have he₀ : e ∉ I₀ := fun h => (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left _ h)
  have he₁ : e ∉ I₁ := fun h => (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ h)
  have he₂ : e ∈ I₂ := mem_other (D₁.cover_colors G) he₁ he₀
  have hae : a ≠ e := fun h => he₀ (h ▸ ha₀)
  have hbe : b ≠ e := fun h => he₀ (h ▸ hb₀)
  have hce : c ≠ e := fun h => he₁ (h ▸ hc₁)
  have hde : d ≠ e := fun h => he₁ (h ▸ hd₁)
  have hcd : c ≠ d := hdc.symm
  have hI₂ := eq_pair h₂ he₂ ha₂ hae.symm
  have ha₄ : a ∉ I₄ := fun h => Finset.disjoint_left.mp
    (no_color_three_alternate G D₁ D₂ D₃) (Finset.mem_inter.mpr ⟨ha₀,ha₂⟩) (Finset.mem_inter.mpr ⟨ha₂,h⟩)
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < (I₂ ∩ I₄).card by
    rw [D₃.outer_colors_share_one G]; decide)
  have hte : t = e := by
    have hh : t ∈ I₂ := (Finset.mem_inter.mp ht).1
    rw [hI₂,Finset.mem_insert,Finset.mem_singleton] at hh
    exact hh.resolve_right (fun h => ha₄ (h ▸ (Finset.mem_inter.mp ht).2))
  have he₄ : e ∈ I₄ := hte ▸ (Finset.mem_inter.mp ht).2
  have hI₄ := eq_pair h₄ hd₄ he₄ hde
  have ha₃ : a ∉ I₃ := by rw [hI₃]; simp [hab,hac]
  have ha₅ : a ∈ I₅ := mem_other (D₄.cover_colors G) ha₄ ha₃
  have hc₅ : c ∉ I₅ := fun h => Finset.disjoint_left.mp
    (no_color_three_alternate G D₂ D₃ D₄) (Finset.mem_inter.mpr ⟨hc₁,hc₃⟩) (Finset.mem_inter.mpr ⟨hc₃,h⟩)
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (I₃ ∩ I₅).card by
    rw [D₄.outer_colors_share_one G]; decide)
  have hzb : z = b := by
    have hh : z ∈ I₃ := (Finset.mem_inter.mp hz).1
    rw [hI₃,Finset.mem_insert,Finset.mem_singleton] at hh
    exact hh.resolve_right (fun h => hc₅ (h ▸ (Finset.mem_inter.mp hz).2))
  have hb₅ : b ∈ I₅ := hzb ▸ (Finset.mem_inter.mp hz).2
  have hI₅ := eq_pair h₅ ha₅ hb₅ hab
  have hcm : c ∉ Im := fun h => Finset.disjoint_left.mp
    (no_color_three_alternate G D₀ D₁ D₂) (Finset.mem_inter.mpr ⟨h,hc₁⟩) (Finset.mem_inter.mpr ⟨hc₁,hc₃⟩)
  let parts : Fin 5 → Finset F.Vertex := ![P₀,P₁,P₂,P₃,P₄]
  have forks (i : Fin 5) : ∃ A B, F.FiveFork A (parts i) B := by
    fin_cases i
    exacts [⟨_,_,D₀⟩,⟨_,_,D₁⟩,⟨_,_,D₂⟩,⟨_,_,D₃⟩,⟨_,_,D₄⟩]
  let labels : Fin 5 → Fin 5 := ![a,b,c,d,e]
  have hinj : Function.Injective labels := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [labels]
  let standard : Fin 5 → Finset (Fin 5) :=
    ![{0,1},{2,3},{4,0},{1,2},{3,4}]
  have images (i : Fin 5) : (parts i).image f = (standard i).image labels := by
    fin_cases i <;> simp [parts,standard,labels] <;> assumption
  have hparts : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint parts := by
    intro i _ j _ hij
    obtain ⟨u,v,huv⟩ := forks i
    obtain ⟨x,y,hxy⟩ := forks j
    refine (equal_or_disjoint G huv hxy).resolve_left ?_
    intro h
    have he := congrArg (fun X : Finset F.Vertex => X.image f) h
    rw [images,images] at he
    exact hij ((show Function.Injective standard by decide)
      (Finset.image_injective hinj he))
  have disj (i j : Fin 5) (h : i ≠ j := by decide) : Disjoint (parts i) (parts j) :=
    hparts (Finset.mem_univ i) (Finset.mem_univ j) h
  have hpart05 : P₅ = P₀ := by
    refine (equal_or_disjoint G D₅ D₀).resolve_right ?_
    intro hd50
    have hd5 (i : Fin 5) (hi : i ≠ 0) : Disjoint P₅ (parts i) := by
      obtain ⟨u,v,huv⟩ := forks i
      refine (equal_or_disjoint G D₅ huv).resolve_left ?_
      intro h
      have he := congrArg (fun X : Finset F.Vertex => X.image f) h
      change I₅ = (parts i).image f at he
      rw [hI₅,← hI₀] at he
      have he' : (parts 0).image f = (parts i).image f := he
      rw [images,images] at he'
      exact hi ((show Function.Injective standard by decide)
        (Finset.image_injective hinj he')).symm
    obtain ⟨x,hx,hxb⟩ := Finset.mem_image.mp hb₀
    obtain ⟨y,hy,hyc⟩ := Finset.mem_image.mp hc₁
    have sxy : F.SoloArc f x y := D₀.solo_to_right G hx hy
      (fun w hw he => hcm (Finset.mem_image.mpr ⟨w,hw,he.trans hyc⟩))
    have syx : F.SoloArc f y x := D₁.swap.solo_to_right G hy hx
      (fun w hw he => hb₂ (Finset.mem_image.mpr ⟨w,hw,he.trans hxb⟩))
    obtain ⟨g,hg⟩ := solo_swap sxy syx
    have hgU (i : Fin 5) := (colorClassSize_reindex_vertices f g _ hg i).trans (hf i)
    have fixed₂ := swap_fixed_on hg hx hy (disj 0 2) (disj 1 2)
    have fixed₃ := swap_fixed_on hg hx hy (disj 0 3) (disj 1 3)
    have fixed₄ := swap_fixed_on hg hx hy (disj 0 4) (disj 1 4)
    have fixed₅ := swap_fixed_on hg hx hy hd50.symm (hd5 1 (by decide)).symm
    obtain ⟨w,hw,hwa⟩ := Finset.mem_image.mp ha₂
    obtain ⟨t,ht,htc⟩ := Finset.mem_image.mp hc₃
    have gwa : g w = a := (fixed₂ hw).trans hwa
    have gtc : g t = c := (fixed₃ ht).trans htc
    have nc (u : F.Vertex) (hu : u ∈ P₁) : g u ≠ c := by
      by_cases he : u = y
      · rw [he,hg,Equiv.swap_apply_right,hxb]; exact hbc
      · have hx' : u ≠ x := fun e => Finset.disjoint_left.mp D₀.center_right (e.symm ▸ hx) hu
        rw [hg,Equiv.swap_apply_of_ne_of_ne hx' he]
        exact fun hh => he (Classical.byContradiction (fun h => f.valid (D₁.center_clique _ hu _ hy h)
          (hh.trans hyc.symm)))
    have swt : F.SoloArc g w t := D₂.solo_to_right G hw ht (fun u hu => by rw [gtc]; exact nc u hu)
    have stw : F.SoloArc g t w := D₃.swap.solo_to_right G ht hw (fun u hu => by
      rw [gwa,fixed₄ hu]
      exact fun h => ha₄ (Finset.mem_image.mpr ⟨u,hu,h⟩))
    obtain ⟨g',hg'⟩ := solo_swap swt stw
    have hgU' (i : Fin 5) := (colorClassSize_reindex_vertices g g' _ hg' i).trans (hgU i)
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < P₄.card by rw [D₄.center_card]; decide)
    have eq₄ := (swap_fixed_on hg' hw ht (disj 2 4) (disj 3 4)).trans fixed₄
    have eq₅ := (swap_fixed_on hg' hw ht (hd5 2 (by decide)).symm (hd5 3 (by decide)).symm).trans fixed₅
    have hc₄ : c ∉ I₄ := by rw [hI₄]; simp [hcd,hce]
    have hqc : c ≠ g' q := fun h => hc₄ (Finset.mem_image.mpr ⟨q,hq,(eq₄ hq).symm.trans h.symm⟩)
    obtain ⟨u,hu,huc⟩ := H.sees g' hgU' q c hqc
    have huN : u ∈ neighbors F Finset.univ q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
    rw [D₄.neighbors_center G hq] at huN
    rcases Finset.mem_union.mp huN with hu₄ | hU
    · exact hc₄ (Finset.mem_image.mpr ⟨u,Finset.mem_of_mem_erase hu₄,
        (eq₄ (Finset.mem_of_mem_erase hu₄)).symm.trans huc⟩)
    rcases Finset.mem_union.mp hU with hu₃ | hu₅
    · by_cases he : u = t
      · rw [he,hg',Equiv.swap_apply_right,gwa] at huc
        exact hac huc
      · have hw' : u ≠ w := fun e => Finset.disjoint_left.mp D₂.center_right (e.symm ▸ hw) hu₃
        rw [hg',Equiv.swap_apply_of_ne_of_ne hw' he,fixed₃ hu₃] at huc
        exact he (Classical.byContradiction (fun h => f.valid (D₃.center_clique _ hu₃ _ ht h)
          (huc.trans htc.symm)))
    · have hu' := Finset.mem_image.mpr ⟨u,hu₅,(eq₅ hu₅).symm.trans huc⟩
      change c ∈ I₅ at hu'
      rw [hI₅] at hu'
      simp [hac.symm,hbc.symm] at hu'
  have hPrev : P₄ = Pm := by
    apply Finset.eq_of_subset_of_card_le ?_ (by rw [D₄.center_card,D₀.left_card])
    intro x hx
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < P₀.card by rw [D₀.center_card]; decide)
    have ha : F.graph.Adj y x := (D₄.between_right hx (hpart05.symm ▸ hy)).symm
    have hh : x ∈ neighbors F Finset.univ y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
    rw [D₀.neighbors_center G hy] at hh
    exact ((Finset.mem_union.mp hh).resolve_left
      (fun h => Finset.disjoint_left.mp (disj 0 4) (Finset.mem_of_mem_erase h) hx))
      |> fun h => (Finset.mem_union.mp h).resolve_right (fun h => Finset.disjoint_left.mp (disj 1 4) h hx)
  have Dzero : F.FiveFork P₄ P₀ P₁ := hPrev.symm ▸ D₀
  have Dlast : F.FiveFork P₃ P₄ P₀ := hpart05 ▸ D₄
  refine ⟨⟨parts,?_,hparts⟩⟩
  intro i
  fin_cases i
  · exact Dzero
  · exact D₁
  · exact D₂
  · exact D₃
  · exact Dlast

end FiveFork

end FiniteGraph

end
end ChenLihWu.Certificate
