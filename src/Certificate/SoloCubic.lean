module

public import Certificate.SoloCore

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

namespace FiniteGraph

variable {F : FiniteGraph} {s : ℕ}

private theorem third_color {a b c d : Fin 3} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) : c = d := by
  simp only [Fin.ext_iff] at *
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  omega

private theorem triangle_adj {a b c : F.Vertex}
    (hn : ∀ Q : Finset F.Vertex, Clique F Q → Q.card ≠ 3)
    (hab : F.graph.Adj a b) (hac : F.graph.Adj a c) : ¬ F.graph.Adj b c := by
  classical
  intro hbc
  have triangle := (SimpleGraph.is3Clique_triple_iff (G := F.graph)).2 ⟨hab, hac, hbc⟩
  exact hn _ triangle.isClique triangle.card_eq

private theorem cubic_solo_one {f : F.graph.Coloring (Fin 3)} (G : F.SoloRegular f)
    {x y z : F.Vertex} (hxy : F.SoloArc f x y) (hxz : F.SoloArc f x z) : y = z := by
  have h : (F.soloOut f x).card ≤ 1 := (G.out_card x).le
  exact Finset.card_le_one.mp h _ (mem_soloOut.mpr hxy) _ (mem_soloOut.mpr hxz)

private theorem cubic_solo_in_one {f : F.graph.Coloring (Fin 3)} (G : F.SoloRegular f)
    {x y z : F.Vertex} (hxy : F.SoloArc f y x) (hxz : F.SoloArc f z x) : y = z := by
  have h : (F.soloIn f x).card ≤ 1 := (G.in_card x).le
  exact Finset.card_le_one.mp h _ (mem_soloIn.mpr hxy) _ (mem_soloIn.mpr hxz)

private theorem swap_still_mutual {f g : F.graph.Coloring (Fin 3)} {a b : F.Vertex}
    (hg : ∀ v, g v = f (Equiv.swap a b v)) (hab : F.graph.Adj a b) :
    F.SoloArc g a b ∧ F.SoloArc g b a := by
  classical
  have ha : g a = f b := by rw [hg,Equiv.swap_apply_left]
  have hb : g b = f a := by rw [hg,Equiv.swap_apply_right]
  constructor
  · refine ⟨hab,fun v hv he => ?_⟩
    by_contra! hn
    rw [hb,hg v,Equiv.swap_apply_of_ne_of_ne hv.ne.symm hn] at he
    exact f.valid hv he.symm
  · refine ⟨hab.symm,fun v hv he => ?_⟩
    by_contra! hn
    rw [ha,hg v,Equiv.swap_apply_of_ne_of_ne hn hv.ne.symm] at he
    exact f.valid hv he.symm

private theorem no_adjacent_mutual (H : F.UniformNoNear 3 s) (hd : maximumDegree F.graph ≤ 3)
    (hn : ∀ Q : Finset F.Vertex, Clique F Q → Q.card ≠ 3)
    {f : F.graph.Coloring (Fin 3)} (hf : ∀ i, colorClassSize f i = s)
    (G : F.SoloRegular f) {a b v w : F.Vertex}
    (hab : F.SoloArc f a b) (hba : F.SoloArc f b a)
    (hvw : F.SoloArc f v w) (hwv : F.SoloArc f w v) (hav : F.graph.Adj a v) (hbv : b ≠ v) :
    False := by
  have hNvb : ¬ F.graph.Adj v b := triangle_adj hn hab.adj hav |> fun h e => h e.symm
  have hvna : ¬ F.SoloArc f v a := fun h => hbv (cubic_solo_in_one G hba h)
  have hwa : w ≠ a := fun h => hvna (h ▸ hvw)
  have hwb : w ≠ b := fun h => hNvb (h ▸ hvw.adj)
  have hvb : f v ≠ f b := fun e => hbv.symm (hab.2 v hav e)
  have hfw : f w = f b := third_color (f.valid hav)
    (fun e => hwa (hvw.2 a hav.symm e.symm).symm) (f.valid hvw.adj).symm
    (f.valid hab.adj).symm hvb.symm
  have haw : ¬ F.graph.Adj a w := fun h => hwb (hab.2 w h hfw)
  obtain ⟨g,hg⟩ := solo_swap hab hba
  have hgu (i : Fin 3) := (colorClassSize_reindex_vertices f g _ hg i).trans (hf i)
  have G' := H.soloRegular_of_no_clique hd (by decide) g hgu hn
  have gw : g w = f w := by rw [hg,Equiv.swap_apply_of_ne_of_ne hwa hwb]
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (F.soloIn g w).card by rw [G'.in_card]; decide)
  have hzw := mem_soloIn.mp hz
  have hzA : z ≠ a := fun e => haw (e ▸ hzw.adj)
  have hzB : z ≠ b := fun e => f.valid (e ▸ hzw.adj) hfw.symm
  have hzV : z ≠ v := by
    intro e
    subst z
    have hga : g a = g w := by rw [hg a,Equiv.swap_apply_left,gw,hfw]
    exact hwa ((hzw.2 a hav.symm hga).symm)
  have hza : f z = f a := by
    have hnz : f z ≠ f v := by
      intro h
      exact hzV (hwv.2 z hzw.adj.symm h)
    exact third_color (f.valid hvw.adj).symm (f.valid hzw.adj) hnz
      (by rw [hfw]; exact f.valid hab.adj) (f.valid hav)
  have hnOld : ¬ F.SoloArc f z w :=
    fun he => hzV (cubic_solo_in_one G he hvw)
  have hOld : ∃ u, F.graph.Adj z u ∧ f u = f w ∧ u ≠ w := by
    by_contra! hn
    exact hnOld ⟨hzw.adj,hn⟩
  obtain ⟨u,hu,huw,une⟩ := hOld
  have hua : u ≠ a := fun e => f.valid hab.adj ((show f a = f w from e ▸ huw).trans hfw)
  have hub : u ≠ b := by
    intro e
    exact hzA (hba.2 z (e ▸ hu.symm) hza)
  have gu : g u = f u := by rw [hg,Equiv.swap_apply_of_ne_of_ne hua hub]
  exact une (hzw.2 u hu (gu.trans (huw.trans gw.symm)))

private theorem no_mutual_three (H : F.UniformNoNear 3 s) (hd : maximumDegree F.graph ≤ 3)
    (hn : ∀ Q : Finset F.Vertex, Clique F Q → Q.card ≠ 3)
    {f : F.graph.Coloring (Fin 3)} (hf : ∀ i, colorClassSize f i = s)
    (G : F.SoloRegular f) {a b : F.Vertex} (hab : F.SoloArc f a b) :
    ¬ F.SoloArc f b a := by
  classical
  intro hba
  let N := neighbors F Finset.univ a \ F.soloOut f a
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < N.card by
    rw [G.nonsolo_card (by decide)]; decide)
  obtain ⟨hvN,hvout⟩ := Finset.mem_sdiff.mp hv
  have hav := (Finset.mem_filter.mp hvN).2
  have hvb : v ≠ b := fun h => hvout (h.symm ▸ mem_soloOut.mpr hab)
  have hnvb := triangle_adj hn hab.adj hav
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (F.soloIn f v).card by rw [G.in_card]; decide)
  have hwv := mem_soloIn.mp hw
  by_cases hvw : F.SoloArc f v w
  · exact no_adjacent_mutual H hd hn hf G hab hba hvw hwv hav hvb.symm
  have hwa : w ≠ a := fun he => hvout (mem_soloOut.mpr (he ▸ hwv))
  have hwb : w ≠ b := fun he => hnvb (he ▸ hwv.adj)
  have hvaS : ¬ F.SoloArc f v a := fun h => hvb (cubic_solo_in_one G h hba)
  have hfw := G.non_solo_eq v w a hwv.adj.symm hav.symm hvw hvaS
  obtain ⟨g,hg⟩ := solo_swap hab hba
  have hgu (i : Fin 3) := (colorClassSize_reindex_vertices f g _ hg i).trans (hf i)
  have G' := H.soloRegular_of_no_clique hd (by decide) g hgu hn
  have hva := hav.ne.symm
  have gv : g v = f v := by rw [hg,Equiv.swap_apply_of_ne_of_ne hva hvb]
  have gw : g w = f w := by rw [hg,Equiv.swap_apply_of_ne_of_ne hwa hwb]
  have hW : F.SoloArc g w v := ⟨hwv.adj,fun z hz he => by
    have hza : z ≠ a := by
      intro h; subst z
      rw [hg,Equiv.swap_apply_left,gv] at he
      exact hvb (hab.2 v hav he.symm)
    have hzb : z ≠ b := by
      intro h; subst z
      rw [hg,Equiv.swap_apply_right,gv] at he
      exact f.valid hav he
    rw [hg,Equiv.swap_apply_of_ne_of_ne hza hzb,gv] at he
    exact hwv.2 z hz he⟩
  have hV : F.SoloArc g v w := ⟨hwv.adj.symm,fun z hz he => by
    have hza : z ≠ a := by
      intro h; subst z
      rw [hg,Equiv.swap_apply_left,gw,hfw] at he
      exact f.valid hab.adj he.symm
    have hzb : z ≠ b := fun h => hnvb (h ▸ hz.symm)
    rw [hg,Equiv.swap_apply_of_ne_of_ne hza hzb,gw] at he
    have hsub : ({a,w,z} : Finset F.Vertex) ⊆ F.colorNeighbors f v (f a) := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_colorNeighbors]
      exact ⟨⟨hav.symm,True.intro⟩,⟨hwv.adj.symm,hfw⟩,⟨hz,he.trans hfw⟩⟩
    by_contra h
    have hb := (Finset.card_le_card hsub).trans (H.colorNeighbors_le_two hd f hf v (f a))
    simp [hwa.symm,hza.symm,Ne.symm h] at hb⟩
  have hM := swap_still_mutual hg hab.adj
  exact no_adjacent_mutual H hd hn hgu G' hM.1 hM.2 hV hW hav hvb.symm

structure CubicPattern (F : FiniteGraph) (f : F.graph.Coloring (Fin 3)) where
  next : Equiv.Perm F.Vertex
  mate : F.Vertex → F.Vertex
  adjacent_next (x : F.Vertex) : F.graph.Adj x (next x)
  adjacent_mate (x : F.Vertex) : F.graph.Adj x (mate x)
  mate_ne_next (x : F.Vertex) : mate x ≠ next x
  mate_ne_prev (x : F.Vertex) : mate x ≠ next.symm x
  mate_inv : Function.Involutive mate
  next_ne_prev (x : F.Vertex) : next x ≠ next.symm x
  third (x : F.Vertex) : f (next x) ≠ f (next.symm x)
  mate_color (x : F.Vertex) : f (mate x) = f (next.symm x)
  adjacent_iff (x y : F.Vertex) : F.graph.Adj x y ↔ y = next x ∨ y = next.symm x ∨ y = mate x

private theorem cubic_pattern (H : F.UniformNoNear 3 s) (hd : maximumDegree F.graph ≤ 3)
    (hn : ∀ Q : Finset F.Vertex, Clique F Q → Q.card ≠ 3)
    {f : F.graph.Coloring (Fin 3)} (hf : ∀ i, colorClassSize f i = s)
    (G : F.SoloRegular f) : Nonempty (CubicPattern F f) := by
  classical
  have e (x : F.Vertex) : ∃ y, F.SoloArc f x y := by
    obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (G.out_card x)
    exact ⟨y,mem_soloOut.mp (hy.symm ▸ Finset.mem_singleton_self y)⟩
  choose n hn' using e
  have inj : Function.Injective n := fun x y h => cubic_solo_in_one G (hn' x) (h.symm ▸ hn' y)
  let σ := Equiv.ofBijective n (Finite.injective_iff_bijective.mp inj)
  have hnS (x : F.Vertex) : F.SoloArc f x (σ x) := hn' x
  have hpS (x : F.Vertex) : F.SoloArc f (σ.symm x) x := by
    simpa using hnS (σ.symm x)
  have hnp (x : F.Vertex) : σ x ≠ σ.symm x := fun he =>
    no_mutual_three H hd hn hf G (hnS x) (he.symm ▸ hpS x)
  have notprev (x : F.Vertex) : ¬ F.SoloArc f x (σ.symm x) := by
    intro h
    exact hnp x (cubic_solo_one G (hnS x) h)
  have cand (x : F.Vertex) : ∃ y, F.graph.Adj x y ∧ y ≠ σ x ∧ y ≠ σ.symm x ∧ f y = f (σ.symm x) := by
    let N := neighbors F Finset.univ x \ F.soloOut f x
    have hN : N.card = 2 := G.nonsolo_card (by decide) x
    have hpN : σ.symm x ∈ N := Finset.mem_sdiff.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hpS x).adj.symm⟩,fun h => notprev x (mem_soloOut.mp h)⟩
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (N.erase (σ.symm x)).card by
      rw [Finset.card_erase_of_mem hpN,hN]; decide)
    obtain ⟨hyP,hyN⟩ := Finset.mem_erase.mp hy
    obtain ⟨hyN,hyO⟩ := Finset.mem_sdiff.mp hyN
    have ha := (Finset.mem_filter.mp hyN).2
    exact ⟨y,ha,fun h => hyO (h.symm ▸ mem_soloOut.mpr (hnS x)),hyP,
      G.non_solo_eq x y (σ.symm x) ha (hpS x).adj.symm (fun h => hyO (mem_soloOut.mpr h)) (notprev x)⟩
  choose t ht using cand
  have ha (x y : F.Vertex) : F.graph.Adj x y ↔ y = σ x ∨ y = σ.symm x ∨ y = t x := by
    have hsub : ({σ x,σ.symm x,t x} : Finset F.Vertex) ⊆ neighbors F Finset.univ x := by
      apply Finset.insert_subset
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hnS x).adj⟩
      · exact Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hpS x).adj.symm⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ht x).1⟩))
    have he : ({σ x,σ.symm x,t x} : Finset F.Vertex) = neighbors F Finset.univ x :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [G.degree]; simp [hnp x,(ht x).2.1.symm,(ht x).2.2.1.symm])
    have he' : y ∈ ({σ x,σ.symm x,t x} : Finset F.Vertex) ↔ F.graph.Adj x y := by
      rw [he]
      simp [neighbors]
    simpa only [Finset.mem_insert,Finset.mem_singleton] using he'.symm
  have ti (x : F.Vertex) : t (t x) = x := by
    have h := (ha (t x) x).mp (ht x).1.symm
    have n₁ : x ≠ σ (t x) := fun e => (ht x).2.2.1 (σ.injective (by rw [← e]; simp))
    have n₂ : x ≠ σ.symm (t x) := fun e => (ht x).2.1 (σ.symm.injective (by rw [← e]; simp))
    exact ((h.resolve_left n₁).resolve_left n₂).symm
  exact ⟨⟨σ,t,fun x => (hnS x).adj,fun x => (ht x).1,fun x => (ht x).2.1,
    fun x => (ht x).2.2.1,ti,hnp,
    fun x h => hnp x ((hnS x).2 _ (hpS x).adj.symm h.symm).symm,
    fun x => (ht x).2.2.2,ha⟩⟩

namespace CubicPattern

variable {f : F.graph.Coloring (Fin 3)} (D : CubicPattern F f)

private theorem pred_adj (x : F.Vertex) : F.graph.Adj x (D.next.symm x) := by
  have h := D.adjacent_next (D.next.symm x)
  simpa using h.symm

private theorem next_next_color (x : F.Vertex) : f (D.next (D.next x)) = f (D.next.symm x) :=
  third_color (f.valid (D.adjacent_next x))
    (fun h => (D.third (D.next x)) (h.trans (congrArg f (D.next.symm_apply_apply x)).symm))
    (f.valid (D.adjacent_next (D.next x))).symm (f.valid (D.pred_adj x)).symm (D.third x).symm

private theorem pred_pred_color (x : F.Vertex) : f (D.next.symm (D.next.symm x)) = f (D.next x) := by
  simpa using (D.next_next_color (D.next.symm x)).symm

private theorem four_switch (H : F.UniformNoNear 3 s)
    (hn : ∀ Q : Finset F.Vertex, Clique F Q → Q.card ≠ 3)
    (hf : ∀ i, colorClassSize f i = s) (x : F.Vertex) :
    D.mate (D.next.symm x) = D.next.symm (D.mate (D.next x)) := by
  classical
  let y := D.next x
  let z := D.mate y
  let w := D.next.symm z
  let v := D.next.symm x
  let u := D.next.symm v
  let a := f x
  let b := f y
  let c := f v
  have hab : a ≠ b := f.valid (D.adjacent_next x)
  have hac : a ≠ c := f.valid (D.pred_adj x)
  have hbc : b ≠ c := D.third x
  have hz : f z = a := (D.mate_color y).trans (congrArg f (D.next.symm_apply_apply x))
  have hyz := D.adjacent_mate y
  have hyN : D.next.symm y = x := D.next.symm_apply_apply x
  have hzN : D.next w = z := D.next.apply_symm_apply z
  have hvN : D.next v = x := D.next.apply_symm_apply x
  have hw : f w = b := (D.mate_color z).symm.trans (congrArg f (D.mate_inv y))
  have hzu : f (D.next z) = c := by
    have hc₁ : f (D.next z) ≠ a := fun h => f.valid (D.adjacent_next z) (hz.trans h.symm)
    have hc₂ : f (D.next z) ≠ b := by
      rw [← hw]
      exact D.third z
    exact third_color hab hc₁ hc₂ hac.symm hbc.symm
  have hYn : f (D.next y) = c := D.next_next_color x
  have hwp : f (D.next.symm w) = c := by
    simpa [w] using (D.pred_pred_color z).trans hzu
  have hu : f u = b := D.pred_pred_color x
  have hzx : z ≠ x := fun h => D.mate_ne_prev y (h.trans hyN.symm)
  have hwy : w ≠ y := fun h => D.mate_ne_next y (hzN.symm.trans (congrArg D.next h))
  have hxw : x ≠ w := fun h => hab ((congrArg f h).trans hw)
  have hzy : z ≠ y := hyz.ne.symm
  have hzw : z ≠ w := (D.pred_adj z).ne
  have hxy : x ≠ y := (D.adjacent_next x).ne
  let E : Equiv.Perm F.Vertex := Equiv.swap x y * Equiv.swap z w
  let X : Finset F.Vertex := {x,y,z,w}
  let φ := Equiv.swap a b
  have hEx : E x = y := by simp [E,Equiv.swap_apply_of_ne_of_ne hzx.symm hxw]
  have hEy : E y = x := by simp [E,Equiv.swap_apply_of_ne_of_ne hzy.symm hwy.symm]
  have hEz : E z = w := by simp [E,Equiv.swap_apply_of_ne_of_ne hxw.symm hwy]
  have hEw : E w = z := by simp [E,Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have hmap (j : F.Vertex) : f (E j) = if j ∈ X then φ (f j) else f j := by
    by_cases h : j ∈ X
    · simp only [X,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      · simp [X,φ,hEx,a,b]
      · rw [hEy]; simp [X,φ,a,b]
      · rw [hEz,hw,hz]; simp [X,φ]
      · rw [hEw,hw,hz]; simp [X,φ]
    · obtain ⟨hx, hy, hz, hw⟩ : j ≠ x ∧ j ≠ y ∧ j ≠ z ∧ j ≠ w := by simpa [X] using h
      rw [ite_eq_right h]
      simp [E,Equiv.swap_apply_of_ne_of_ne hx hy,Equiv.swap_apply_of_ne_of_ne hz hw]
  have hclosed (j k : F.Vertex) (hj : j ∈ X) (hjk : F.graph.Adj j k) (hf : f k = a ∨ f k = b) :
      k ∈ X := by
    have hkc : f k ≠ c := fun he =>
      hf.elim (fun h => hac (h.symm.trans he)) (fun h => hbc (h.symm.trans he))
    have ha := (D.adjacent_iff j k).mp hjk
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hj ⊢
    rcases hj with hj | hj | hj | hj
    · subst j
      rcases ha with ha | ha | ha
      · exact Or.inr (Or.inl ha)
      · exact (hkc (congrArg f ha)).elim
      · exact (hkc ((congrArg f ha).trans (D.mate_color x))).elim
    · subst j
      rcases ha with ha | ha | ha
      · exact (hkc ((congrArg f ha).trans hYn)).elim
      · exact Or.inl (ha.trans hyN)
      · exact Or.inr (Or.inr (Or.inl ha))
    · subst j
      rcases ha with ha | ha | ha
      · exact (hkc ((congrArg f ha).trans hzu)).elim
      · exact Or.inr (Or.inr (Or.inr ha))
      · exact Or.inr (Or.inl (ha.trans (D.mate_inv y)))
    · subst j
      rcases ha with ha | ha | ha
      · exact Or.inr (Or.inr (Or.inl (ha.trans hzN)))
      · exact (hkc ((congrArg f ha).trans hwp)).elim
      · exact (hkc ((congrArg f ha).trans ((D.mate_color w).trans hwp))).elim
  let g := recolorOn f X (fun j => f (E j)) (fun j hj => by rw [hmap, ite_eq_right hj]) (by
    intro j hj k hjk
    rw [hmap, hmap, ite_eq_left hj]
    by_cases hk : k ∈ X
    · rw [ite_eq_left hk]
      exact fun h => f.valid hjk (φ.injective h)
    · have fixed : φ (f k) = f k := Equiv.swap_apply_of_ne_of_ne
        (fun h => hk (hclosed j k hj hjk (Or.inl h))) (fun h => hk (hclosed j k hj hjk (Or.inr h)))
      rw [ite_eq_right hk, ← fixed]
      exact fun h => f.valid hjk (φ.injective h))
  have hGu (i : Fin 3) := (colorClassSize_reindex_vertices f g E (fun _ => rfl) i).trans (hf i)
  have hvX : v ∉ X := by
    intro h
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact hac ((congrArg f h).symm)
    · exact hbc ((congrArg f h).symm)
    · exact hac (hz.symm.trans (congrArg f h).symm)
    · exact hbc (hw.symm.trans (congrArg f h).symm)
  have gv : g v = c := by change f (E v) = c; rw [hmap,ite_eq_right hvX]
  have huN : u ∉ X := by
    intro h
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact hab ((congrArg f h).symm.trans hu)
    · have hlu : D.next u = v := D.next.apply_symm_apply v
      have hav : F.graph.Adj y v := by rw [← h,← hlu]; exact D.adjacent_next u
      exact triangle_adj hn (D.adjacent_next x) (D.pred_adj x) hav
    · exact hab (hz.symm.trans ((congrArg f h).symm.trans hu))
    · have he : v = z := (D.next.apply_symm_apply v).symm.trans
        ((congrArg D.next h).trans hzN)
      exact hac (hz.symm.trans (congrArg f he).symm)
  have gu : g u = b := by change f (E u) = b; rw [hmap,ite_eq_right huN]; exact hu
  have gx : g x = b := by change f (E x) = b; rw [hEx]
  obtain ⟨j,hja,hjc⟩ := H.sees g hGu v a (by rw [gv]; exact hac)
  rcases (D.adjacent_iff v j).mp hja with hj | hj | hj
  · exact (hab (hjc.symm.trans ((congrArg g (hj.trans hvN)).trans gx))).elim
  · exact (hab (hjc.symm.trans ((congrArg g hj).trans gu))).elim
  · have hfc := (D.mate_color v).trans hu
    have hp : D.mate v ∈ X := by
      by_contra hnot
      change f (E j) = a at hjc
      rw [hmap,hj,ite_eq_right hnot,hfc] at hjc
      exact hab hjc.symm
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with he | he | he | he
    · exact (hab ((congrArg f he).symm.trans hfc)).elim
    · have he' : v = z := (D.mate_inv v).symm.trans (congrArg D.mate he)
      exact (hac (hz.symm.trans (congrArg f he').symm)).elim
    · exact (hab (hz.symm.trans ((congrArg f he).symm.trans hfc))).elim
    · exact he

end CubicPattern

theorem UniformNoNear.has_triangle {s : ℕ} (H : F.UniformNoNear 3 s)
    (hd : maximumDegree F.graph ≤ 3) (hV : Nonempty F.Vertex) :
    ∃ Q : Finset F.Vertex, Clique F Q ∧ Q.card = 3 := by
  classical
  by_contra! hn
  obtain ⟨f,hf⟩ := H.uniform
  have G := H.soloRegular_of_no_clique hd (by decide) f hf hn
  obtain ⟨D⟩ := cubic_pattern H hd hn hf G
  obtain ⟨v⟩ := hV
  have rel (x : F.Vertex) : D.mate (D.next (D.next x)) = D.next (D.mate x) := by
    have h := congrArg D.next (D.four_switch H hn hf (D.next x))
    simpa using h.symm
  have hrel : D.next (D.next (D.next v)) = v := by
    have h₁ := rel (D.next (D.next v))
    rw [rel v] at h₁
    have h₂ := rel (D.mate v)
    rw [D.mate_inv] at h₂
    have h₃ : D.next (D.next (D.mate v)) = D.mate (D.next v) := by
      have h := congrArg D.mate h₂
      rw [D.mate_inv] at h
      exact h
    have he := D.mate_inv.injective (h₁.trans h₃)
    exact D.next.injective he
  have h := (D.adjacent_next (D.next (D.next v))).symm
  rw [hrel] at h
  exact triangle_adj hn (D.adjacent_next v) h (D.adjacent_next (D.next v))

end FiniteGraph

end
end ChenLihWu.Certificate
