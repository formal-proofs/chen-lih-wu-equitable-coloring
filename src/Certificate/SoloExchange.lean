module

public import Certificate.ResidualCliques

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open Relation

namespace Almost

variable {F : FiniteGraph} {k s : ℕ}

theorem keep_accessible (φ ψ : Almost F k s) (hsmall : ψ.small = φ.small)
    (hmax : ψ.a ≤ φ.a) (harc : ∀ c d, d ∈ φ.accessible → φ.Arc c d → ψ.Arc c d) :
    ψ.accessible = φ.accessible := by
  apply (Finset.eq_of_subset_of_card_le ?_ hmax).symm
  intro c hc
  have hp := (Finset.mem_filter.mp hc).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  change ReflTransGen ψ.Arc c ψ.small
  rw [hsmall]
  induction hp using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a d had hdo ih =>
    exact ih (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hdo⟩) |>.head
      (harc a d (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hdo⟩) had)

theorem A_of_accessible_classes {φ ψ : Almost F k s} (hacc : ψ.accessible = φ.accessible)
    (hcls : ∀ c ∈ φ.accessible, ψ.cls c = φ.cls c) : ψ.A = φ.A := by
  ext v
  simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,hacc]
  exact exists_congr (fun c => and_congr_right (fun hc => by
    simpa only [cls,fiber,Finset.mem_filter,Finset.mem_univ,true_and] using
      (Finset.ext_iff.mp (hcls c hc) v)))

/-- Recolor the residual side and place the vacancy at the given vertex
while retaining the original accessible color classes. -/
theorem recolor_residual_fixed_classes (φ : Almost F k s)
    (y : F.Vertex) (hy : y ∈ φ.B)
    (hcol : (F.induced (φ.B.erase y)).Equitable φ.b) :
    ∃ ψ : Almost F k s, ψ.uncolored = y ∧ ψ.small = φ.small ∧
      ∀ d ∈ φ.accessible, ψ.cls d = φ.cls d := by
  classical
  let J := φ.B.erase y
  let P := Finset.univ \ φ.accessible
  have hP : Fintype.card {d // d ∈ P} = φ.b := by
    rw [Fintype.card_coe,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [Almost.b,Almost.a]
  let e : Fin φ.b ≃ {d // d ∈ P} := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hP])
  obtain ⟨r,hr⟩ := hcol
  let residualColor (v : {v // v ∈ J}) : Fin φ.b := r v
  have horder : Fintype.card (F.induced J).Vertex = φ.b * s := by
    change Fintype.card {v // v ∈ J} = _
    rw [Fintype.card_coe,Finset.card_erase_of_mem hy,φ.B_card]
    omega
  let g (v : F.Vertex) : Option (Fin k) :=
    if hv : v ∈ J then some (e (r ⟨v,hv⟩)).val else
      if v = y then none else φ.color v
  have hyA := (Finset.mem_sdiff.mp hy).2
  have hA (v : F.Vertex) (hvJ : v ∉ J) (hvy : v ≠ y) : v ∈ φ.A := by
    by_contra hn
    exact hvJ (Finset.mem_erase.mpr ⟨hvy,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩⟩)
  have hcolorA (v : F.Vertex) (hv : v ∈ φ.A) :
      ∃ d ∈ φ.accessible, φ.color v = some d := (Finset.mem_filter.mp hv).2
  have hleft (v : F.Vertex) (hv : v ∈ φ.A) : g v = φ.color v := by
    have hvB : v ∉ φ.B := fun h => (Finset.mem_sdiff.mp h).2 hv
    have hvJ : v ∉ J := fun h => hvB (Finset.mem_of_mem_erase h)
    have hvy : v ≠ y := fun h => hyA (h ▸ hv)
    simp [g,hvJ,hvy]
  have hgoutside (v : {v // v ∈ J}) : g v.val = some (e (r v)).val := by simp [g,v.property]
  have hnone : ∀ v, g v = none ↔ v = y := by
    intro v
    by_cases hv : v ∈ J
    · have hvy := (Finset.mem_erase.mp hv).1
      simp [g,hv,hvy]
    · by_cases hvy : v = y
      · subst v
        simp [g,J]
      · obtain ⟨d,_,hd⟩ := hcolorA v (hA v hv hvy)
        simp [g,hv,hvy,hd]
  have hclasses (d : Fin k) (hd : d ∈ φ.accessible) :
      fiber g (some d) = φ.cls d := by
    ext v
    simp only [Almost.cls,fiber,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro hv
      by_cases hvJ : v ∈ J
      · have he := Option.some.inj ((hgoutside ⟨v,hvJ⟩).symm.trans hv)
        exact ((Finset.mem_sdiff.mp (e (r ⟨v,hvJ⟩)).property).2 (he.symm ▸ hd)).elim
      · have hvy : v ≠ y := fun h => by
          subst v
          rw [(hnone y).mpr rfl] at hv
          cases hv
        simpa only [hleft v (hA v hvJ hvy)] using hv
    · intro hv
      rw [hleft v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d,hd,hv⟩)]
      exact hv
  let ψ : Almost F k s := {
    color := g
    uncolored := y
    small := φ.small
    uncolored_iff := hnone
    proper := by
      intro v w d ha hv hw
      have hvy : v ≠ y := fun he => by subst v; rw [(hnone y).mpr rfl] at hv; cases hv
      have hwy : w ≠ y := fun he => by subst w; rw [(hnone y).mpr rfl] at hw; cases hw
      by_cases hvJ : v ∈ J <;> by_cases hwJ : w ∈ J
      · have he := Option.some.inj ((hgoutside ⟨v,hvJ⟩).symm.trans (hv.trans
          (hw.symm.trans (hgoutside ⟨w,hwJ⟩))))
        exact r.valid (show (F.induced J).graph.Adj ⟨v,hvJ⟩ ⟨w,hwJ⟩ from ha)
          (e.injective (Subtype.ext he))
      · obtain ⟨c,hc,hcw⟩ := hcolorA w (hA w hwJ hwy)
        have hd : c = d := Option.some.inj (hcw.symm.trans ((hleft w (hA w hwJ hwy)).symm.trans hw))
        have he := Option.some.inj ((hgoutside ⟨v,hvJ⟩).symm.trans hv)
        exact (Finset.mem_sdiff.mp (e (r ⟨v,hvJ⟩)).property).2 (he.symm ▸ (hd ▸ hc))
      · obtain ⟨c,hc,hcv⟩ := hcolorA v (hA v hvJ hvy)
        have hd : c = d := Option.some.inj (hcv.symm.trans ((hleft v (hA v hvJ hvy)).symm.trans hv))
        have he := Option.some.inj ((hgoutside ⟨w,hwJ⟩).symm.trans hw)
        exact (Finset.mem_sdiff.mp (e (r ⟨w,hwJ⟩)).property).2 (he.symm ▸ (hd ▸ hc))
      · exact φ.proper v w d ha ((hleft v (hA v hvJ hvy)).symm.trans hv)
          ((hleft w (hA w hwJ hwy)).symm.trans hw)
    sizes := by
      intro d
      by_cases hd : d ∈ φ.accessible
      · rw [hclasses d hd]
        exact φ.sizes d
      · have hds : d ≠ φ.small := fun h => hd (h.symm ▸ φ.small_accessible)
        rw [ite_eq_right hds]
        let j := e.symm ⟨d,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hd⟩⟩
        let f : {v // v ∈ J} ↪ F.Vertex := ⟨Subtype.val,Subtype.val_injective⟩
        have he : (e j).val = d := congrArg Subtype.val (e.apply_symm_apply _)
        have hmap : (fiber residualColor j).map f = fiber g (some d) := by
          ext v
          simp only [Finset.mem_map,mem_fiber]
          constructor
          · rintro ⟨w,hw,rfl⟩
            change r w = j at hw
            change g w.val = some d
            rw [hgoutside,hw,he]
          · intro hv
            have hvy : v ≠ y := fun h => by subst v; rw [(hnone y).mpr rfl] at hv; cases hv
            by_cases hvJ : v ∈ J
            · refine ⟨⟨v,hvJ⟩,?_,rfl⟩
              change r ⟨v,hvJ⟩ = j
              exact e.injective (Subtype.ext
                ((Option.some.inj ((hgoutside ⟨v,hvJ⟩).symm.trans hv)).trans he.symm))
            · obtain ⟨c,hc,hcol⟩ := hcolorA v (hA v hvJ hvy)
              exact (hd ((Option.some.inj (hcol.symm.trans
                ((hleft v (hA v hvJ hvy)).symm.trans hv))) ▸ hc)).elim
        rw [← hmap,Finset.card_map]
        exact equal_classes_of_divisible r hr horder j }
  exact ⟨ψ,rfl,rfl,hclasses⟩

/-- A balanced residual recoloring of a coloring of maximum accessibility
keeps the accessible labels and the partition. -/
theorem recolor_residual_keeping_classes (φ : Almost F k s)
    (hmax : ∀ ψ : Almost F k s, ψ.a ≤ φ.a)
    (y : F.Vertex) (hy : y ∈ φ.B)
    (hcol : (F.induced (φ.B.erase y)).Equitable φ.b) :
    ∃ ψ : Almost F k s, ψ.uncolored = y ∧ ψ.accessible = φ.accessible ∧ ψ.A = φ.A ∧
      ψ.small = φ.small ∧ ∀ d ∈ φ.accessible, ψ.cls d = φ.cls d := by
  obtain ⟨ψ,hu,hs,hcls⟩ := φ.recolor_residual_fixed_classes y hy hcol
  have hacc := φ.keep_accessible ψ hs (hmax ψ) (by
    intro c d hd hcd
    have hc : c ∈ φ.accessible := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((Finset.mem_filter.mp hd).2).head hcd⟩
    obtain ⟨hne,w,hw,hm⟩ := hcd
    exact ⟨hne,w,(hcls c hc).symm ▸ hw,fun v hv => hm v ((hcls d hd) ▸ hv)⟩)
  exact ⟨ψ,hu,hacc,Almost.A_of_accessible_classes hacc hcls,hs,hcls⟩

end Almost

namespace State

variable {F : FiniteGraph} {k s : ℕ}

theorem prepare_solo_exchange (hm : Minimal k s F) (S : State F k s)
    (y : F.Vertex) (hy : y ∈ S.φ.B) :
    ∃ ψ : Almost F k s, ψ.uncolored = y ∧ ψ.accessible = S.φ.accessible ∧ ψ.A = S.φ.A := by
  obtain ⟨ψ,hu,hl,hA,_,_⟩ := S.φ.recolor_residual_keeping_classes S.maximal y hy
    (S.balanced_residual hm y hy)
  exact ⟨ψ,hu,hl,hA⟩

end State

namespace Almost

variable {F : FiniteGraph} {k s : ℕ}

theorem solo_of_accessible_degree (φ : Almost F k s) (hm : Minimal k s F)
    (y : F.Vertex) (hy : y ∈ φ.B) (hdeg : (neighbors F φ.A y).card = φ.a)
    (c : Fin k) (hc : c ∈ φ.accessible) :
    ∃! v, v ∈ φ.cls c ∧ F.graph.Adj y v := by
  have hinj : Set.InjOn φ.color (neighbors F φ.A y : Set F.Vertex) := by
    apply Finset.injOn_of_card_image_eq
    rw [φ.residual_neighbor_colors hm y hy,Finset.card_image_of_injective _
      (fun _ _ h => Option.some.inj h)]
    exact hdeg.symm
  obtain ⟨x,hx,ha⟩ := φ.residual_sees hm y hy c hc
  refine ⟨x,⟨hx,ha⟩,?_⟩
  rintro v ⟨hv,hva⟩
  apply hinj (Finset.mem_filter.mpr ⟨φ.cls_sub_A c hc hv,hva⟩)
    (Finset.mem_filter.mpr ⟨φ.cls_sub_A c hc hx,ha⟩)
  have hf (u : F.Vertex) (hu : u ∈ φ.cls c) : φ.color u = some c := by simpa [cls,fiber] using hu
  exact (hf v hv).trans (hf x hx).symm

theorem uncolored_mem_B (φ : Almost F k s) : φ.uncolored ∈ φ.B := by
  simp [B,A,(φ.uncolored_iff _).mpr rfl]

private theorem path_with_avoiding_suffixes {α : Type} (r : α → α → Prop)
    {o c : α} (h : ReflTransGen r c o) :
    ReflTransGen (fun a b => r a b ∧ ReflTransGen (Directed.Avoid r a) b o) c o := by
  let good := fun a b => r a b ∧ ReflTransGen (Directed.Avoid r a) b o
  change ReflTransGen good c o
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b hab _ ih =>
    -- If the good suffix can be reached from a, start there. Otherwise it avoids a.
    by_cases ha : ReflTransGen good a o
    · exact ha
    · have suffix := Directed.avoid_of_no_route good ih ha
      exact ih.head ⟨hab, ReflTransGen.mono (fun _ _ edge => ⟨edge.1, edge.2.1, edge.2.2.1⟩)
        _ _ suffix⟩

/-- Shifting an arc witness away cannot leave the uncolored vertex with
no neighbor in the punctured class. -/
private theorem no_solo_witness (φ : Almost F k s) (hm : Minimal k s F)
    (c d : Fin k) (hcd : c ≠ d) (hbo : ReflTransGen (Directed.Avoid φ.Arc c) d φ.small)
    (w : F.Vertex) (hw : w ∈ φ.cls c)
    (hmiss : ∀ v ∈ φ.cls d, ¬ F.graph.Adj w v)
    (huniq : ∀ x ∈ φ.cls c, F.graph.Adj φ.uncolored x → x = w) : False := by
  have hp : ReflTransGen (fun i j => i ∉ ({c} : Finset (Fin k)) ∧
      j ∉ ({c} : Finset (Fin k)) ∧ φ.Arc i j) d φ.small :=
    ReflTransGen.mono (fun _ _ h => ⟨by simpa using h.1,by simpa using h.2.1,h.2.2⟩)
      _ _ hbo
  obtain ⟨θ,hu,hs,hdsub,hfixed⟩ := φ.expose_raw {c} d (by simpa using hcd.symm) hp
  have hθc := hfixed c (Finset.mem_singleton_self c)
  have hwθ : w ∈ θ.cls c := hθc.symm ▸ hw
  have hcs : c ≠ θ.small := by rw [hs]; exact hcd
  have hmθ : ∀ z ∈ θ.cls θ.small, ¬ F.graph.Adj w z := by
    rw [hs]
    exact fun z hz => hmiss z (hdsub hz)
  let ψ := θ.move c w hcs hwθ hmθ
  obtain ⟨x,hx,hax⟩ := ψ.uncolored_sees hm ψ.small ψ.small_accessible
  change x ∈ (θ.move c w hcs hwθ hmθ).cls c at hx
  rw [θ.move_cls c w hcs hwθ hmθ c,ite_eq_left rfl,hθc] at hx
  change F.graph.Adj θ.uncolored x at hax
  exact (Finset.mem_erase.mp hx).1 (huniq x (Finset.mem_erase.mp hx).2 (hu ▸ hax))

/-- On a route with a suffix avoiding its source, an arc witness cannot be
the unique neighbor of the uncolored vertex in its class. -/
private theorem witness_misses_uncolored (φ : Almost F k s) (hm : Minimal k s F)
    (hdeg : (neighbors F φ.A φ.uncolored).card = φ.a)
    (c d : Fin k) (hcd : c ≠ d) (hbo : ReflTransGen (Directed.Avoid φ.Arc c) d φ.small)
    (w : F.Vertex) (hw : w ∈ φ.cls c)
    (hmiss : ∀ v ∈ φ.cls d, ¬ F.graph.Adj w v) :
    ¬ F.graph.Adj φ.uncolored w := by
  intro ha
  have hda : d ∈ φ.accessible := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ReflTransGen.mono (fun _ _ h => h.2.2) _ _ hbo⟩
  have hca : c ∈ φ.accessible := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ((Finset.mem_filter.mp hda).2).head ⟨hcd,w,hw,hmiss⟩⟩
  obtain ⟨v,_,hv⟩ := φ.solo_of_accessible_degree hm φ.uncolored φ.uncolored_mem_B hdeg c hca
  have huniq (x : F.Vertex) (hx : x ∈ φ.cls c) (hax : F.graph.Adj φ.uncolored x) :
      x = w := (hv x ⟨hx,hax⟩).trans (hv w ⟨hw,ha⟩).symm
  exact φ.no_solo_witness hm c d hcd hbo w hw hmiss huniq

/-- Swap the uncolored vertex with its unique neighbor of a given color. -/
def exchange (φ : Almost F k s) (x : F.Vertex) (c : Fin k) (hx : x ∈ φ.cls c)
    (hsolo : ∀ v ∈ φ.cls c, F.graph.Adj φ.uncolored v → v = x) : Almost F k s := by
  let e := Equiv.swap x φ.uncolored
  have hc : φ.color x = some c := by simpa [cls,fiber] using hx
  have hn : φ.color φ.uncolored = none := (φ.uncolored_iff _).mpr rfl
  refine ⟨φ.color ∘ e,x,φ.small,?_,?_,?_⟩
  · intro v
    rw [Function.comp_apply,φ.uncolored_iff,← show e x = φ.uncolored by simp [e]]
    exact e.injective.eq_iff
  · intro v w d ha hv hw
    change φ.color (e v) = some d at hv
    change φ.color (e w) = some d at hw
    have ex (u : F.Vertex) (hu : u ≠ x) (huy : u ≠ φ.uncolored) : e u = u :=
      Equiv.swap_apply_of_ne_of_ne hu huy
    have hvx : v ≠ x := by intro he; subst v; simp [e,hn] at hv
    have hwx : w ≠ x := by intro he; subst w; simp [e,hn] at hw
    by_cases hvy : v = φ.uncolored <;> by_cases hwy : w = φ.uncolored
    · exact ha.ne (hvy.trans hwy.symm)
    · have he : d = c := by subst v; simpa [e,hc] using hv.symm
      subst d
      rw [ex w hwx hwy] at hw
      exact hwx (hsolo w (by simpa [cls,fiber] using hw) (hvy ▸ ha))
    · have he : d = c := by subst w; simpa [e,hc] using hw.symm
      subst d
      rw [ex v hvx hvy] at hv
      exact hvx (hsolo v (by simpa [cls,fiber] using hv) (hwy ▸ ha.symm))
    · exact φ.proper v w d ha ((ex v hvx hvy) ▸ hv) ((ex w hwx hwy) ▸ hw)
  · intro d
    have hf : (fiber (φ.color ∘ e) (some d)).map e.toEmbedding = fiber φ.color (some d) := by
      ext v
      simp only [Finset.mem_map,fiber,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact hw
      · intro hv
        exact ⟨e.symm v,by simpa using hv, e.apply_symm_apply v⟩
    have hsize := φ.sizes d
    rwa [← hf,Finset.card_map] at hsize

theorem exchange_class_of_other (φ : Almost F k s) (x : F.Vertex) (d i : Fin k)
    (hx : x ∈ φ.cls d) (hi : i ≠ d)
    (hsolo : ∀ v ∈ φ.cls d, F.graph.Adj φ.uncolored v → v = x) :
    (φ.exchange x d hx hsolo).cls i = φ.cls i := by
  ext v
  change v ∈ fiber (φ.color ∘ Equiv.swap x φ.uncolored) (some i) ↔ v ∈ φ.cls i
  have hc : φ.color x = some d := by simpa [cls,fiber] using hx
  have hnone := (φ.uncolored_iff _).mpr rfl
  by_cases hv : v = x
  · subst v
    simp [cls,fiber,hnone,hc,hi.symm]
  · by_cases hvu : v = φ.uncolored
    · subst v
      simp [cls,fiber,hnone,hc,hi.symm]
    · simp [cls,fiber,Equiv.swap_apply_of_ne_of_ne hv hvu]

theorem exchange_class (φ : Almost F k s) (x : F.Vertex) (d : Fin k)
    (hx : x ∈ φ.cls d)
    (hsolo : ∀ v ∈ φ.cls d, F.graph.Adj φ.uncolored v → v = x) :
    (φ.exchange x d hx hsolo).cls d = insert φ.uncolored ((φ.cls d).erase x) := by
  ext v
  change v ∈ fiber (φ.color ∘ Equiv.swap x φ.uncolored) (some d) ↔ _
  have hc : φ.color x = some d := by simpa [cls,fiber] using hx
  have hnone := (φ.uncolored_iff _).mpr rfl
  have hn : x ≠ φ.uncolored := fun h => by rw [h,hnone] at hc; cases hc
  by_cases hv : v = x
  · subst v
    simp [cls,fiber,hnone,hn]
  · by_cases hvu : v = φ.uncolored
    · subst v
      simp [cls,fiber,hc]
    · simp [cls,fiber,Equiv.swap_apply_of_ne_of_ne hv hvu,hv,hvu]

/-- This records the accessibility part of Lemma 3.4(i) for a saturated
uncolored vertex. The witness argument uses simple routes to the small class. -/
theorem exchange_solo (φ : Almost F k s) (hm : Minimal k s F)
    (hmax : ∀ ψ : Almost F k s, ψ.a ≤ φ.a)
    (hdeg : (neighbors F φ.A φ.uncolored).card = φ.a)
    (x : F.Vertex) (hx : x ∈ neighbors F φ.A φ.uncolored) :
    ∃ ψ : Almost F k s, ψ.uncolored = x ∧ ψ.accessible = φ.accessible ∧
      ψ.A = (insert φ.uncolored φ.A).erase x ∧ ψ.color φ.uncolored = φ.color x ∧
      ∀ v, v ≠ x → v ≠ φ.uncolored → ψ.color v = φ.color v := by
  obtain ⟨hxA,hya⟩ := Finset.mem_filter.mp hx
  obtain ⟨c,hca,hxc⟩ := (Finset.mem_filter.mp hxA).2
  have hxc' : x ∈ φ.cls c := by simpa [cls,fiber] using hxc
  have hsolo : ∀ v ∈ φ.cls c, F.graph.Adj φ.uncolored v → v = x := by
    obtain ⟨w,_,hw⟩ := φ.solo_of_accessible_degree hm φ.uncolored φ.uncolored_mem_B hdeg c hca
    exact fun v hv ha => (hw v ⟨hv,ha⟩).trans (hw x ⟨hxc',hya⟩).symm
  let ψ := φ.exchange x c hxc' hsolo
  have hnone : φ.color φ.uncolored = none := (φ.uncolored_iff _).mpr rfl
  have hnew : ψ.color φ.uncolored = φ.color x :=
    congrArg φ.color (Equiv.swap_apply_right x φ.uncolored)
  have hoff (v : F.Vertex) (hvx : v ≠ x) (hvy : v ≠ φ.uncolored) : ψ.color v = φ.color v :=
    congrArg φ.color (Equiv.swap_apply_of_ne_of_ne hvx hvy)
  have hψnone : ψ.color x = none := (ψ.uncolored_iff x).mpr rfl
  have hsubset : φ.accessible ⊆ ψ.accessible := by
    intro d hd
    have hp := path_with_avoiding_suffixes φ.Arc (Finset.mem_filter.mp hd).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    apply ReflTransGen.mono _ _ _ hp
    rintro i j ⟨⟨hij,w,hw,hmw⟩,hjo⟩
    have hmiss := φ.witness_misses_uncolored hm hdeg i j hij hjo w hw hmw
    have hwx : w ≠ x := fun h => hmiss (h.symm ▸ hya)
    have hwcol : φ.color w = some i := by simpa [cls,fiber] using hw
    have hwy : w ≠ φ.uncolored := fun h => by rw [h,hnone] at hwcol; cases hwcol
    refine ⟨hij,w,by simpa [cls,fiber,hoff w hwx hwy] using hwcol,?_⟩
    intro v hv ha
    have hvcol : ψ.color v = some j := by simpa [cls,fiber] using hv
    have hvx : v ≠ x := fun h => by rw [h,hψnone] at hvcol; cases hvcol
    by_cases hvy : v = φ.uncolored
    · exact hmiss (hvy ▸ ha.symm)
    · apply hmw v _ ha
      rw [hoff v hvx hvy] at hvcol
      simpa [cls,fiber] using hvcol
  have hacc : ψ.accessible = φ.accessible := (Finset.eq_of_subset_of_card_le hsubset (hmax ψ)).symm
  refine ⟨ψ,rfl,hacc,?_,hnew,hoff⟩
  ext v
  simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,hacc]
  by_cases hvx : v = x
  · subst v
    simp [hψnone]
  by_cases hvy : v = φ.uncolored
  · subst v
    simp only [hnew,hxc,Option.some.injEq,Finset.mem_erase,Finset.mem_insert,true_or,and_true]
    exact iff_of_true ⟨c,hca,rfl⟩ hvx
  · simp [hoff v hvx hvy,hvx,hvy]

/-- The terminal-class case of the solo exchange. The old routes from all
other accessible classes avoid the exchanged class and remain available. -/
theorem exchange_terminal_solo (φ : Almost F k s) (hm : Minimal k s F)
    (hmax : ∀ ψ : Almost F k s, ψ.a ≤ φ.a)
    (c : Fin k) (hc : φ.Terminal c) (x : F.Vertex) (hx : x ∈ φ.cls c)
    (hsolo : ∀ v ∈ φ.cls c, F.graph.Adj φ.uncolored v → v = x) :
    ∃ ψ : Almost F k s, ψ.uncolored = x ∧ ψ.accessible = φ.accessible ∧ ψ.Terminal c ∧
      ψ.cls c = insert φ.uncolored ((φ.cls c).erase x) ∧
      (∀ d ≠ c, ψ.cls d = φ.cls d) ∧ ψ.B = insert x (φ.B.erase φ.uncolored) ∧
      x ∉ φ.movable c := by
  have himm : x ∉ φ.movable c := by
    intro hxM
    obtain ⟨_,d,hd,hdc,hmx⟩ := Finset.mem_filter.mp hxM
    exact φ.no_solo_witness hm c d hdc.symm (hc.2.2 d hd hdc) x hx hmx hsolo
  let ψ := φ.exchange x c hx hsolo
  have hxc : φ.color x = some c := by simpa [cls,fiber] using hx
  have hnew : ψ.color φ.uncolored = some c :=
    (congrArg φ.color (Equiv.swap_apply_right x φ.uncolored)).trans hxc
  have hoff (v : F.Vertex) (hvx : v ≠ x) (hvy : v ≠ φ.uncolored) : ψ.color v = φ.color v :=
    congrArg φ.color (Equiv.swap_apply_of_ne_of_ne hvx hvy)
  have hψnone : ψ.color x = none := (ψ.uncolored_iff x).mpr rfl
  have hcls : ψ.cls c = insert φ.uncolored ((φ.cls c).erase x) :=
    φ.exchange_class x c hx hsolo
  have hother (d : Fin k) (hd : d ≠ c) : ψ.cls d = φ.cls d :=
    φ.exchange_class_of_other x c d hx hd hsolo
  have hpath (d : Fin k) (hd : d ∈ φ.accessible) (hdc : d ≠ c) :
      ReflTransGen (Directed.Avoid ψ.Arc c) d ψ.small :=
    ReflTransGen.mono (fun i j h => by
      obtain ⟨hi,hj,hne,w,hw,hm⟩ := h
      refine ⟨hi,hj,hne,w,(hother i hi).symm ▸ hw,?_⟩
      rw [hother j hj]
      exact hm) _ _ (hc.2.2 d hd hdc)
  have hdψ (d : Fin k) (hd : d ∈ φ.accessible) (hdc : d ≠ c) : d ∈ ψ.accessible :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,ReflTransGen.mono (fun _ _ h => h.2.2) _ _
      (hpath d hd hdc)⟩
  have hcψ : c ∈ ψ.accessible := by
    obtain ⟨d,hdc,hcd,hp⟩ := Directed.first_avoiding_source φ.Arc
      (Finset.mem_filter.mp hc.1).2 hc.2.1
    have hd : d ∈ φ.accessible := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ReflTransGen.mono (fun _ _ h => h.2.2) _ _ hp⟩
    obtain ⟨hne,w,hw,hm⟩ := hcd
    have hwx : w ≠ x := fun he => himm (Finset.mem_filter.mpr ⟨he ▸ hw,d,hd,hdc,he ▸ hm⟩)
    have ha : ψ.Arc c d := ⟨hne,w,by
      rw [hcls]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwx,hw⟩),by
      rw [hother d hdc]
      exact hm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp (hdψ d hd hdc)).2).head ha⟩
  have hsub : φ.accessible ⊆ ψ.accessible := by
    intro d hd
    by_cases he : d = c
    · exact he.symm ▸ hcψ
    · exact hdψ d hd he
  have hacc := (Finset.eq_of_subset_of_card_le hsub (hmax ψ)).symm
  have hterm : ψ.Terminal c := ⟨hcψ,hc.2.1,fun d hd hdc => hpath d (hacc ▸ hd) hdc⟩
  have hB : ψ.B = insert x (φ.B.erase φ.uncolored) := by
    ext v
    simp only [B,A,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,hacc,
      Finset.mem_insert,Finset.mem_erase]
    by_cases hvx : v = x
    · subst v
      simp [hψnone]
    by_cases hvy : v = φ.uncolored
    · subst v
      simp [hnew,hvx,hc.1]
    · simp [hoff v hvx hvy,hvx,hvy]
  exact ⟨ψ,rfl,hacc,hterm,hcls,hother,hB,himm⟩

end Almost

end
end ChenLihWu.Certificate
