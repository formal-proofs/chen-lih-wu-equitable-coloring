module

public import Certificate.ArcBiclique
public import Certificate.BicliqueParity
public import Certificate.FamilyBiclique

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open Relation
open scoped BigOperators

namespace Directed

private inductive Steps {α : Type} (r : α → α → Prop) : ℕ → α → α → Prop
  | refl (a : α) : Steps r 0 a a
  | head {n a b z} : r a b → Steps r n b z → Steps r (n+1) a z

private theorem Steps.ofReach {α : Type} {r : α → α → Prop} {a b : α} (h : ReflTransGen r a b) :
    ∃ n, Steps r n a b := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0,.refl _⟩
  | head hab _ ih => obtain ⟨n,hn⟩ := ih; exact ⟨n+1,.head hab hn⟩

private theorem Steps.reach {α : Type} {r : α → α → Prop} {n a b} (h : Steps r n a b) :
    ReflTransGen r a b := by
  induction h with
  | refl => exact .refl
  | head ha _ ih => exact ih.head ha

private theorem Steps.first {α : Type} {r : α → α → Prop} {n a b} (h : Steps r n a b)
    (hne : a ≠ b) : ∃ m d, n = m + 1 ∧ r a d ∧ Steps r m d b := by
  cases h with
  | refl => exact (hne rfl).elim
  | head ha ht => exact ⟨_,_,rfl,ha,ht⟩

private theorem Steps.avoid_short {α : Type} {r : α → α → Prop} {d : α} {n a b} (h : Steps r n a b)
    (hn : ∀ m ≤ n, ¬ Steps r m d b) : ReflTransGen (Avoid r d) a b := by
  induction h with
  | refl => exact .refl
  | @head n a c b hac hcb ih =>
    have had : a ≠ d := fun he => hn (n+1) le_rfl (he ▸ Steps.head hac hcb)
    have hcd : c ≠ d := fun he => hn n (by omega) (he ▸ hcb)
    exact (ih (fun m hm => hn m (by omega))).head ⟨had,hcd,hac⟩

private theorem restrict_to_reaching {α : Type} {r : α → α → Prop} {a d b : α}
    (h : ReflTransGen (Avoid r d) a b) :
    ReflTransGen (fun i j => ReflTransGen r i b ∧ ReflTransGen r j b ∧ Avoid r d i j) a b := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a c hac hcb ih =>
    have hc : ReflTransGen r c b := ReflTransGen.mono (fun _ _ h => h.2.2) _ _ hcb
    exact ih.head ⟨hc.head hac.2.2,hc,hac⟩

end Directed

namespace State.ArcSide.Biclique

variable {F : FiniteGraph} {k s : ℕ} {S : State F k s} {D : S.ArcSide} (W : D.Biclique)

private theorem selected_label (x : F.Vertex) (hx : x ∈ W.selected) :
    ∃ c ∈ D.labels, x ∈ S.φ.cls c := by
  have h := Finset.mem_sdiff.mp (W.selected_sub hx)
  have hside := Finset.mem_of_mem_erase h.1
  exact (S.φ.mem_verticesOfColors D.labels x).mp ((Finset.mem_union.mp hside).resolve_left h.2)

private theorem labels_card (W : D.Biclique) : D.labels.card = S.φ.b + 1 := by
  have h := S.φ.card_of_singleton_and_pairs D.source_mem W.selected_label W.counts
  rw [W.selected_card] at h
  omega

private theorem selected_full_classes : ∀ c ∈ D.labels, ∃ x ∈ W.selected, x ∈ S.φ.cls c := by
  intro c hc
  have h := W.counts c hc
  have hp : 0 < (S.φ.cls c ∩ W.selected).card := by split at h <;> omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
  exact ⟨x,(Finset.mem_inter.mp hx).2,(Finset.mem_inter.mp hx).1⟩

private theorem independent_selected : Independent F W.selected := by
  intro x hx y hy ha
  have hys := (Finset.mem_sdiff.mp (W.selected_sub hy)).1
  have hyN : y ∈ neighbors F D.side x := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hys,ha⟩
  exact (Finset.mem_sdiff.mp (W.selected_sub hy)).2 (W.residual_sub (W.selected_neighbors x hx ▸ hyN))

private theorem independent_residual : Independent F W.residual := by
  intro x hx y hy ha
  have hyN : y ∈ neighbors F D.side x := Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (W.residual_sub hy),ha⟩
  exact (Finset.mem_sdiff.mp (W.selected_sub (W.residual_neighbors x hx ▸ hyN))).2 (W.residual_sub hy)

private theorem complete {x y : F.Vertex} (hx : x ∈ W.selected) (hy : y ∈ W.residual) : F.graph.Adj x y :=
  (Finset.mem_filter.mp ((W.selected_neighbors x hx).symm ▸ hy)).2

private def distance (c : Fin k) : ℕ :=
  if h : ∃ n, Directed.Steps S.φ.Arc n c S.φ.small then Nat.find h else 0

private theorem distance_spec {c : Fin k} (hc : c ∈ S.φ.accessible) :
    Directed.Steps S.φ.Arc (distance (S := S) c) c S.φ.small := by
  have h := Directed.Steps.ofReach (Finset.mem_filter.mp hc).2
  simpa only [distance,dite_eq_left h] using Nat.find_spec h

private theorem distance_le {n : ℕ} {c : Fin k} (h : Directed.Steps S.φ.Arc n c S.φ.small) :
    distance (S := S) c ≤ n := by
  have he : ∃ m, Directed.Steps S.φ.Arc m c S.φ.small := ⟨n,h⟩
  simpa only [distance,dite_eq_left he] using Nat.find_min' he h

private theorem first_arc (c : Fin k) (hc : c ∈ S.φ.accessible) (hcs : c ≠ S.φ.small) :
    ∃ d ∈ S.φ.accessible, ∃ x ∈ S.φ.cls c,
      (∀ z ∈ S.φ.cls d, ¬ F.graph.Adj x z) ∧ c ≠ d ∧ distance (S := S) d < distance (S := S) c ∧
      ReflTransGen (fun i j => i ∈ S.φ.accessible ∧ j ∈ S.φ.accessible ∧ i ≠ c ∧ j ≠ c ∧ S.φ.Arc i j)
        d S.φ.small := by
  obtain ⟨n,d,hn,harc,htail⟩ := (distance_spec hc).first hcs
  obtain ⟨hne,x,hx,hmx⟩ := harc
  have hlt : distance (S := S) d < distance (S := S) c := by
    have := distance_le htail
    omega
  have havoid := htail.avoid_short (d := c) (fun m hm h => by
    have := distance_le h
    omega)
  have hd : d ∈ S.φ.accessible := Finset.mem_filter.mpr ⟨Finset.mem_univ _,htail.reach⟩
  have hroute : ReflTransGen (fun i j => i ∈ S.φ.accessible ∧ j ∈ S.φ.accessible ∧
      Directed.Avoid S.φ.Arc c i j) d S.φ.small := by
    apply ReflTransGen.mono _ _ _ (Directed.restrict_to_reaching havoid)
    rintro a b ⟨ha,hb,hab⟩
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,hab⟩
  exact ⟨d,hd,x,hx,hmx,hne,hlt,hroute⟩

private theorem exterior_solo (hm : Minimal k s F) {y : F.Vertex} (hy : y ∈ W.residual)
    (c : Fin k) (hc : c ∈ S.φ.accessible) (hco : c ∉ D.labels) :
    (neighbors F (S.φ.cls c) y).card = 1 := by
  have hsize : W.selected.card = S.φ.b + D.labels.card := by
    rw [W.selected_card,W.labels_card]
    omega
  exact (S.neighbor_partition_at_biclique hm D.labels D.accessible W.selected hsize
    W.selected_label y (W.residual_sub hy) (fun _ hx => (W.complete hx hy).symm)).2.1
    c (Finset.mem_sdiff.mpr ⟨hc,hco⟩)

/-- Freeze the source and the inaccessible colors while exposing the next
class. A first witness with a solo residual neighbor would complete the coloring. -/
private theorem route_witness_misses_residual (hm : Minimal k s F) {c d : Fin k}
    (hc : c ∈ S.φ.accessible) (hco : c ∉ D.labels) (hd : d ∈ S.φ.accessible) (hcd : c ≠ d)
    {x : F.Vertex} (hx : x ∈ S.φ.cls c) (hmx : ∀ z ∈ S.φ.cls d, ¬ F.graph.Adj x z)
    (hpath : ReflTransGen (fun i j => i ∈ S.φ.accessible ∧ j ∈ S.φ.accessible ∧ i ≠ c ∧
      j ≠ c ∧ S.φ.Arc i j) d S.φ.small) {y : F.Vertex} (hy : y ∈ W.residual) : ¬ F.graph.Adj x y := by
  classical
  let P := insert c (Finset.univ \ S.φ.accessible)
  have hdP : d ∉ P := by simp [P,hcd.symm,hd]
  have hr : ReflTransGen (fun i j => i ∉ P ∧ j ∉ P ∧ S.φ.Arc i j) d S.φ.small := by
    apply ReflTransGen.mono _ _ _ hpath
    rintro a b ⟨ha,hb,hac,hbc,hab⟩
    exact ⟨by simp [P,ha,hac],by simp [P,hb,hbc],hab⟩
  obtain ⟨ψ,hu,hs,hsub,hfix⟩ := S.φ.expose_raw P d hdP hr
  have hcψ : c ≠ ψ.small := hs.symm ▸ hcd
  have hxψ : x ∈ ψ.cls c := (hfix c (Finset.mem_insert_self _ _)).symm ▸ hx
  have hmψ : ∀ z ∈ ψ.cls ψ.small, ¬ F.graph.Adj x z := by rw [hs]; exact fun z hz => hmx z (hsub hz)
  let χ := ψ.move c x hcψ hxψ hmψ
  have hf : S.φ.FixedExterior χ := ⟨hu,fun a ha => by
    have hac : a ≠ c := fun h => ha (h.symm ▸ hc)
    have had : a ≠ ψ.small := fun h => ha ((h.trans hs).symm ▸ hd)
    rw [show χ.cls a = ψ.cls a by dsimp [χ]; rw [ψ.move_cls,ite_eq_right hac,ite_eq_right had]]
    exact hfix a (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ha⟩))⟩
  intro ha
  apply hm.bad (S.fill_fixed_side hm χ hf hc y (W.residual_sub hy) ?_)
  intro z hz hzA
  change z ∈ (ψ.move c x hcψ hxψ hmψ).cls c at hz
  rw [ψ.move_cls,ite_eq_left rfl,hfix c (Finset.mem_insert_self _ _)] at hz
  have hn := W.exterior_solo hm hy c hc hco
  have he := Finset.card_le_one.mp (le_of_eq hn) z
    (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hz,hzA⟩) x (Finset.mem_filter.mpr ⟨hx,ha.symm⟩)
  exact (Finset.mem_erase.mp hz).1 he

/-- Preparation of Corollary 5.2. Use the raw distinguished move, restrict
the accessible colors to the biclique complement, and give the residual
remainder the old inaccessible palette. The routes use the original coloring. -/
theorem parity_preparation (W : D.Biclique) (hm : Minimal k s F) : Nonempty (BicliqueParity F k s) := by
  classical
  let I := Finset.univ \ S.φ.accessible
  let E := S.φ.accessible \ D.labels
  let J := D.labels ∪ I
  let R := S.φ.B \ W.residual
  let ψ := S.φ.move D.source D.witness D.source_full D.witness_mem D.misses_small
  have hI : I.card = S.φ.b := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S.φ.accessible)
    have ha := S.φ.a_add_b
    change I.card + S.φ.a = _ at h
    rw [Finset.card_univ,Fintype.card_fin] at h
    omega
  have hD : Disjoint D.labels I := Finset.disjoint_left.mpr
    (fun a ha hb => (Finset.mem_sdiff.mp hb).2 (D.accessible ha))
  have hJc : J.card = 2 * S.φ.b + 1 := by
    rw [show J = D.labels ∪ I from rfl,Finset.card_union_of_disjoint hD,W.labels_card,hI]
    omega
  have hb := S.residual_pos
  have h₂ : 2 ≤ s := by
    have h := Finset.card_le_card W.residual_sub
    rw [W.residual_card,S.φ.B_card] at h
    by_contra! hn
    have he : s = 0 ∨ s = 1 := by omega
    rcases he with he | he <;> simp [he] at h <;> omega
  have hR : R.card = S.φ.b * (s - 2) := by
    change (S.φ.B \ W.residual).card = _
    rw [Finset.card_sdiff_of_subset W.residual_sub,S.φ.B_card,W.residual_card,Nat.mul_sub_left_distrib]
    omega
  let e : I ≃ Fin S.φ.b := Fintype.equivOfCardEq (by rw [Fintype.card_coe,hI,Fintype.card_fin])
  obtain ⟨g,hg⟩ := W.balanced_remainder
  have hGR : Fintype.card (F.induced R).Vertex = S.φ.b * (s - 2) := by
    change Fintype.card R = _
    rw [Fintype.card_coe,hR]
  let colorR : R → Fin S.φ.b := g
  have hG (a : Fin S.φ.b) : (fiber colorR a).card = s - 2 :=
    equal_classes_of_divisible g hg hGR a
  let Bclass (c : I) : Finset F.Vertex := (fiber colorR (e c)).image Subtype.val
  have hBmem (c : I) (z : F.Vertex) : z ∈ Bclass c ↔ ∃ hz : z ∈ R, g ⟨z,hz⟩ = e c := by
    change z ∈ (fiber colorR (e c)).image Subtype.val ↔ _
    constructor
    · intro hz
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨u.property,by simpa only [fiber,Finset.mem_filter,Finset.mem_univ,true_and] using hu⟩
    · rintro ⟨hz,he⟩
      exact Finset.mem_image.mpr ⟨⟨z,hz⟩,
        by simpa only [fiber,Finset.mem_filter,Finset.mem_univ,true_and] using he,rfl⟩
  have hframe : S.φ.FixedExterior ψ := ⟨rfl,fun c hc => by
    have hcs : c ≠ D.source := fun he => hc (he.symm ▸ D.accessible D.source_mem)
    have hcz : c ≠ S.φ.small := fun he => hc (he.symm ▸ S.φ.small_accessible)
    change (S.φ.move D.source D.witness D.source_full D.witness_mem D.misses_small).cls c = _
    rw [S.φ.move_cls,ite_eq_right hcs,ite_eq_right hcz]⟩
  let C (c : Fin k) : Finset F.Vertex := if h : c ∈ S.φ.accessible then ψ.cls c \ W.selected
    else Bclass ⟨c,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hCA (c : Fin k) (hc : c ∈ S.φ.accessible) : C c = ψ.cls c \ W.selected := dite_eq_left hc
  have hCI (c : Fin k) (hc : c ∈ I) : C c = Bclass ⟨c,hc⟩ := dite_eq_right (Finset.mem_sdiff.mp hc).2
  have hCover (z : F.Vertex) : (∃ c, z ∈ C c) ↔ z ∉ W.selected ∪ W.residual := by
    constructor
    · rintro ⟨c,hz⟩
      by_cases hc : c ∈ S.φ.accessible
      · rw [hCA c hc] at hz
        obtain ⟨hzC,hzX⟩ := Finset.mem_sdiff.mp hz
        exact fun h => (Finset.mem_union.mp h).elim hzX (fun hzQ =>
          (Finset.mem_sdiff.mp (W.residual_sub hzQ)).2 (Almost.frame_class_sub hframe c hc hzC))
      · let d : I := ⟨c,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hc⟩⟩
        have hR := ((hBmem d z).mp (hCI c d.property ▸ hz)).1
        obtain ⟨hzB,hzQ⟩ := Finset.mem_sdiff.mp hR
        exact fun h => (Finset.mem_union.mp h).elim
          (fun hzX => (Finset.mem_sdiff.mp (W.selected_sub hzX)).2 hzB) hzQ
    · intro hz
      have hzX : z ∉ W.selected := fun h => hz (Finset.mem_union_left _ h)
      have hzQ : z ∉ W.residual := fun h => hz (Finset.mem_union_right _ h)
      by_cases hzB : z ∈ S.φ.B
      · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨hzB,hzQ⟩
        let c : I := e.symm (g ⟨z,hzR⟩)
        exact ⟨c.val,(hCI c.val c.property).symm ▸ (hBmem c z).mpr ⟨hzR,(e.apply_symm_apply _).symm⟩⟩
      · have hzA : z ∈ S.φ.A := by simpa [Almost.B] using hzB
        obtain ⟨hcol,hca⟩ := Almost.frame_colored hframe z hzA
        exact ⟨_,(hCA _ hca).symm ▸ Finset.mem_sdiff.mpr ⟨by simpa [Almost.cls,fiber] using hcol,hzX⟩⟩
  have hsubA (c : Fin k) (hc : c ∈ S.φ.accessible) : C c ⊆ S.φ.A := by
    rw [hCA c hc]
    exact Finset.sdiff_subset.trans (Almost.frame_class_sub hframe c hc)
  have hsubB (c : Fin k) (hc : c ∈ I) : C c ⊆ R := fun z hz =>
    ((hBmem ⟨c,hc⟩ z).mp (hCI c hc ▸ hz)).1
  let P : ClassPartition F k := {
    cls := C
    independent := fun c => by
      intro x hx z hz ha
      by_cases hc : c ∈ S.φ.accessible
      · rw [hCA c hc] at hx hz
        exact ψ.cls_independent c x (Finset.mem_sdiff.mp hx).1 z (Finset.mem_sdiff.mp hz).1 ha
      · let d : I := ⟨c,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hc⟩⟩
        obtain ⟨hxR,hgx⟩ := (hBmem d x).mp (hCI c d.property ▸ hx)
        obtain ⟨hzR,hgz⟩ := (hBmem d z).mp (hCI c d.property ▸ hz)
        exact g.valid (show (F.induced R).graph.Adj ⟨x,hxR⟩ ⟨z,hzR⟩ from ha) (hgx.trans hgz.symm)
    disjoint := fun {c d} hcd => by
      apply Finset.disjoint_left.mpr
      intro z hc hd
      by_cases hca : c ∈ S.φ.accessible <;> by_cases hda : d ∈ S.φ.accessible
      · rw [hCA c hca] at hc
        rw [hCA d hda] at hd
        exact hcd (ψ.classes_eq_of_mem (Finset.mem_sdiff.mp hc).1 (Finset.mem_sdiff.mp hd).1)
      · have hz := hsubB d (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hda⟩) hd
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).2 (hsubA c hca hc)
      · have hz := hsubB c (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hca⟩) hc
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).2 (hsubA d hda hd)
      · let a : I := ⟨c,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hca⟩⟩
        let b : I := ⟨d,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hda⟩⟩
        obtain ⟨hr,hg1⟩ := (hBmem a z).mp (hCI c a.property ▸ hc)
        obtain ⟨hr',hg2⟩ := (hBmem b z).mp (hCI d b.property ▸ hd)
        exact hcd (congrArg Subtype.val (e.injective (hg1.symm.trans hg2))) }
  have hused : P.used = Finset.univ \ (W.selected ∪ W.residual) := by
    ext z
    rw [P.mem_used,hCover z]
    simp
  have hJS (c : Fin k) : c ∉ J ↔ c ∈ E := by
    simp [J,I,E,and_comm]
  have hQE (c : Fin k) (hc : c ∈ E) : C c = ψ.cls c := by
    obtain ⟨hcA,hcL⟩ := Finset.mem_sdiff.mp hc
    rw [hCA c hcA]
    apply Finset.sdiff_eq_self_of_disjoint
    apply Finset.disjoint_left.mpr
    intro z hzC hzX
    obtain ⟨a,ha,hza⟩ := W.selected_label z hzX
    have hzw : z ≠ D.witness := (Finset.mem_erase.mp (Finset.mem_sdiff.mp (W.selected_sub hzX)).1).1
    have hcolor : ψ.color z = S.φ.color z := by simp [ψ,Almost.move,Almost.moveColor,hzw]
    have hzc : z ∈ S.φ.cls c := by simpa [Almost.cls,fiber,hcolor] using hzC
    exact hcL ((S.φ.classes_eq_of_mem hza hzc) ▸ ha)
  have hmoveX (c : Fin k) : ψ.cls c ∩ W.selected = S.φ.cls c ∩ W.selected := by
    ext z
    simp only [Finset.mem_inter]
    have h (hz : z ∈ W.selected) : ψ.color z = S.φ.color z := by
      have hn := (Finset.mem_erase.mp (Finset.mem_sdiff.mp (W.selected_sub hz)).1).1
      simp [ψ,Almost.move,Almost.moveColor,hn]
    exact ⟨fun ⟨ha,hb⟩ => ⟨by simpa [Almost.cls,fiber,h hb] using ha,hb⟩,
      fun ⟨ha,hb⟩ => ⟨by simpa [Almost.cls,fiber,h hb] using ha,hb⟩⟩
  have hsize (c : Fin k) : (C c).card + (if c ∈ J then 2 else 0) = s := by
    by_cases hcA : c ∈ S.φ.accessible
    · by_cases hcD : c ∈ D.labels
      · have hcJ : c ∈ J := Finset.mem_union_left _ hcD
        rw [hCA c hcA,ite_eq_left hcJ]
        have hsum := Finset.card_sdiff_add_card_eq_card
          (Finset.inter_subset_left : ψ.cls c ∩ W.selected ⊆ ψ.cls c)
        rw [show ψ.cls c \ (ψ.cls c ∩ W.selected) = ψ.cls c \ W.selected by ext z; simp,
          hmoveX,W.counts c hcD] at hsum
        have hs : (ψ.cls c).card = if c = D.source then s - 1 else s := ψ.sizes c
        by_cases he : c = D.source
        · rw [ite_eq_left he] at hsum hs
          omega
        · rw [ite_eq_right he] at hsum hs
          omega
      · have hcE : c ∈ E := Finset.mem_sdiff.mpr ⟨hcA,hcD⟩
        have hcs : c ≠ D.source := fun he => hcD (he.symm ▸ D.source_mem)
        rw [hQE c hcE,ite_eq_right ((hJS c).mpr hcE)]
        simpa [Almost.cls,ψ,hcs] using ψ.sizes c
    · have hcI : c ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hcA⟩
      rw [hCI c hcI,ite_eq_left (Finset.mem_union_right D.labels hcI : c ∈ J)]
      change ((fiber colorR (e ⟨c,hcI⟩)).image Subtype.val).card + 2 = s
      rw [Finset.card_image_of_injective _ Subtype.val_injective,hG]
      omega
  have hTiny (c : Fin k) (hc : c ∈ J) : C c ⊆ D.side \ (W.selected ∪ W.residual) := by
    intro z hz
    refine Finset.mem_sdiff.mpr ⟨?_,(hCover z).mp ⟨c,hz⟩⟩
    rcases Finset.mem_union.mp hc with hcD | hcI
    · rw [hCA c (D.accessible hcD)] at hz
      have hcls : ψ.cls c ⊆ S.φ.cls c := by
        change (S.φ.move D.source D.witness D.source_full D.witness_mem D.misses_small).cls c ⊆ _
        rw [S.φ.move_cls]
        by_cases he : c = D.source
        · rw [ite_eq_left he]
          subst c
          exact Finset.erase_subset _ _
        · have hsmall : c ≠ S.φ.small := fun h => D.full (h ▸ hcD)
          rw [ite_eq_right he,ite_eq_right hsmall]
      exact D.cls_sub_side hcD (hcls (Finset.mem_sdiff.mp hz).1)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp (hsubB c hcI hz)).1
  have hTinyMiss (c : Fin k) (hc : c ∈ J) (x : F.Vertex) (hx : x ∈ W.selected ∪ W.residual)
      (z : F.Vertex) (hz : z ∈ C c) : ¬ F.graph.Adj x z := by
    intro ha
    obtain ⟨hzS,hzW⟩ := Finset.mem_sdiff.mp (hTiny c hc hz)
    have hzN : z ∈ neighbors F D.side x := Finset.mem_filter.mpr ⟨hzS,ha⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hzW (Finset.mem_union_right _ (W.selected_neighbors x hx ▸ hzN))
    · exact hzW (Finset.mem_union_left _ (W.residual_neighbors x hx ▸ hzN))
  obtain ⟨t₀,ht₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have hE : E.Nonempty := ⟨S.φ.small,Finset.mem_sdiff.mpr ⟨S.φ.small_accessible,D.full⟩⟩
  have hchoose (c : E) : ∃ d : Fin k, ∃ v : F.Vertex,
      d ∈ S.φ.accessible ∧ c.val ≠ d ∧ v ∈ C c.val ∧
      (d ∈ E → distance (S := S) d < distance (S := S) c.val) ∧
      (∀ z ∈ S.φ.cls d, ¬ F.graph.Adj v z) ∧
      (∀ y ∈ W.residual, ¬ F.graph.Adj v y) ∧
      (c.val = S.φ.small → v = D.witness) := by
    obtain ⟨hcA,hcD⟩ := Finset.mem_sdiff.mp c.property
    by_cases hc : c.val = S.φ.small
    · refine ⟨D.source,D.witness,D.accessible D.source_mem,hc.trans_ne D.source_full.symm,?_,
        fun hd => ((Finset.mem_sdiff.mp hd).2 D.source_mem).elim,?_,?_,fun _ => rfl⟩
      · rw [hQE c.val c.property,hc]
        change D.witness ∈ (S.φ.move D.source D.witness D.source_full D.witness_mem D.misses_small).cls _
        rw [S.φ.move_cls,ite_eq_right D.source_full.symm,ite_eq_left rfl]
        exact Finset.mem_insert_self _ _
      · exact S.φ.cls_independent _ _ D.witness_mem
      · intro y hy ha
        have hwN : D.witness ∈ neighbors F D.side y := Finset.mem_filter.mpr
          ⟨D.cls_sub_side D.source_mem D.witness_mem,ha.symm⟩
        exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp
          (W.selected_sub (W.residual_neighbors y hy ▸ hwN))).1).1 rfl
    · obtain ⟨d,hd,v,hv,hmv,hcd,hlt,hroute⟩ := first_arc c.val hcA hc
      have hvC : v ∈ C c.val := by
        rw [hQE c.val c.property]
        change v ∈ (S.φ.move D.source D.witness D.source_full D.witness_mem D.misses_small).cls _
        have hs : c.val ≠ D.source := fun h => hcD (h.symm ▸ D.source_mem)
        rw [S.φ.move_cls,ite_eq_right hs,ite_eq_right hc]
        exact hv
      exact ⟨d,v,hd,hcd,hvC,fun _ => hlt,hmv,
        fun y hy => W.route_witness_misses_residual hm hcA hcD hd hcd hv hmv hroute hy,
        fun h => (hc h).elim⟩
  choose t w htA htne hwC htlt hwDest hwRes hwSmall using hchoose
  let next (c : Fin k) := if hc : c ∈ E then t ⟨c,hc⟩ else c
  let witness (c : Fin k) := if hc : c ∈ E then w ⟨c,hc⟩ else D.witness
  have hnext (c : E) : next c.val = t c := dite_eq_left c.property
  have hwit (c : E) : witness c.val = w c := dite_eq_left c.property
  refine ⟨⟨P,W.selected,W.residual,?_,W.independent_selected,W.independent_residual,
    fun _ hx _ hy => W.complete hx hy,hused,J,W.selected_card.trans hJc.symm,W.residual_card.trans hJc.symm,
    ⟨S.φ.b,hJc⟩,by omega,?_,hsize,hTinyMiss,t₀,Finset.mem_union_right _ ht₀,next,witness,distance (S := S),
    ?_,?_,?_,?_,?_,?_⟩⟩
  · exact Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp (W.selected_sub hx)).2 (W.residual_sub hy)
  · obtain ⟨c,hc⟩ := hE
    exact ⟨c,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(hJS c).mpr hc⟩⟩
  · intro c hc
    let a : E := ⟨c,(hJS c).mp hc⟩
    exact (hwit a).symm ▸ hwC a
  · intro c hc
    let a : E := ⟨c,(hJS c).mp hc⟩
    exact (hnext a).symm ▸ (htne a).symm
  · intro c hc he
    let a : E := ⟨c,(hJS c).mp hc⟩
    exact (Finset.mem_sdiff.mp ht₀).2 ((he.symm.trans (hnext a)) ▸ htA a)
  · intro c hc hd
    let a : E := ⟨c,(hJS c).mp hc⟩
    have h : next c ∈ E := (hJS _).mp hd
    exact (hnext a).symm ▸ htlt a (hnext a ▸ h)
  · intro c hc z hz he
    let a : E := ⟨c,(hJS c).mp hc⟩
    rw [hnext a] at hz he
    rw [hwit a]
    apply hwDest a
    have hψ : z ∈ ψ.cls (t a) := by
      change z ∈ C (t a) at hz
      rw [hCA _ (htA a)] at hz
      exact (Finset.mem_sdiff.mp hz).1
    change z ∈ (S.φ.move D.source D.witness D.source_full D.witness_mem D.misses_small).cls _ at hψ
    rw [S.φ.move_cls] at hψ
    by_cases htS : t a = D.source
    · rw [ite_eq_left htS] at hψ
      exact htS.symm ▸ Finset.mem_of_mem_erase hψ
    rw [ite_eq_right htS] at hψ
    by_cases htold : t a = S.φ.small
    · rw [ite_eq_left htold] at hψ
      rcases Finset.mem_insert.mp hψ with h | h
      · rcases he with he | he
        · exact (D.full (htold.symm ▸ ((Finset.mem_union.mp he).resolve_right
            (fun h => (Finset.mem_sdiff.mp h).2 (htA a))))).elim
        · have hEold : t a ∈ E := htold.symm ▸ (show S.φ.small ∈ E from
            Finset.mem_sdiff.mpr ⟨S.φ.small_accessible,D.full⟩)
          let b : E := ⟨t a,hEold⟩
          exact (he (h.trans ((hwit b).trans (hwSmall b htold)).symm)).elim
      · exact h
    · rwa [ite_eq_right htold] at hψ
  · intro c hc he
    let a : E := ⟨c,(hJS c).mp hc⟩
    rw [hnext a] at he
    rw [hwit a]
    have htD := (Finset.mem_union.mp he).resolve_right (fun h => (Finset.mem_sdiff.mp h).2 (htA a))
    obtain ⟨x,hx,hxc⟩ := W.selected_full_classes _ htD
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < W.residual.card by rw [W.residual_card]; omega)
    exact ⟨⟨x,hx,hwDest a x hxc⟩,⟨y,hy,hwRes a y hy⟩⟩

end State.ArcSide.Biclique

end
end ChenLihWu.Certificate
