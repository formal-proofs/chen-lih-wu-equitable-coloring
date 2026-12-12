module

public import Certificate.ParityColoring

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace ClassPartition

variable {F : FiniteGraph} {k : ℕ}

/-- Interpret a coloring of an induced graph as a partial coloring of the original graph. -/
theorem of_induced_profile {X : Finset F.Vertex}
    (g : (F.induced X).graph.Coloring (Fin k)) :
    ∃ P : ClassPartition F k, P.used = X ∧ (∀ c, (P.cls c).card = (fiber g c).card) ∧
      ∀ (v : X) c, v.val ∈ P.cls c ↔ g v = c := by
  classical
  let f : X → Fin k := g
  let C (c : Fin k) := (fiber f c).image Subtype.val
  have hm {c : Fin k} {v : F.Vertex} : v ∈ C c ↔ ∃ hv : v ∈ X, f ⟨v,hv⟩ = c := by
    constructor
    · intro hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      exact ⟨u.property,by simpa only [fiber,Finset.mem_filter,Finset.mem_univ,true_and] using hu⟩
    · rintro ⟨hv,he⟩
      exact Finset.mem_image.mpr ⟨⟨v,hv⟩,
        by simpa only [fiber,Finset.mem_filter,Finset.mem_univ,true_and] using he,rfl⟩
  let P : ClassPartition F k := {
    cls := C
    independent := fun c v hv w hw ha => by
      obtain ⟨hv,hev⟩ := hm.mp hv
      obtain ⟨hw,hew⟩ := hm.mp hw
      exact g.valid (show (F.induced X).graph.Adj ⟨v,hv⟩ ⟨w,hw⟩ from ha) (hev.trans hew.symm)
    disjoint := fun hcd => Finset.disjoint_left.mpr fun _ hv hw => by
      obtain ⟨_,hev⟩ := hm.mp hv
      obtain ⟨_,hew⟩ := hm.mp hw
      exact hcd (hev.symm.trans hew) }
  refine ⟨P,?_,fun c => ?_,fun v c => ?_⟩
  · ext v
    rw [P.mem_used]
    refine ⟨fun ⟨_,hv⟩ => (hm.mp hv).1,fun hv => ⟨f ⟨v,hv⟩,hm.mpr ⟨hv,rfl⟩⟩⟩
  · change ((fiber f c).image Subtype.val).card = (fiber f c).card
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
  · exact hm.trans ⟨fun ⟨_,hc⟩ => hc,fun hc => ⟨v.property,hc⟩⟩

theorem of_induced {X : Finset F.Vertex} {t : ℕ}
    (g : (F.induced X).graph.Coloring (Fin k)) (h : ∀ c, (fiber g c).card = t) :
    ∃ P : ClassPartition F k, P.used = X ∧ (∀ c, (P.cls c).card = t) ∧
      ∀ (v : X) c, v.val ∈ P.cls c ↔ g v = c := by
  obtain ⟨P,hP,hc,hv⟩ := of_induced_profile g
  exact ⟨P,hP,fun c => (hc c).trans (h c),hv⟩

/-- Join two partial colorings whose matching classes have no edges between them. -/
theorem join_on (P Q : ClassPartition F k) (hdis : Disjoint P.used Q.used)
    (e : Fin k ≃ Fin k)
    (hmiss : ∀ c, ∀ x ∈ P.cls c, ∀ y ∈ Q.cls (e c), ¬ F.graph.Adj x y) :
    ∃ R : ClassPartition F k, R.used = P.used ∪ Q.used ∧
      ∀ c, (R.cls c).card = (P.cls c).card + (Q.cls (e c)).card := by
  let R : ClassPartition F k := {
    cls := fun c => P.cls c ∪ Q.cls (e c)
    independent := fun c x hx y hy ha => by
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · exact P.independent c x hx y hy ha
      · exact hmiss c x hx y hy ha
      · exact hmiss c y hy x hx ha.symm
      · exact Q.independent (e c) x hx y hy ha
    disjoint := fun {c d} hcd => by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · exact Finset.disjoint_left.mp (P.disjoint hcd) hx hy
      · exact Finset.disjoint_left.mp hdis (P.cls_sub_used _ hx) (Q.cls_sub_used _ hy)
      · exact Finset.disjoint_left.mp hdis (P.cls_sub_used _ hy) (Q.cls_sub_used _ hx)
      · exact Finset.disjoint_left.mp (Q.disjoint (fun h => hcd (e.injective h))) hx hy }
  refine ⟨R,?_,?_⟩
  ·
    ext v
    rw [R.mem_used,Finset.mem_union,P.mem_used,Q.mem_used]
    constructor
    · rintro ⟨c,hc⟩
      exact (Finset.mem_union.mp hc).imp (fun h => ⟨c,h⟩) (fun h => ⟨e c,h⟩)
    · rintro (⟨c,hc⟩ | ⟨c,hc⟩)
      · exact ⟨c,Finset.mem_union_left _ hc⟩
      · exact ⟨e.symm c,Finset.mem_union_right _ (by simpa using hc)⟩
  · intro c
    change (P.cls c ∪ Q.cls (e c)).card = _
    rw [Finset.card_union_of_disjoint (hdis.mono (P.cls_sub_used _) (Q.cls_sub_used _))]

theorem join (P Q : ClassPartition F k) (hdis : Disjoint P.used Q.used)
    (hcover : P.used ∪ Q.used = Finset.univ) (e : Fin k ≃ Fin k) (s : ℕ)
    (hs : ∀ c, (P.cls c).card + (Q.cls (e c)).card = s)
    (hmiss : ∀ c, ∀ x ∈ P.cls c, ∀ y ∈ Q.cls (e c), ¬ F.graph.Adj x y) : F.Equitable k := by
  obtain ⟨R,hR,hr⟩ := P.join_on Q hdis e hmiss
  exact R.equitable (hR.trans hcover) (fun c => (hr c).trans (hs c))

private noncomputable def vertexColor (P : ClassPartition F k) (v : ↥P.used) : Fin k :=
  ((P.mem_used v.val).mp v.property).choose

private theorem vertexColor_eq (P : ClassPartition F k) (v : ↥P.used) {c : Fin k}
    (h : v.val ∈ P.cls c) : P.vertexColor v = c := by
  by_contra hn
  exact Finset.disjoint_left.mp (P.disjoint hn)
    ((P.mem_used v.val).mp v.property).choose_spec h

/-- Fewer crossing edges than colors leave a cyclic alignment with no color conflict. -/
theorem join_across_small_cut {r t : ℕ} (P Q : ClassPartition F k) (hk : 0 < k)
    (hdis : Disjoint P.used Q.used) (hcover : P.used ∪ Q.used = Finset.univ)
    (hP : ∀ c, (P.cls c).card = r) (hQ : ∀ c, (Q.cls c).card = t)
    (hcut : ∑ v ∈ P.used, (neighbors F Q.used v).card < k) : F.Equitable k := by
  classical
  let : NeZero k := ⟨Nat.ne_of_gt hk⟩
  let E := P.used.attach.sigma (fun v => (neighbors F Q.used v.val).attach)
  let bad (a : (v : ↥P.used) × ↥(neighbors F Q.used v.val)) : Fin k :=
    Q.vertexColor ⟨a.2.val,(Finset.mem_filter.mp a.2.property).1⟩ - P.vertexColor a.1
  have hE : E.card < k := by
    rw [Finset.card_sigma]
    simp only [Finset.card_attach]
    rw [Finset.sum_attach P.used (fun v => (neighbors F Q.used v).card)]
    exact hcut
  have hcard : (E.image bad).card < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact Finset.card_image_le.trans_lt hE
  obtain ⟨d,_,hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  apply P.join Q hdis hcover (Equiv.addRight d) (r+t) (fun c => by rw [hP,hQ])
  intro c x hx y hy hxy
  let a : ↥P.used := ⟨x,P.cls_sub_used c hx⟩
  let b : ↥(neighbors F Q.used a.val) :=
    ⟨y,Finset.mem_filter.mpr ⟨Q.cls_sub_used _ hy,hxy⟩⟩
  have hab : Sigma.mk a b ∈ E := Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _,Finset.mem_attach _ _⟩
  apply hd
  refine Finset.mem_image.mpr ⟨Sigma.mk a b,hab,?_⟩
  change Q.vertexColor ⟨y,_⟩ - P.vertexColor a = d
  rw [Q.vertexColor_eq _ hy,P.vertexColor_eq _ hx]
  change c + d - c = d
  abel

end ClassPartition

variable {F : FiniteGraph} {k s : ℕ}

theorem Minimal.color_induced (hm : Minimal k s F) {X : Finset F.Vertex} {t : ℕ}
    (hX : X.card = k * t) (ht : t < s) :
    ∃ g : (F.induced X).graph.Coloring (Fin k), ∀ c, (fiber g c).card = t := by
  have hcard : (F.induced X).order = k * t := by
    change Fintype.card X = _
    rwa [Fintype.card_coe]
  have hc : (F.induced X).Equitable k := by
    by_contra hn
    exact hm.order_min t ht _ ⟨F.induced X,.induced hm.admissible X,hcard,rfl,hn⟩
  obtain ⟨g,hg⟩ := hc
  exact ⟨g,equal_classes_of_divisible g hg hcard⟩

/-- A uniformly colored block of positive order divisible by the palette cannot
have fewer than one crossing edge per color in a minimal counterexample. -/
theorem Minimal.excludes_small_cut (hm : Minimal k s F) (P : ClassPartition F k)
    (t : ℕ) (ht : 0 < t) (hP : ∀ c, (P.cls c).card = t)
    (hcut : ∑ v ∈ P.used, (neighbors F (Finset.univ \ P.used) v).card < k) : False := by
  classical
  have hk : 0 < k := by have := hm.palette_ge; omega
  have hX : P.used.card = k * t := by
    rw [ClassPartition.used,Finset.card_biUnion]
    · simp [hP]
    · exact fun _ _ _ _ h => P.disjoint h
  have horder : Fintype.card F.Vertex = k*s := hm.order_eq
  let Y := Finset.univ \ P.used
  have hpart : Y.card + P.used.card = (Finset.univ : Finset F.Vertex).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P.used)
  rw [hX,Finset.card_univ,horder] at hpart
  have ht' : t ≤ s := Nat.le_of_mul_le_mul_left (by omega : k*t ≤ k*s) hk
  have hY : Y.card = k*(s-t) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hcover : P.used ∪ Y = Finset.univ := by simp [Y]
  apply hm.bad
  by_cases he : t = s
  · have hEq : P.used = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_univ,horder,hX,he])
    exact P.equitable hEq hP
  · obtain ⟨g,hg⟩ := hm.color_induced hY (by omega : s - t < s)
    obtain ⟨Q,hQu,hQs,_⟩ := ClassPartition.of_induced g hg
    exact P.join_across_small_cut Q hk (by rw [hQu]; exact Finset.disjoint_sdiff)
      (hQu.symm ▸ hcover) hP hQs (hQu.symm ▸ hcut)

end
end ChenLihWu.Certificate
