module

public import Certificate.OneMatching
public import Certificate.SoloExchange

@[expose] public section

namespace ChenLihWu.Certificate.State

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

variable {F : FiniteGraph} {k s : ℕ}

private theorem terminal_of_same_accessible_classes {φ ψ : Almost F k s}
    (hlabels : ψ.accessible = φ.accessible) (hsmall : ψ.small = φ.small)
    (hclasses : ∀ d ∈ φ.accessible, ψ.cls d = φ.cls d)
    {c : Fin k} (hc : φ.Terminal c) : ψ.Terminal c := by
  refine ⟨hlabels.symm ▸ hc.1,by rw [hsmall]; exact hc.2.1,?_⟩
  intro d hd hdc
  have hp := hc.2.2 d (hlabels ▸ hd) hdc
  clear hd hdc
  rw [hsmall]
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head i j hij hj ih =>
    have hja : j ∈ φ.accessible := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Relation.ReflTransGen.mono (fun _ _ h => h.2.2) _ _ hj⟩
    have hia : i ∈ φ.accessible := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((Finset.mem_filter.mp hja).2).head hij.2.2⟩
    obtain ⟨hi,hji,hne,w,hw,hmw⟩ := hij
    exact ih.head ⟨hi,hji,hne,w,(hclasses i hia).symm ▸ hw,fun v hv => hmw v (hclasses j hja ▸ hv)⟩

/-- A partial exchange along a Hall defect, with an uncolored residual
vertex that has a solo neighbor in the current class. -/
private structure SoloChain (S : State F k s) (c : Fin k) (U N : Finset F.Vertex) where
  φ : Almost F k s
  removed : Finset F.Vertex
  added : Finset F.Vertex
  removed_sub : removed ⊆ N
  added_sub : added ⊆ U
  labels : φ.accessible = S.φ.accessible
  terminal : φ.Terminal c
  other_classes : ∀ d ∈ S.φ.accessible, d ≠ c → φ.cls d = S.φ.cls d
  class_c : φ.cls c = (S.φ.cls c \ removed) ∪ added
  residual : φ.B = (S.φ.B \ added) ∪ removed
  uncolored_in : φ.uncolored ∈ U \ added
  solo : (neighbors F (φ.cls c) φ.uncolored).card = 1
  lost_two : ∀ v ∈ removed, 2 ≤ (neighbors F (insert φ.uncolored added) v).card

private theorem SoloChain.step (hm : Minimal k s F) {S : State F k s} {c : Fin k}
    {U : Finset F.Vertex} (D : SoloChain S c U (contacts F (S.φ.light c) U))
    (hc : c ∈ S.φ.accessible) (hUB : U ⊆ S.φ.B) (hI : Independent F U)
    (hdegree : ∀ u ∈ U, (neighbors F (S.φ.cls c) u).card ≤ 2)
    (htwo : ∀ v ∈ contacts F (S.φ.light c) U, 2 ≤ (neighbors F U v).card) :
    ∃ E : SoloChain S c U (contacts F (S.φ.light c) U), E.removed.card = D.removed.card + 1 := by
  classical
  let N := contacts F (S.φ.light c) U
  let C := S.φ.cls c
  let y := D.φ.uncolored
  have hmax (φ : Almost F k s) : φ.a ≤ D.φ.a := by
    change φ.a ≤ D.φ.accessible.card
    rw [D.labels]
    exact S.maximal φ
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp D.solo
  have hxNeighbor : x ∈ neighbors F (D.φ.cls c) y := by
    rw [hx]
    exact Finset.mem_singleton_self x
  obtain ⟨hxC,hyx⟩ := Finset.mem_filter.mp hxNeighbor
  have hsolo (v : F.Vertex) (hv : v ∈ D.φ.cls c) (ha : F.graph.Adj y v) : v = x := by
    have hvN : v ∈ neighbors F (D.φ.cls c) y := Finset.mem_filter.mpr ⟨hv,ha⟩
    rw [hx] at hvN
    exact Finset.mem_singleton.mp hvN
  have hxold : x ∈ C \ D.removed := by
    rw [D.class_c] at hxC
    exact (Finset.mem_union.mp hxC).resolve_right (fun h =>
      hI y (Finset.mem_sdiff.mp D.uncolored_in).1 x (D.added_sub h) hyx)
  have hxD : x ∉ D.removed := (Finset.mem_sdiff.mp hxold).2
  have hxorig : x ∈ C := (Finset.mem_sdiff.mp hxold).1
  have hyU : y ∈ U := (Finset.mem_sdiff.mp D.uncolored_in).1
  obtain ⟨ψ,_,hlabels,hterminal,hcψ,hothers,hB,himm⟩ :=
    D.φ.exchange_terminal_solo hm hmax c D.terminal x hxC hsolo
  have hximm : x ∈ S.φ.immovable c := by
    refine Finset.mem_sdiff.mpr ⟨hxorig,?_⟩
    intro h
    obtain ⟨_,d,hd,hdc,hmiss⟩ := Finset.mem_filter.mp h
    apply himm
    refine Finset.mem_filter.mpr ⟨hxC,d,D.labels.symm ▸ hd,hdc,?_⟩
    rw [D.other_classes d hd hdc]
    exact hmiss
  have hxL : x ∈ S.φ.light c := Finset.mem_filter.mpr
    ⟨hxorig,S.φ.immovable_degree hm c hc x hximm⟩
  have hxN : x ∈ N := mem_contacts.mpr ⟨hxL,y,hyU,hyx⟩
  have hyN : y ∈ neighbors F U x := Finset.mem_filter.mpr ⟨hyU,hyx.symm⟩
  have hpos : ((neighbors F U x).erase y).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hyN]
    have ht := htwo x hxN
    omega
  obtain ⟨z,hz⟩ := hpos
  obtain ⟨hzy,hzN⟩ := Finset.mem_erase.mp hz
  obtain ⟨hzU,hxz⟩ := Finset.mem_filter.mp hzN
  let W := insert y D.added
  let V := insert x D.removed
  have hWU : W ⊆ U := Finset.insert_subset hyU D.added_sub
  have hVN : V ⊆ N := Finset.insert_subset hxN D.removed_sub
  have hVL : V ⊆ S.φ.light c := fun _ hv => (mem_contacts.mp (hVN hv)).1
  have hVC : V ⊆ C := hVL.trans (Finset.filter_subset _ _)
  have hzW : z ∉ W := by
    intro hw
    rcases Finset.mem_insert.mp hw with he | he
    · exact hzy he
    · exact D.φ.cls_independent c x hxC z (by rw [D.class_c]; exact Finset.mem_union_right _ he) hxz
  have hψC : ψ.cls c = (C \ V) ∪ W := by
    rw [hcψ,D.class_c]
    change insert y ((C \ D.removed ∪ D.added).erase x) = _
    ext v
    have hxW : x ∉ D.added := by
      intro he
      exact (Finset.mem_sdiff.mp (hUB (D.added_sub he))).2 (S.φ.cls_sub_A c hc hxorig)
    simp only [W,V,Finset.mem_insert,Finset.mem_erase,Finset.mem_union,Finset.mem_sdiff]
    by_cases he : v = x
    · subst v
      simp [hxW,Ne.symm hyx.ne]
    · tauto
  have hψB : ψ.B = (S.φ.B \ W) ∪ V := by
    rw [hB,D.residual]
    change insert x (((S.φ.B \ D.added) ∪ D.removed).erase y) = _
    ext v
    have hyR : y ∉ D.removed := by
      intro he
      exact (Finset.mem_sdiff.mp (hUB hyU)).2 (S.φ.cls_sub_A c hc (hVC (Finset.mem_insert_of_mem he)))
    simp only [W,V,Finset.mem_insert,Finset.mem_erase,Finset.mem_union,Finset.mem_sdiff]
    by_cases he : v = y
    · subst v
      simp [hyR,hyx.ne]
    · tauto
  have hψlabels := hlabels.trans D.labels
  have hψb : ψ.b = S.φ.b := by simp only [Almost.b,Almost.a,hψlabels]
  have hzBψ : z ∈ ψ.B := by rw [hψB]; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hUB hzU,hzW⟩)
  have hlost (v : F.Vertex) (hv : v ∈ V) : 2 ≤ (neighbors F (insert z W) v).card := by
    rcases Finset.mem_insert.mp hv with rfl | hv
    · apply Nat.succ_le_of_lt
      apply Finset.one_lt_card.mpr
      exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,hxz⟩,
        y,Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),hyx.symm⟩,hzy⟩
    · exact (D.lost_two v hv).trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _)))
  let J := ψ.B.erase z
  have howner (v : F.Vertex) (hv : v ∈ V) : (neighbors F J v).card < S.φ.b := by
    have hsub : neighbors F J v ⊆ neighbors F S.φ.B v \ neighbors F (insert z W) v := by
      intro u hu
      obtain ⟨huJ,ha⟩ := Finset.mem_filter.mp hu
      have hn : u ≠ z := (Finset.mem_erase.mp huJ).1
      have huB : u ∈ ψ.B := Finset.mem_of_mem_erase huJ
      rw [hψB] at huB
      obtain ⟨huB,huW⟩ := Finset.mem_sdiff.mp ((Finset.mem_union.mp huB).resolve_right
        (fun huv => S.φ.cls_independent c v (hVC hv) u (hVC huv) ha))
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨huB,ha⟩,fun he =>
        (Finset.mem_insert.mp (Finset.mem_filter.mp he).1).elim hn huW⟩
    have hBW : insert z W ⊆ S.φ.B := Finset.insert_subset (hUB hzU) (hWU.trans hUB)
    have hcount : (neighbors F S.φ.B v \ neighbors F (insert z W) v).card +
        (neighbors F (insert z W) v).card = (neighbors F S.φ.B v).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter (F.graph.Adj v) hBW)
    have hle := Finset.card_le_card hsub
    have hlo := hlost v hv
    have hhi := (Finset.mem_filter.mp (hVL hv)).2
    omega
  have hcol : (F.induced J).Equitable S.φ.b := by
    apply S.good J
    · intro v hv
      have hBψ : v ∈ ψ.B := Finset.mem_of_mem_erase hv
      have h := ψ.residual_degree hm v hBψ
      rw [hψb] at h
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset z ψ.B))).trans h
    · intro v hv hn
      have hBψ : v ∈ ψ.B := Finset.mem_of_mem_erase hv
      rw [hψB] at hBψ
      exact howner v ((Finset.mem_union.mp hBψ).resolve_left (fun he => hn (Finset.mem_sdiff.mp he).1))
  have hmax' (η : Almost F k s) : η.a ≤ ψ.a := by
    change η.a ≤ ψ.accessible.card
    rw [hψlabels]
    exact S.maximal η
  obtain ⟨θ,hθu,hθl,hθA,hθs,hθcls⟩ := ψ.recolor_residual_keeping_classes hmax' z hzBψ
    (by rw [hψb]; exact hcol)
  have hθlabels := hθl.trans hψlabels
  have hθc := hθcls c (hψlabels.symm ▸ hc)
  have hθterm := terminal_of_same_accessible_classes hθl hθs hθcls hterminal
  have hnear : neighbors F (θ.cls c) z ⊆ (neighbors F C z).erase x := by
    intro v hv
    obtain ⟨hvC,ha⟩ := Finset.mem_filter.mp hv
    rw [hθc,hψC] at hvC
    have hvOld : v ∈ C \ V := (Finset.mem_union.mp hvC).resolve_right
      (fun he => hI z hzU v (hWU he) ha)
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvOld).1,ha⟩⟩
    intro he
    exact (Finset.mem_sdiff.mp hvOld).2 (he.symm ▸ Finset.mem_insert_self _ _)
  have hθsolo : (neighbors F (θ.cls c) θ.uncolored).card = 1 := by
    rw [hθu]
    have hle := Finset.card_le_card hnear
    have hxN : x ∈ neighbors F C z := Finset.mem_filter.mpr ⟨hxorig,hxz.symm⟩
    rw [Finset.card_erase_of_mem hxN] at hle
    have hmaxC : (neighbors F C z).card ≤ 2 := hdegree z hzU
    obtain ⟨v,hv,ha⟩ := θ.uncolored_sees hm c (hθlabels.symm ▸ hc)
    have hlo := Finset.card_pos.mpr (show (neighbors F (θ.cls c) z).Nonempty from
      ⟨v,Finset.mem_filter.mpr ⟨hv,hθu ▸ ha⟩⟩)
    omega
  refine ⟨⟨θ,V,W,hVN,hWU,hθlabels,hθterm,?_,hθc.trans hψC,?_,?_,hθsolo,?_⟩,?_⟩
  · intro d hd hdc
    exact (hθcls d (hψlabels.symm ▸ hd)).trans ((hothers d hdc).trans (D.other_classes d hd hdc))
  · rw [Almost.B,hθA,← Almost.B]
    exact hψB
  · rw [hθu]
    exact Finset.mem_sdiff.mpr ⟨hzU,hzW⟩
  · rw [hθu]
    exact hlost
  · exact Finset.card_insert_of_notMem hxD

/-- The solo-neighbor propagation in Lemma 6.8. A maximal partial
exchange would have to remove another light neighbor from the defect. -/
theorem defect_has_no_solo (hm : Minimal k s F) (S : State F k s)
    (c : Fin k) (hc : S.φ.Terminal c) (U : Finset F.Vertex)
    (hUB : U ⊆ S.φ.B) (hI : Independent F U)
    (hdegree : ∀ u ∈ U, (neighbors F (S.φ.cls c) u).card ≤ 2)
    (htwo : ∀ v ∈ contacts F (S.φ.light c) U, 2 ≤ (neighbors F U v).card) :
    ∀ y ∈ U, (neighbors F (S.φ.cls c) y).card ≠ 1 := by
  classical
  intro y hy hsolo
  obtain ⟨φ,hu,hl,hA,hs,hclasses⟩ := S.φ.recolor_residual_keeping_classes S.maximal y
    (hUB hy) (S.balanced_residual hm y (hUB hy))
  have hterm := terminal_of_same_accessible_classes hl hs hclasses hc
  let N := contacts F (S.φ.light c) U
  let D : SoloChain S c U N := {
    φ := φ
    removed := ∅
    added := ∅
    removed_sub := Finset.empty_subset _
    added_sub := Finset.empty_subset _
    labels := hl
    terminal := hterm
    other_classes := fun d hd _ => hclasses d hd
    class_c := by simpa using hclasses c hc.1
    residual := by simp [Almost.B,hA]
    uncolored_in := by simpa [hu] using hy
    solo := by rw [hclasses c hc.1,hu]; exact hsolo
    lost_two := fun _ hv => (Finset.notMem_empty _ hv).elim }
  let sets := N.powerset.filter (fun V => ∃ E : SoloChain S c U N, E.removed = V)
  have hmem (E : SoloChain S c U N) : E.removed ∈ sets :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr E.removed_sub,E,rfl⟩
  obtain ⟨V,hV,hmax⟩ := Finset.exists_max_image sets Finset.card ⟨D.removed,hmem D⟩
  obtain ⟨E,rfl⟩ := (Finset.mem_filter.mp hV).2
  obtain ⟨G,hG⟩ := E.step hm hc.1 hUB hI hdegree htwo
  have h := hmax _ (hmem G)
  omega

end
end ChenLihWu.Certificate.State
