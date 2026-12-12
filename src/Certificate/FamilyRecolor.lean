module

public import Certificate.TerminalHigh

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Redistributing vertices of `W` between full classes leaves their counts
in `W` fixed whenever the complementary parts of the classes stay fixed. -/
theorem Almost.card_inter_eq_of_full {F : FiniteGraph} {k s : ℕ} {φ ψ : Almost F k s}
    {c : Fin k} {W : Finset F.Vertex} (hφ : c ≠ φ.small) (hψ : c ≠ ψ.small)
    (hoff : φ.cls c \ W = ψ.cls c \ W) : (φ.cls c ∩ W).card = (ψ.cls c ∩ W).card := by
  have splitφ := Finset.card_sdiff_add_card_inter (φ.cls c) W
  have splitψ := Finset.card_sdiff_add_card_inter (ψ.cls c) W
  rw [hoff] at splitφ
  have sizeφ : (φ.cls c).card = s := by simpa [cls, hφ] using φ.sizes c
  have sizeψ : (ψ.cls c).card = s := by simpa [cls, hψ] using ψ.sizes c
  omega

namespace State

variable {F : FiniteGraph} {k s : ℕ}

private theorem swap_via_small (S : State F k s) (hmove : MovePreservation (F := F) (k := k) (s := s))
    {c d : Fin k} (hc : c ≠ S.φ.small) (hd : d ≠ S.φ.small) (hcd : c ≠ d)
    {x y : F.Vertex} (hx : x ∈ S.φ.cls c) (hy : y ∈ S.φ.cls d)
    (hxs : ∀ v ∈ S.φ.cls S.φ.small, ¬ F.graph.Adj x v)
    (hyc : ∀ v ∈ S.φ.cls c, ¬ F.graph.Adj y v)
    (hxd : ∀ v ∈ S.φ.cls d, ¬ F.graph.Adj x v) :
    ∃ T : State F k s, S.SamePartition T ∧ T.φ.small = S.φ.small ∧
      T.φ.cls c = insert y ((S.φ.cls c).erase x) ∧
      T.φ.cls d = insert x ((S.φ.cls d).erase y) ∧
      ∀ e, e ≠ c → e ≠ d → T.φ.cls e = S.φ.cls e := by
  -- Park x in the small class, move y into its place, and return x to the class of y.
  obtain ⟨A, hSA, hAs, hAc, hAsmall, hAf⟩ := S.move_with_classes hmove hc hx hxs
  have hAd := hAf d hcd.symm hd
  have missA : ∀ v ∈ A.φ.cls A.φ.small, ¬ F.graph.Adj y v := by
    rw [hAs, hAc]
    exact fun v hv => hyc v (Finset.mem_of_mem_erase hv)
  obtain ⟨B, hAB, hBs, hBd, hBc, hBf⟩ :=
    A.move_with_classes hmove (hAs.symm ▸ hcd.symm) (hAd.symm ▸ hy) missA
  rw [hAs, hAc] at hBc
  rw [hAd] at hBd
  have hBsmall := (hBf _ hd.symm (hAs.symm ▸ hc.symm)).trans hAsmall
  have hxB := hBsmall.symm ▸ Finset.mem_insert_self x (S.φ.cls S.φ.small)
  have missB : ∀ v ∈ B.φ.cls B.φ.small, ¬ F.graph.Adj x v := by
    rw [hBs, hBd]
    exact fun v hv => hxd v (Finset.mem_of_mem_erase hv)
  obtain ⟨T, hBT, hs, hTsmall, hTd, hTf⟩ :=
    B.move_with_classes hmove (hBs.symm ▸ hd.symm) hxB missB
  refine ⟨T, hSA.trans (hAB.trans hBT), hs, (hTf _ hc (hBs.symm ▸ hcd)).trans hBc, ?_, ?_⟩
  · rwa [hBs, hBd] at hTd
  · intro e hec hed
    by_cases he : e = S.φ.small
    · subst e
      rwa [hBsmall, Finset.erase_insert (fun h => hc (S.φ.classes_eq_of_mem hx h))] at hTsmall
    · exact (hTf e he (hBs.symm ▸ hed)).trans ((hBf e hed (hAs.symm ▸ hec)).trans (hAf e hec he))

/-- The witness vertices can be assigned to a specified class by swaps
through the vacancy at the exit. The remainder of each class stays fixed. -/
theorem assign_to_class (S : State F k s) (hmove : MovePreservation (F := F) (k := k) (s := s))
    (M : Finset (Fin k)) (hMs : S.φ.small ∉ M)
    (W : Finset F.Vertex) (hcover : ∀ x ∈ W, ∃ d ∈ M, x ∈ S.φ.cls d)
    (hmiss : ∀ x ∈ W, ∀ d ∈ insert S.φ.small M, ∀ y ∈ S.φ.cls d, ¬ F.graph.Adj x y)
    (c : Fin k) (hc : c ∈ M) (Y : Finset F.Vertex) (hY : Y ⊆ W)
    (hYc : Y.card = (S.φ.cls c ∩ W).card) :
    ∃ T : State F k s, S.SamePartition T ∧ T.φ.small = S.φ.small ∧
      T.φ.cls c = (S.φ.cls c \ W) ∪ Y ∧
      (∀ d ∉ M, T.φ.cls d = S.φ.cls d) ∧
      (∀ d, T.φ.cls d \ W = S.φ.cls d \ W) := by
  classical
  have hWI : Independent F W := by
    intro x hx y hy
    obtain ⟨d,hd,hyc⟩ := hcover y hy
    exact hmiss x hx d (Finset.mem_insert_of_mem hd) y hyc
  let P (T : State F k s) : Prop :=
    S.SamePartition T ∧ T.φ.small = S.φ.small ∧
      (∀ d ∉ M, T.φ.cls d = S.φ.cls d) ∧
      (∀ d, T.φ.cls d \ W = S.φ.cls d \ W)
  have hcard (T : State F k s) (hT : P T) :
      (T.φ.cls c ∩ W).card = Y.card := by
    have hn : c ≠ S.φ.small := fun he => hMs (he ▸ hc)
    exact (Almost.card_inter_eq_of_full (hT.2.1.symm ▸ hn) hn (hT.2.2.2 c)).trans hYc.symm
  have hrun : ∀ n, ∀ T, P T → (Y \ T.φ.cls c).card = n →
      ∃ V, P V ∧ Y ⊆ V.φ.cls c := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hT hn
      by_cases he : Y ⊆ T.φ.cls c
      · exact ⟨T,hT,he⟩
      obtain ⟨x,hxY,hxc⟩ := Finset.not_subset.mp he
      have hxW := hY hxY
      obtain ⟨d,hd,hxd⟩ : ∃ d ∈ M, x ∈ T.φ.cls d := by
        obtain ⟨e,he,hxe⟩ := hcover x hxW
        have hea : e ∈ S.φ.accessible :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.ReflTransGen.single
            ⟨fun h => hMs (h ▸ he),x,hxe,hmiss x hxW _ (Finset.mem_insert_self _ _)⟩⟩
        have hxA := S.φ.cls_sub_A e hea hxe
        obtain ⟨_,d,hda,hcol⟩ := Finset.mem_filter.mp (hT.1.2.symm ▸ hxA)
        have hxd : x ∈ T.φ.cls d := by simpa [Almost.cls,fiber] using hcol
        refine ⟨d,?_,hxd⟩
        by_contra hd
        rw [hT.2.2.1 d hd] at hxd
        exact hd ((S.φ.classes_eq_of_mem hxe hxd) ▸ he)
      have hdc : d ≠ c := fun h => hxc (h ▸ hxd)
      obtain ⟨y,hyT,hyY⟩ : ∃ y ∈ T.φ.cls c ∩ W, y ∉ Y := by
        by_contra! h
        have he := Finset.eq_of_subset_of_card_le h (by rw [hcard T hT])
        exact hxc (Finset.mem_inter.mp (he.symm ▸ hxY)).1
      have hyc := (Finset.mem_inter.mp hyT).1
      have hyW := (Finset.mem_inter.mp hyT).2
      have hgood (v : F.Vertex) (hv : v ∈ W) (e : Fin k) (he : e ∈ insert S.φ.small M)
          (z : F.Vertex) (hz : z ∈ T.φ.cls e) : ¬ F.graph.Adj v z := by
        by_cases hzW : z ∈ W
        · exact hWI v hv z hzW
        · have hz' : z ∈ T.φ.cls e \ W := Finset.mem_sdiff.mpr ⟨hz,hzW⟩
          rw [hT.2.2.2 e] at hz'
          exact hmiss v hv e he z (Finset.mem_sdiff.mp hz').1
      have hcT : c ≠ T.φ.small := fun e => hMs ((e.trans hT.2.1) ▸ hc)
      have hdT : d ≠ T.φ.small := fun e => hMs ((e.trans hT.2.1) ▸ hd)
      obtain ⟨V,hTV,hVs,hVd,hVc,hVoff⟩ := T.swap_via_small hmove hdT hcT hdc hxd hyc
        (hgood x hxW _ (hT.2.1.symm ▸ Finset.mem_insert_self _ _))
        (hgood y hyW d (Finset.mem_insert_of_mem hd))
        (hgood x hxW c (Finset.mem_insert_of_mem hc))
      have hVP : P V := by
        refine ⟨hT.1.trans hTV,hVs.trans hT.2.1,?_,?_⟩
        · intro e he
          have hed : e ≠ d := fun h => he (h.symm ▸ hd)
          have hec : e ≠ c := fun h => he (h.symm ▸ hc)
          exact (hVoff e hed hec).trans (hT.2.2.1 e he)
        · intro e
          rw [← hT.2.2.2 e]
          have offW (C : Finset F.Vertex) {u v : F.Vertex} (hu : u ∈ W) (hv : v ∈ W) :
              insert u (C.erase v) \ W = C \ W := by
            rw [Finset.insert_sdiff_of_mem _ hu, Finset.erase_sdiff_comm,
              Finset.erase_eq_of_notMem (fun h => (Finset.mem_sdiff.mp h).2 hv)]
          by_cases hec : e = c
          · subst e
            rw [hVc, offW _ hxW hyW]
          by_cases hed : e = d
          · subst e
            rw [hVd, offW _ hyW hxW]
          · rw [hVoff e hed hec]
      have hstep : Y \ V.φ.cls c = (Y \ T.φ.cls c).erase x := by
        rw [hVc]
        ext v
        simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
        by_cases hv : v ∈ Y
        · have hvy : v ≠ y := fun h => hyY (h ▸ hv)
          simp [hv,hvy]
        · simp [hv]
      have hlt : (Y \ V.φ.cls c).card < n := by
        rw [hstep, ← hn]
        exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hxY,hxc⟩)
      exact ih _ hlt V hVP rfl
  obtain ⟨T,hT,hTc⟩ := hrun _ S ⟨.refl S,rfl,fun _ _ => rfl,fun _ => rfl⟩ rfl
  have he : T.φ.cls c ∩ W = Y :=
    (Finset.eq_of_subset_of_card_le (fun _ hx => Finset.mem_inter.mpr ⟨hTc hx,hY hx⟩)
      ((hcard T hT).le)).symm
  refine ⟨T,hT.1,hT.2.1,?_,hT.2.2.1,hT.2.2.2⟩
  rw [← hT.2.2.2 c,← he]
  exact (Finset.sdiff_union_inter _ _).symm

end State

end
end ChenLihWu.Certificate
