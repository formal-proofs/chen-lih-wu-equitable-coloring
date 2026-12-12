module

public import Certificate.ExceptionPieces

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open SimpleGraph

variable {F : FiniteGraph} {k s : ℕ}

namespace Almost

theorem clique_contains_accessible_color (φ : Almost F k s) {D : Finset F.Vertex}
    (hD : Clique F D) (hc : D.card = φ.a+1) (hB : (D ∩ φ.B).card = 1)
    (c : Fin k) (hca : c ∈ φ.accessible) : ∃ v ∈ D, v ∈ φ.cls c := by
  classical
  let U := D \ φ.B
  have hU : U.card = φ.accessible.card := by
    change (D \ φ.B).card = φ.a
    have hsplit := Finset.card_sdiff_add_card_inter D φ.B
    omega
  have colored (v : U) : ∃ d : φ.accessible, φ.color v = some d.val := by
    have hv : v.val ∈ φ.A := by simpa [B] using (Finset.mem_sdiff.mp v.property).2
    obtain ⟨d, hd, h⟩ := (Finset.mem_filter.mp hv).2
    exact ⟨⟨d, hd⟩, h⟩
  choose color hcolor using colored
  have hinj : Function.Injective color := by
    intro v w h
    apply Subtype.ext
    by_contra ne
    have hadj := hD _ (Finset.mem_sdiff.mp v.property).1 _ (Finset.mem_sdiff.mp w.property).1 ne
    exact φ.proper _ _ _ hadj (hcolor v) (by simpa only [h] using hcolor w)
  have hcard : Fintype.card U = Fintype.card φ.accessible := by simpa only [Fintype.card_coe] using hU
  obtain ⟨v, hv⟩ := ((Fintype.bijective_iff_injective_and_card color).mpr ⟨hinj, hcard⟩).2 ⟨c, hca⟩
  exact ⟨v, (Finset.mem_sdiff.mp v.property).1, by simpa [cls, fiber, hv] using hcolor v⟩

end Almost

namespace ExceptionalPosition

variable {y : F.Vertex} (P : ExceptionalPosition F k s y)

theorem distinct_sizes_impossible (hm : Minimal k s F) (hne : P.φ.a ≠ P.φ.b) : False := by
  classical
  let C := reachableSet F y
  let I := P.φ.cls P.φ.small
  let Family := C.powerset.filter (fun D => MaximalCliqueOn F D ∧ D.card = P.φ.a+1)
  have hfam {D : Finset F.Vertex} : D ∈ Family ↔ D ⊆ C ∧ MaximalCliqueOn F D ∧ D.card = P.φ.a+1 := by
    simp [Family]
  have hdis (D E : Finset F.Vertex) (hD : D ∈ Family) (hE : E ∈ Family) (hDE : D ≠ E) :
      Disjoint D E := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨hsD,hmD,hcD⟩ := hfam.mp hD
    obtain ⟨_,hmE,hcE⟩ := hfam.mp hE
    obtain ⟨V,ha,hb⟩ := P.walk hm (mem_reachableSet.mp (hsD hv))
    obtain ⟨N,_⟩ := V.split hm
    exact hDE ((N.large_clique_unique V.accessible_ge (by simpa [ha,hb] using hne)
      hmD hv (by simpa [ha] using hcD)).trans
      (N.large_clique_unique V.accessible_ge (by simpa [ha,hb] using hne)
        hmE hv' (by simpa [ha] using hcE)).symm)
  let valid (v : F.Vertex) (Z : ExceptionalPosition F k s v) :=
    v ∈ C ∧ ∀ D ∈ Family, (D ∩ Z.φ.B).card = (D ∩ P.φ.B).card
  let M (n : ℕ) := ∃ (v : F.Vertex) (Z : ExceptionalPosition F k s v),
    valid v Z ∧ (I \ Z.φ.B).card = n
  have hM : ∃ n, M n := ⟨_,y,P,⟨mem_reachableSet.mpr SimpleGraph.Reachable.rfl,fun _ _ => rfl⟩,rfl⟩
  obtain ⟨v,V,⟨hvC,hVc⟩,hvmin⟩ := Nat.find_spec hM
  have hvOutside : ∃ w ∈ V.Q, w ∉ I := by
    by_contra! hn
    have hcard := V.shape.regular v V.site
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (neighbors F V.Q v).card by
      rw [hcard]; have := V.residual_ge; omega)
    obtain ⟨hw,had⟩ := Finset.mem_filter.mp hw
    exact P.φ.cls_independent _ v (hn v V.site) w (hn w hw) had
  obtain ⟨w,hwQ,hwI⟩ := hvOutside
  have hwC : w ∈ C := mem_reachableSet.mpr
    ((mem_reachableSet.mp hvC).trans (V.component.connected v V.site w hwQ).reachable)
  let W := V.atSite hm hwQ
  change ∀ D ∈ Family, (D ∩ W.φ.B).card = (D ∩ P.φ.B).card at hVc
  change (I \ W.φ.B).card = Nat.find hM at hvmin
  obtain ⟨N,hN⟩ := W.split hm
  obtain ⟨ha,hb⟩ := P.counts_eq W
  let D := insert w N.first
  have hDb : D ∩ W.φ.B = {w} := by
    ext z
    rw [Finset.mem_inter,Finset.mem_singleton]
    constructor
    · intro ⟨hz,hzB⟩
      apply (Finset.mem_insert.mp hz).resolve_right
      intro hz'
      have hzA := (Finset.mem_filter.mp (hN ▸ hz')).1
      exact (Finset.mem_sdiff.mp hzB).2 hzA
    · rintro rfl
      exact ⟨Finset.mem_insert_self _ _,W.component.sub W.site⟩
  have hDc : D.card = P.φ.a+1 := N.card_first_insert.trans (congrArg (· + 1) ha)
  have hDf : D ∈ Family := hfam.mpr
    ⟨fun z hz => (Finset.mem_insert.mp hz).elim (fun h => h.symm ▸ hwC)
      (fun h => reachableSet_closed hwC (N.first_adj h)),
      N.first_maximal (by have := W.accessible_ge; omega),hDc⟩
  have hcount : (D ∩ P.φ.B).card = 1 := by rw [← hVc D hDf,hDb,Finset.card_singleton]
  obtain ⟨x,hxD,hxI⟩ := P.φ.clique_contains_accessible_color (hfam.mp hDf).2.1.1
    hDc hcount P.φ.small P.φ.small_accessible
  have hxw : x ≠ w := fun h => hwI (h ▸ hxI)
  have hxN : x ∈ neighbors F W.φ.A w := hN ▸ (Finset.mem_insert.mp hxD).resolve_left hxw
  obtain ⟨Z,_,hB⟩ := W.moveA hm hxN
  have hxC := (hfam.mp hDf).1 hxD
  have hzvalid : valid x Z := by
    refine ⟨hxC,?_⟩
    intro E hE
    rw [← hVc E hE,hB]
    by_cases h : E = D
    · subst E
      rw [hDb]
      have he : D ∩ insert x (W.φ.B.erase w) = {x} := by
        ext z
        have hr : z ∈ D ∩ W.φ.B ↔ z = w := by rw [hDb,Finset.mem_singleton]
        simp only [Finset.mem_inter] at hr
        simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_erase,Finset.mem_singleton]
        grind
      simp [he]
    · have hh := hdis D E hDf hE (Ne.symm h)
      have hxE : x ∉ E := Finset.disjoint_left.mp hh hxD
      have hwE : w ∉ E := Finset.disjoint_left.mp hh (Finset.mem_insert_self _ _)
      congr 1
      ext z
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_erase]
      grind
  have hzB : I \ Z.φ.B = (I \ W.φ.B).erase x := by
    ext z
    rw [hB]
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
    grind
  have hxnot : x ∉ W.φ.B := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mp hxN).1
  have hlt : (I \ Z.φ.B).card < Nat.find hM := by
    rw [hzB,Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hxI,hxnot⟩),hvmin]
    have hpos : 0 < (I \ W.φ.B).card := Finset.card_pos.mpr ⟨x,Finset.mem_sdiff.mpr ⟨hxI,hxnot⟩⟩
    omega
  exact Nat.find_min hM hlt ⟨x,Z,hzvalid,rfl⟩

end ExceptionalPosition
end
end ChenLihWu.Certificate
