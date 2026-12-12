module

public import Certificate.MatchingHall
public import Certificate.SmallReplacement
public import Certificate.ResidualOne
public import Certificate.TerminalHigh

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

namespace Almost

variable {F : FiniteGraph} {k s : ℕ}

/-- The residual side and one accessible class share a budget of `b+1`
neighbors of any residual vertex. -/
theorem residual_class_degree_add (φ : Almost F k s) (hm : Minimal k s F)
    (c : Fin k) (hc : c ∈ φ.accessible) (y : F.Vertex) (hy : y ∈ φ.B) :
    (neighbors F φ.B y).card + (neighbors F (φ.cls c) y).card ≤ φ.b + 1 := by
  let J := φ.accessible.erase c
  have hJ : J.card + 1 = φ.a := Finset.card_erase_add_one hc
  have hJle : J.card ≤ (neighbors F (φ.A \ φ.cls c) y).card :=
    φ.card_le_neighbors_of_sees y J (fun d hd v hv =>
      Finset.mem_sdiff.mpr ⟨φ.cls_sub_A d (Finset.mem_of_mem_erase hd) hv,
        fun hvc => (Finset.mem_erase.mp hd).1 (φ.classes_eq_of_mem hv hvc)⟩)
      (fun d hd => φ.residual_sees hm y hy d (Finset.mem_of_mem_erase hd))
  have hsplit := φ.neighbor_partition y
  rw [count_neighbors_sdiff (φ.cls_sub_A c hc) y] at hsplit
  have hdeg := hm.admissible.degree_bound y
  have hab := φ.a_add_b
  omega

theorem residual_class_degree (φ : Almost F k s) (hm : Minimal k s F)
    (c : Fin k) (hc : c ∈ φ.accessible) (y : F.Vertex) (hy : y ∈ φ.B) :
    (neighbors F (φ.cls c) y).card ≤ φ.b + 1 :=
  (Nat.le_add_left _ _).trans (φ.residual_class_degree_add hm c hc y hy)

end Almost

namespace State

variable {F : FiniteGraph} {k s : ℕ}

/-- The return vertex and the recoloring that makes the twice-punctured
class plus that vertex small. -/
def PairReturn (S : State F k s) (c : Fin k) (x₁ x₂ w : F.Vertex) : Prop :=
  w ∈ S.φ.A \ S.φ.cls c ∧ (∀ v ∈ S.φ.cls c, ¬ F.graph.Adj w v) ∧
      ∃ ψ : State F k s, S.SamePartition ψ ∧ ψ.φ.small = c ∧
        ψ.φ.cls c = insert w (((S.φ.cls c).erase x₁).erase x₂)

/-- The first assertion of Lemma 6.7. -/
def PairReturns (S : State F k s) (c : Fin k) : Prop :=
  ∀ x₁ ∈ S.φ.nonlight c, ∀ x₂ ∈ S.φ.nonlight c, x₁ ≠ x₂ →
    ∃ w, S.PairReturn c x₁ x₂ w

theorem one_defect_complement (hm : Minimal k s F) (S : State F k s)
    (c : Fin k) (hb : S.φ.b = 1) (U N : Finset F.Vertex)
    (hUB : U ⊆ S.φ.B) (hNL : N ⊆ S.φ.light c)
    (htwo : ∀ v ∈ N, 2 ≤ (neighbors F U v).card) :
    Independent F ((S.φ.B \ U) ∪ N) := by
  have hB := residual_one_independent hm S hb
  have hNmiss (n : F.Vertex) (hn : n ∈ N) : neighbors F S.φ.B n ⊆ U := by
    have hs : neighbors F U n ⊆ neighbors F S.φ.B n := Finset.filter_subset_filter _ hUB
    have hlow := htwo n hn
    have hhigh := (Finset.mem_filter.mp (hNL hn)).2
    rw [hb] at hhigh
    have he : neighbors F U n = neighbors F S.φ.B n :=
      Finset.eq_of_subset_of_card_le hs (by omega)
    exact fun _ hy => (Finset.mem_filter.mp (he.symm ▸ hy)).1
  apply (hB.mono Finset.sdiff_subset).union
    ((S.φ.cls_independent c).mono (hNL.trans (Finset.filter_subset _ _)))
  intro v hv w hw ha
  obtain ⟨hvB, hvU⟩ := Finset.mem_sdiff.mp hv
  exact hvU (hNmiss w hw (Finset.mem_filter.mpr ⟨hvB, ha.symm⟩))

/-- Resolve a Hall defect by moving the at most two contacts outside the
target set and coloring the complement. The target set contains the light
vertices, so the outside contacts are movable. -/
theorem matching_of_returns (hm : Minimal k s F) (S : State F k s)
    (c : Fin k) (hc : S.φ.Terminal c)
    (hmove : MovePreservation (F := F) (k := k) (s := s))
    (L : Finset F.Vertex) (hLC : L ⊆ S.φ.cls c) (hLL : S.φ.light c ⊆ L)
    (htwo : 2 ≤ (S.φ.cls c \ L).card)
    (Y : Finset F.Vertex) (hY : Y ⊆ S.φ.B) (hI : Independent F Y)
    (hdegree : ∀ y ∈ Y, (neighbors F (S.φ.cls c) y).card ≤ 2)
    (hreturn : ∀ x₁ ∈ S.φ.cls c \ L, ∀ x₂ ∈ S.φ.cls c \ L, x₁ ≠ x₂ →
      ∃ w, S.PairReturn c x₁ x₂ w ∧
        ∀ y ∈ Y, (neighbors F (S.φ.cls c) y).card = 2 → ¬ F.graph.Adj y w)
    (hcomplement : ∀ U ⊆ Y,
      let N := contacts F L U
      N.card + 1 = U.card → (∀ v ∈ N, 2 ≤ (neighbors F U v).card) →
        (F.induced ((S.φ.B \ U) ∪ N)).Equitable S.φ.b) :
    Nonempty (NeighborMatching F Y L) := by
  classical
  by_contra hno
  obtain ⟨U,hUY,hcard,hNtwo⟩ := minimal_hall_defect Y L hno
  let C := S.φ.cls c
  let N := contacts F L U
  let H := contacts F C U \ N
  have hUB : U ⊆ S.φ.B := hUY.trans hY
  have hIU : Independent F U := hI.mono hUY
  have hNL : N ⊆ L := fun _ hn => (mem_contacts.mp hn).1
  have hNC : N ⊆ C := hNL.trans hLC
  have houter := defect_outer_bound U L C hLC
    hcard hNtwo (fun y hy => hdegree y (hUY hy))
  have hHbound : H.card ≤ 2 := houter.1
  have hHD : H ⊆ C \ L := by
    intro v hv
    obtain ⟨hvC,u,hu,ha⟩ := mem_contacts.mp (Finset.mem_sdiff.mp hv).1
    exact Finset.mem_sdiff.mpr ⟨hvC,fun hvL =>
      (Finset.mem_sdiff.mp hv).2 (mem_contacts.mpr ⟨hvL,u,hu,ha⟩)⟩
  have hnonlight (v : F.Vertex) (hv : v ∈ C \ L) : v ∈ S.φ.nonlight c := by
    obtain ⟨hvC,hvL⟩ := Finset.mem_sdiff.mp hv
    refine Finset.mem_filter.mpr ⟨hvC,?_⟩
    by_contra hn
    exact hvL (hLL (Finset.mem_filter.mpr ⟨hvC,by omega⟩))
  have hout (x : F.Vertex) (hx : x ∈ C \ L) : x ∉ N :=
    fun hxN => (Finset.mem_sdiff.mp hx).2 (hNL hxN)
  have hJ : (F.induced ((S.φ.B \ U) ∪ N)).Equitable S.φ.b :=
    hcomplement U hUY hcard hNtwo
  have finish (ψ : State F k s) (hψ : S.SamePartition ψ)
      (hN : N ⊆ ψ.φ.cls ψ.φ.small)
      (hmiss : ∀ u ∈ U, ∀ v ∈ ψ.φ.cls ψ.φ.small \ N, ¬ F.graph.Adj u v) : False :=
    hm.bad (complete_small_replacement_of_equitable hm S ψ hψ U N hUB hN hcard.symm hIU hmiss hJ)
  by_cases hsmallH : H.card ≤ 1
  · have hex : ∃ x ∈ C \ L, ∀ v ∈ H, v = x := by
      by_cases hHne : H.Nonempty
      · obtain ⟨x,hx⟩ := hHne
        exact ⟨x,hHD hx,fun v hv => Finset.card_le_one.mp hsmallH v hv x hx⟩
      · have hpos : 0 < (C \ L).card := lt_of_lt_of_le (by decide) htwo
        obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
        exact ⟨x,hx,fun v hv => (hHne ⟨v,hv⟩).elim⟩
    obtain ⟨x,hx,hunique⟩ := hex
    obtain ⟨ψ,hψ,hsmall,hcls⟩ := expose_puncture hmove S c hc x
      (S.φ.nonlight_sub_movable hm c hc.1 (hnonlight x hx))
    apply finish ψ hψ
    · rw [hsmall,hcls]
      intro n hn
      exact Finset.mem_erase.mpr ⟨fun he => hout x hx (he ▸ hn),hNC hn⟩
    · intro u hu v hv ha
      have hvclass := (Finset.mem_sdiff.mp hv).1
      rw [hsmall,hcls] at hvclass
      have hvH : v ∈ H := Finset.mem_sdiff.mpr
        ⟨mem_contacts.mpr ⟨(Finset.mem_erase.mp hvclass).2,u,hu,ha⟩,(Finset.mem_sdiff.mp hv).2⟩
      exact (Finset.mem_erase.mp hvclass).1 (hunique v hvH)
  · have hHtwo : H.card = 2 := by omega
    obtain ⟨x₁, x₂, hne, hHpair⟩ := Finset.card_eq_two.mp hHtwo
    have hx₁ : x₁ ∈ H := hHpair ▸ Finset.mem_insert_self _ _
    have hx₂ : x₂ ∈ H := hHpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    obtain ⟨w,⟨_,_,ψ,hψ,hsmall,hcls⟩,havoid⟩ := hreturn x₁ (hHD hx₁) x₂ (hHD hx₂) hne
    have hmissW (u : F.Vertex) (hu : u ∈ U) : ¬ F.graph.Adj u w :=
      havoid u (hUY hu) (houter.2 hHtwo u hu)
    apply finish ψ hψ
    · rw [hsmall,hcls]
      intro n hn
      apply Finset.mem_insert_of_mem
      exact Finset.mem_erase.mpr ⟨fun he => hout x₂ (hHD hx₂) (he ▸ hn),
        Finset.mem_erase.mpr ⟨fun he => hout x₁ (hHD hx₁) (he ▸ hn),hNC hn⟩⟩
    · intro u hu v hv ha
      have hvclass := (Finset.mem_sdiff.mp hv).1
      rw [hsmall,hcls] at hvclass
      rcases Finset.mem_insert.mp hvclass with hvw | hvold
      · exact hmissW u hu (hvw ▸ ha)
      · have hvC := (Finset.mem_erase.mp (Finset.mem_erase.mp hvold).2).2
        have hvH : v ∈ H := Finset.mem_sdiff.mpr
          ⟨mem_contacts.mpr ⟨hvC,u,hu,ha⟩,(Finset.mem_sdiff.mp hv).2⟩
        rw [hHpair] at hvH
        rcases Finset.mem_insert.mp hvH with he | he
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hvold).2).1 he
        · exact (Finset.mem_erase.mp hvold).1 (Finset.mem_singleton.mp he)

theorem light_matching_of_returns (hm : Minimal k s F) (S : State F k s)
    (c : Fin k) (hc : S.φ.Terminal c)
    (hmove : MovePreservation (F := F) (k := k) (s := s)) (hreturn : S.PairReturns c)
    (htwo : 2 ≤ (S.φ.nonlight c).card)
    (Y : Finset F.Vertex) (hY : Y ⊆ S.φ.B) (hI : Independent F Y)
    (hdegree : ∀ y ∈ Y, (neighbors F (S.φ.cls c) y).card ≤ 2)
    (havoid : ∀ y ∈ Y, (neighbors F (S.φ.cls c) y).card = 2 →
      ∀ w ∈ S.φ.A \ S.φ.cls c, (∀ v ∈ S.φ.cls c, ¬ F.graph.Adj w v) → ¬ F.graph.Adj y w)
    (hcomplement : ∀ U ⊆ Y,
      let N := contacts F (S.φ.light c) U
      N.card + 1 = U.card → (∀ v ∈ N, 2 ≤ (neighbors F U v).card) →
        (F.induced ((S.φ.B \ U) ∪ N)).Equitable S.φ.b) :
    Nonempty (NeighborMatching F Y (S.φ.light c)) := by
  have hdiff : S.φ.cls c \ S.φ.light c = S.φ.nonlight c := by
    ext x
    simp [Almost.light,Almost.nonlight,not_le]
    exact Or.inl
  apply matching_of_returns hm S c hc hmove (S.φ.light c) (Finset.filter_subset _ _)
    (Finset.Subset.refl _) (hdiff.symm ▸ htwo) Y hY hI hdegree ?_ hcomplement
  intro x₁ hx₁ x₂ hx₂ hne
  obtain ⟨w,hw⟩ := hreturn x₁ (hdiff ▸ hx₁) x₂ (hdiff ▸ hx₂) hne
  exact ⟨w,hw,fun y hy hd => havoid y hy hd w hw.1 hw.2.1⟩

/-- The one-color complement is independent, so it has a one-coloring. -/
theorem one_matching_of_returns (hm : Minimal k s F) (S : State F k s)
    (c : Fin k) (hc : S.φ.Terminal c) (hb : S.φ.b = 1)
    (hmove : MovePreservation (F := F) (k := k) (s := s)) (hreturn : S.PairReturns c)
    (htwo : 2 ≤ (S.φ.nonlight c).card)
    (Y : Finset F.Vertex) (hY : Y ⊆ S.φ.B \ S.φ.exceptional c) (hI : Independent F Y) :
    Nonempty (NeighborMatching F Y (S.φ.light c)) := by
  have hYB : Y ⊆ S.φ.B := hY.trans Finset.sdiff_subset
  apply light_matching_of_returns hm S c hc hmove hreturn htwo Y hYB hI
  · intro y hy
    simpa [hb] using S.φ.residual_class_degree hm c hc.1 y (hYB hy)
  · intro y hy hdeg w hw hmiss ha
    exact (Finset.mem_sdiff.mp (hY hy)).2 (Finset.mem_filter.mpr
      ⟨hYB hy,hdeg,by rw [hb]; exact Nat.zero_le _,w,hw,ha,hmiss⟩)
  · intro U hUY
    dsimp only
    intro _ hNtwo
    let N := contacts F (S.φ.light c) U
    have hNL : N ⊆ S.φ.light c := fun _ hn => (mem_contacts.mp hn).1
    have hJ := one_defect_complement hm S c hb U N (hUY.trans hYB) hNL hNtwo
    rw [hb]
    exact hJ.equitable_one

end State

end
end ChenLihWu.Certificate
