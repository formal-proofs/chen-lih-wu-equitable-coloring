module

public import Certificate.Shift

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open Relation

namespace Almost

variable {F : FiniteGraph} {k s : ℕ}

/-- Expose a reachable class without asserting anything about the new
accessible set. Only the colors on the chosen route are changed. -/
theorem expose_raw (φ : Almost F k s) (P : Finset (Fin k)) (c : Fin k)
    (hc : c ∉ P)
    (hpath : ReflTransGen (fun i j => i ∉ P ∧ j ∉ P ∧ φ.Arc i j) c φ.small) :
    ∃ ψ : Almost F k s, ψ.uncolored = φ.uncolored ∧ ψ.small = c ∧
      ψ.cls c ⊆ φ.cls c ∧ ∀ d ∈ P, ψ.cls d = φ.cls d := by
  obtain ⟨ψ, hsmall, hsub, hfixed, hu⟩ :=
    φ.expose_preserving P c hc hpath (fun ψ => ψ.uncolored = φ.uncolored) rfl
      (by intros; assumption)
  exact ⟨ψ, hu, hsmall, hsub, hfixed⟩

def totalColor (φ : Almost F k s) (v : F.Vertex) : Fin k := (φ.color v).getD φ.small

theorem color_eq_some_total (φ : Almost F k s) {v : F.Vertex} (hv : v ≠ φ.uncolored) :
    φ.color v = some (φ.totalColor v) := by
  cases he : φ.color v with
  | none => exact (hv ((φ.uncolored_iff v).mp he)).elim
  | some c => simp [totalColor,he]

theorem total_fiber (φ : Almost F k s) (d : Fin k) :
    fiber φ.totalColor d = if d = φ.small then insert φ.uncolored (φ.cls d) else φ.cls d := by
  apply Finset.ext
  intro v
  rw [mem_fiber]
  by_cases hv : v = φ.uncolored
  · subst v
    have hnone := (φ.uncolored_iff φ.uncolored).mpr rfl
    by_cases hd : d = φ.small
    · simp [totalColor,hnone,hd]
    · simp [fiber,cls,totalColor,hnone,hd,Ne.symm hd]
  · have hcol := φ.color_eq_some_total hv
    by_cases hd : d = φ.small
    · simp [fiber,cls,hd,hv,hcol]
    · simp [fiber,cls,hd,hcol]

/-- Inserting the uncolored vertex into a missed small class gives an equitable coloring. -/
theorem complete (φ : Almost F k s) (hs : 0 < s)
    (hm : ∀ v ∈ φ.cls φ.small, ¬ F.graph.Adj φ.uncolored v) : F.Equitable k := by
  classical
  let col : F.graph.Coloring (Fin k) := SimpleGraph.Coloring.mk φ.totalColor (by
    intro v w hadj he
    by_cases hv : v = φ.uncolored
    · subst v
      have hu : φ.totalColor φ.uncolored = φ.small := by
        simp [totalColor,(φ.uncolored_iff φ.uncolored).mpr rfl]
      by_cases hw : w = φ.uncolored
      · subst w
        exact F.graph.irrefl hadj
      · have hwo := φ.color_eq_some_total hw
        have hws : w ∈ φ.cls φ.small := by
          simp only [cls,fiber,Finset.mem_filter,Finset.mem_univ,true_and]
          exact hwo.trans (congrArg some (he.symm.trans hu))
        exact hm w hws hadj
    · by_cases hw : w = φ.uncolored
      · subst w
        have hu : φ.totalColor φ.uncolored = φ.small := by
          simp [totalColor,(φ.uncolored_iff φ.uncolored).mpr rfl]
        have hvo := φ.color_eq_some_total hv
        have hvs : v ∈ φ.cls φ.small := by
          simp only [cls,fiber,Finset.mem_filter,Finset.mem_univ,true_and]
          exact hvo.trans (congrArg some (he.trans hu))
        exact hm v hvs hadj.symm
      · exact φ.proper v w (φ.totalColor v) hadj (φ.color_eq_some_total hv)
          ((φ.color_eq_some_total hw).trans (congrArg some he.symm)))
  have hfull (d : Fin k) : (fiber φ.totalColor d).card = s := by
    rw [φ.total_fiber d]
    by_cases hd : d = φ.small
    · have hnot : φ.uncolored ∉ φ.cls d := by
        simp [cls,fiber,(φ.uncolored_iff φ.uncolored).mpr rfl]
      rw [ite_eq_left hd,Finset.card_insert_of_notMem hnot]
      have hsize := φ.sizes d
      simp only [ite_eq_left hd] at hsize
      change (φ.cls d).card = s - 1 at hsize
      change (φ.cls d).card + 1 = s
      omega
    · simpa [hd,cls] using φ.sizes d
  have hclasses (d : Fin k) : colorClassSize col d = s := by
    simp only [colorClassSize,← Nat.card_eq_fintype_card]
    change Nat.card {v // φ.totalColor v = d} = s
    rw [← fiber_card]
    exact hfull d
  refine ⟨col,fun d e => ?_⟩
  rw [hclasses d,hclasses e]
  omega

theorem uncolored_sees {φ : Almost F k s} (hm : Minimal k s F) (c : Fin k)
    (hc : c ∈ φ.accessible) : ∃ v ∈ φ.cls c, F.graph.Adj φ.uncolored v := by
  have hs : 0 < s := by
    have hn : 0 < F.order := Fintype.card_pos_iff.mpr ⟨φ.uncolored⟩
    by_contra hsz
    have hz : s = 0 := by omega
    simp [hm.order_eq,hz] at hn
  by_contra hmiss
  push Not at hmiss
  have hpath : ReflTransGen (fun i j => i ∉ (∅ : Finset (Fin k)) ∧
      j ∉ (∅ : Finset (Fin k)) ∧ φ.Arc i j)
      c φ.small := by
    exact ReflTransGen.mono (fun _ _ h => ⟨by simp,by simp,h⟩) _ _
      (Finset.mem_filter.mp hc).2
  obtain ⟨ψ,hu,hsmall,hsub,_⟩ := φ.expose_raw ∅ c (by simp) hpath
  apply hm.bad
  apply ψ.complete hs
  rw [hu,hsmall]
  exact fun v hv => hmiss v (hsub hv)

theorem residual_sees (φ : Almost F k s) (hm : Minimal k s F)
    (y : F.Vertex) (hy : y ∈ φ.B) (d : Fin k) (hd : d ∈ φ.accessible) :
    ∃ z ∈ φ.cls d, F.graph.Adj y z := by
  classical
  cases hcol : φ.color y with
  | none =>
    have he := (φ.uncolored_iff y).mp hcol
    subst y
    exact uncolored_sees hm d hd
  | some c =>
    have hca : c ∉ φ.accessible := by
      intro hc
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,hc,hcol⟩)
    have hcd : c ≠ d := fun he => hca (he.symm ▸ hd)
    by_contra hn
    push Not at hn
    have harc : φ.Arc c d := ⟨hcd,y,by simpa [cls,fiber] using hcol,hn⟩
    apply hca
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((Finset.mem_filter.mp hd).2).head harc⟩

/-- Every accessible color occurs among the neighbors of a residual vertex. -/
theorem residual_neighbor_colors (φ : Almost F k s) (hm : Minimal k s F)
    (y : F.Vertex) (hy : y ∈ φ.B) :
    (neighbors F φ.A y).image φ.color = φ.accessible.image Option.some := by
  apply Finset.Subset.antisymm
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨c,hc,hcol⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    exact Finset.mem_image.mpr ⟨c,hc,hcol.symm⟩
  · intro d hd
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨x,hx,ha⟩ := φ.residual_sees hm y hy c hc
    have hcol : φ.color x = some c := by simpa [cls, fiber] using hx
    have hxA : x ∈ φ.A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc, hcol⟩
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxA, ha⟩, hcol⟩

theorem residual_accessible_degree (φ : Almost F k s) (hm : Minimal k s F)
    (y : F.Vertex) (hy : y ∈ φ.B) : φ.a ≤ (neighbors F φ.A y).card :=
  φ.card_le_neighbors_A_of_sees y φ.accessible (Finset.Subset.refl _) (φ.residual_sees hm y hy)

theorem residual_degree (φ : Almost F k s) (hm : Minimal k s F)
    (y : F.Vertex) (hy : y ∈ φ.B) : (neighbors F φ.B y).card ≤ φ.b := by
  have bound : φ.a + (neighbors F φ.B y).card ≤ k :=
    φ.residual_degree_add_seen_le hm y φ.accessible (Finset.Subset.refl _) (φ.residual_sees hm y hy)
  have hab := φ.a_add_b
  omega

end Almost

namespace State

/-- A legal move cannot take the only neighbor of a residual vertex out of
its source class: that source becomes small and must still see the vertex. -/
theorem legal_move_misses_solo {F : FiniteGraph} {k s : ℕ} (hm : Minimal k s F) (S : State F k s)
    (hmove : MovePreservation (F := F) (k := k) (s := s))
    {y : F.Vertex} (hy : y ∈ S.φ.B) (d : Fin k) (x : F.Vertex)
    (hd : d ≠ S.φ.small) (hx : x ∈ S.φ.cls d)
    (hmiss : ∀ v ∈ S.φ.cls S.φ.small, ¬ F.graph.Adj x v)
    (hsolo : (neighbors F (S.φ.cls d) y).card = 1) : ¬ F.graph.Adj y x := by
  obtain ⟨T,hST,hTs,hTd,_,_⟩ := S.move_with_classes hmove hd hx hmiss
  have hsee := T.φ.residual_sees hm y (hST.B_eq.symm ▸ hy) _ T.φ.small_accessible
  rw [hTs,hTd] at hsee
  exact not_adj_of_neighbor_in_erase hx hsolo.le hsee

/-- Every subset of the residual side admits an equitable coloring with the residual palette. -/
theorem equitable_of_subset_residual {F : FiniteGraph} {k s : ℕ} (hm : Minimal k s F)
    (S : State F k s) {X : Finset F.Vertex} (hX : X ⊆ S.φ.B) : (F.induced X).Equitable S.φ.b :=
  S.good X (fun v hv => (count_neighbors_mono hX v).trans (S.φ.residual_degree hm v (hX hv)))
    (fun _ hv hn => (hn (hX hv)).elim)

/-- Delete one residual vertex to obtain the balanced coloring of Lemma 3.3. -/
theorem balanced_residual {F : FiniteGraph} {k s : ℕ} (hm : Minimal k s F)
    (S : State F k s) (y : F.Vertex) (_hy : y ∈ S.φ.B) :
    (F.induced (S.φ.B.erase y)).Equitable S.φ.b :=
  S.equitable_of_subset_residual hm (Finset.erase_subset _ _)

end State

end
end ChenLihWu.Certificate
