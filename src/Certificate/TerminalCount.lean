module

public import Certificate.Representatives

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open scoped BigOperators

namespace Almost

variable {F : FiniteGraph} {k s : ℕ}

def light (φ : Almost F k s) (c : Fin k) : Finset F.Vertex :=
  (φ.cls c).filter (fun x => (neighbors F φ.B x).card ≤ φ.b + 1)

def nonlight (φ : Almost F k s) (c : Fin k) : Finset F.Vertex :=
  (φ.cls c).filter (fun x => φ.b + 1 < (neighbors F φ.B x).card)

/-- Turn the structural two-vertex statement into the numerical capacity. -/
theorem light_card_bound (φ : Almost F k s) (c : Fin k) (hc : c ≠ φ.small)
    (htwo : 2 ≤ (φ.nonlight c).card) : ((φ.light c).card : ℚ) ≤ (s : ℚ) - 2 := by
  have hfull : (φ.cls c).card = s := by simpa [cls,hc] using φ.sizes c
  have hsplit : (φ.light c).card + (φ.nonlight c).card = s := by
    simpa only [light,nonlight,not_le,hfull] using
      (Finset.card_filter_add_card_filter_not (s := φ.cls c)
        (fun x => (neighbors F φ.B x).card ≤ φ.b + 1))
  have hle : (φ.light c).card + 2 ≤ s := by omega
  have hq : ((φ.light c).card : ℚ) + 2 ≤ s := by exact_mod_cast hle
  linarith

end Almost

/-- The clique hypotheses of Lemma 6.8, without candidate or proposal data. -/
def ResidualCliqueFamily (F : FiniteGraph) (b : ℕ) (B : Finset F.Vertex)
    (blocks : Finset (Finset F.Vertex)) : Prop :=
  (blocks : Set (Finset F.Vertex)).PairwiseDisjoint id ∧
    ∀ Q ∈ blocks, Q ⊆ B ∧ Q.card = b ∧ Clique F Q ∧
      (∑ y ∈ Q, (neighbors F (B \ Q) y).card) ≤ if b = 2 then 0 else 1

/-- A matching includes its actual adjacent endpoints, not just a cardinal bound. -/
structure NeighborMatching (F : FiniteGraph) (Y L : Finset F.Vertex) where
  embedding : {y // y ∈ Y} ↪ {v // v ∈ L}
  adjacent : ∀ y, F.graph.Adj y.val (embedding y).val

theorem NeighborMatching.card_le {F : FiniteGraph} {Y L : Finset F.Vertex}
    (M : NeighborMatching F Y L) : Y.card ≤ L.card := by
  have h := Fintype.card_le_of_injective M.embedding M.embedding.injective
  simpa only [Fintype.card_coe] using h

namespace Representatives

variable {F : FiniteGraph} {b : ℕ} {B C : Finset F.Vertex}

theorem clique_family (D : Representatives F b B C) :
    ResidualCliqueFamily F b B D.blocks := by
  refine ⟨D.block_disjoint,?_⟩
  intro Q hQ
  exact ⟨D.block_sub Q hQ,D.block_card Q hQ,D.block_clique Q hQ,D.block_boundary Q hQ⟩

/-- A block has at least one permitted representative when the residual palette
has at least two colors. -/
theorem exists_candidate_selection (D : Representatives F b B C) (hb : 2 ≤ b) :
    ∃ f : {Q // Q ∈ D.blocks} → F.Vertex, ∀ Q, f Q ∈ D.candidates Q.val := by
  have h (Q : {Q // Q ∈ D.blocks}) : (D.candidates Q.val).Nonempty := by
    have := D.candidates_card Q.val Q.property
    exact Finset.card_pos.mp (by omega)
  exact ⟨fun Q => (h Q).choose, fun Q => (h Q).choose_spec⟩

/-- The singleton representatives together with the selected candidate of each
block in `I`. Taking all blocks gives the selection in Lemma 7.1(i); partial
selections are used in the reservation argument of Lemma 7.1(ii). -/
def chosen (D : Representatives F b B C)
    (I : Finset {Q // Q ∈ D.blocks}) (f : {Q // Q ∈ D.blocks} → F.Vertex) :
    Finset F.Vertex := D.singletons ∪ I.image f

theorem pick_injective (D : Representatives F b B C)
    {f : {Q // Q ∈ D.blocks} → F.Vertex}
    (hf : ∀ Q, f Q ∈ D.candidates Q.val) : Function.Injective f := by
  intro Q R he
  apply Subtype.ext
  by_contra hQR
  exact Finset.disjoint_left.mp (D.block_disjoint Q.property R.property hQR)
    (D.candidates_sub Q.val Q.property (hf Q))
    (he.symm ▸ D.candidates_sub R.val R.property (hf R))

theorem chosen_card (D : Representatives F b B C)
    (I : Finset {Q // Q ∈ D.blocks}) {f : {Q // Q ∈ D.blocks} → F.Vertex}
    (hf : ∀ Q, f Q ∈ D.candidates Q.val) :
    (D.chosen I f).card = D.singletons.card + I.card := by
  have hd : Disjoint D.singletons (I.image f) := by
    apply Finset.disjoint_left.mpr
    intro v hv hi
    obtain ⟨Q,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.disjoint_left.mp (D.block_singletons Q.val Q.property)
      (D.candidates_sub Q.val Q.property (hf Q)) hv
  rw [chosen,Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (D.pick_injective hf)]

theorem chosen_sub (D : Representatives F b B C)
    (I : Finset {Q // Q ∈ D.blocks}) {f : {Q // Q ∈ D.blocks} → F.Vertex}
    (hf : ∀ Q, f Q ∈ D.candidates Q.val) : D.chosen I f ⊆ B := by
  intro v hv
  rcases Finset.mem_union.mp hv with hv | hv
  · exact D.singletons_sub hv
  · obtain ⟨Q,_,rfl⟩ := Finset.mem_image.mp hv
    exact D.block_sub Q.val Q.property (D.candidates_sub Q.val Q.property (hf Q))

theorem chosen_independent (D : Representatives F b B C)
    (I : Finset {Q // Q ∈ D.blocks}) {f : {Q // Q ∈ D.blocks} → F.Vertex}
    (hf : ∀ Q, f Q ∈ D.candidates Q.val) : Independent F (D.chosen I f) := by
  intro v hv w hw
  rcases Finset.mem_union.mp hv with hv | hv <;>
    rcases Finset.mem_union.mp hw with hw | hw
  · exact D.singletons_independent v hv w hw
  · obtain ⟨Q,_,rfl⟩ := Finset.mem_image.mp hw
    exact fun h => D.candidates_miss_singletons Q.val Q.property _ (hf Q) v hv h.symm
  · obtain ⟨Q,_,rfl⟩ := Finset.mem_image.mp hv
    exact D.candidates_miss_singletons Q.val Q.property _ (hf Q) w hw
  · obtain ⟨Q,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨R,_,rfl⟩ := Finset.mem_image.mp hw
    by_cases he : Q = R
    · subst R
      exact F.graph.irrefl
    · exact D.candidates_miss_other Q.val Q.property R.val R.property
        (fun he' => he (Subtype.ext he')) _ (hf Q) _ (hf R)

theorem chosen_cover (D : Representatives F b B C)
    (I : Finset {Q // Q ∈ D.blocks}) {f : {Q // Q ∈ D.blocks} → F.Vertex}
    (hf : ∀ Q, f Q ∈ D.candidates Q.val) (v : F.Vertex) (hv : v ∈ D.chosen I f) :
    (neighbors F C v).card = 1 ∨ ∃ Q ∈ D.blocks, v ∈ Q := by
  rcases Finset.mem_union.mp hv with hv | hv
  · exact Or.inl (D.solo v hv)
  · obtain ⟨Q,_,rfl⟩ := Finset.mem_image.mp hv
    exact Or.inr ⟨Q.val,Q.property,D.candidates_sub Q.val Q.property (hf Q)⟩

/-- Choose one permitted vertex per clique. Disjointness proves that the
choice contributes exactly one new representative per clique, and the data's
pairwise nonadjacency proves independence of the whole chosen set. -/
theorem choose_independent (D : Representatives F b B C) (hb : 2 ≤ b) :
    ∃ Y : Finset F.Vertex, Y ⊆ B ∧ Independent F Y ∧
      Y.card = D.singletons.card + D.blocks.card ∧
      ∀ y ∈ Y, (neighbors F C y).card = 1 ∨ ∃ Q ∈ D.blocks, y ∈ Q := by
  obtain ⟨pick, hpick⟩ := D.exists_candidate_selection hb
  exact ⟨D.chosen Finset.univ pick, D.chosen_sub _ hpick, D.chosen_independent _ hpick,
    by simpa using D.chosen_card Finset.univ hpick, D.chosen_cover _ hpick⟩

theorem wp_eq_card (D : Representatives F b B C) {Y : Finset F.Vertex}
    (hcard : Y.card = D.singletons.card + D.blocks.card) (hp : D.proposals = ∅) :
    D.wp = (Y.card : ℚ) := by
  simp only [wp,hp,Finset.card_empty,Nat.cast_zero,zero_div,add_zero,hcard,Nat.cast_add]

end Representatives

end
end ChenLihWu.Certificate
