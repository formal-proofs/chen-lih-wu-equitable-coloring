module

public import Certificate.ParitySwap
public import Certificate.CountListColor

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

variable {F : FiniteGraph} {p : ℕ}

/-- If all vertices see every other color, a set forced to be monochromatic
in every coloring has at most four vertices. Two Kempe components suffice:
each vertex in the set can have a repeated neighbor color in at most one. -/
theorem forced_color_card_le_four {Y : Finset F.Vertex} (hp : 3 ≤ p)
    (hd : ∀ v, (neighbors F Finset.univ v).card ≤ p)
    (f : F.graph.Coloring (Fin p))
    (hsee : ∀ v c, c ≠ f v → ∃ w, F.graph.Adj v w ∧ f w = c)
    (hY : ∀ g : F.graph.Coloring (Fin p), ∀ v ∈ Y, ∀ w ∈ Y, g v = g w) :
    Y.card ≤ 4 := by
  classical
  by_cases hne : Y.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  obtain ⟨y,hy⟩ := hne
  let a := f y
  let P : ClassPartition F p := {
    cls := fiber f
    independent := fun c v hv w hw h => f.valid h (by
      have h₁ : f v = c := by simpa [fiber] using hv
      have h₂ : f w = c := by simpa [fiber] using hw
      exact h₁.trans h₂.symm)
    disjoint := fun {i j} h => Finset.disjoint_left.mpr fun v hv hw => by
      have h₁ : f v = i := by simpa [fiber] using hv
      have h₂ : f v = j := by simpa [fiber] using hw
      exact h (h₁.symm.trans h₂) }
  have hc (v : F.Vertex) (i : Fin p) : v ∈ P.cls i ↔ f v = i := by
    simp [P,fiber]
  have hP : P.used = Finset.univ := by
    simp only [Finset.eq_univ_iff_forall,P.mem_used]
    exact fun v => ⟨f v,(hc v (f v)).mpr rfl⟩
  have hYa : Y ⊆ P.cls a := fun v hv => (hc v a).mpr (hY f v hv y hy)
  have hcap (v : F.Vertex) (i : Fin p) (hi : i ≠ f v) :
      (neighbors F (P.cls i) v).card ≤ 2 := by
    let J := (Finset.univ.erase (f v)).erase i
    have hJ : J.card = p-2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
      omega
    have h := P.degree_budget hd J (P.cls i) v
      (fun j hj => P.disjoint (Finset.mem_erase.mp hj).1) (fun j hj => by
        obtain ⟨w,ha,he⟩ := hsee v j (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
        exact ⟨w,(hc w j).mpr he,ha⟩)
    omega
  let low (i : Fin p) := Y.filter (fun v => (neighbors F (P.cls i) v).card ≤ 1)
  have hlow (i : Fin p) (hi : i ≠ a) : (low i).card ≤ 2 := by
    obtain ⟨C⟩ := swap_component (P.cls i) (P.cls a) (P.disjoint hi) (hYa hy)
    have hYC : Y ⊆ C.right := by
      intro v hv
      by_contra hn
      obtain ⟨Q,hQ,hQi,hQa,_⟩ := P.swap_sets hi C.left_sub C.right_sub C.left_misses C.right_misses
      obtain ⟨g,hg⟩ := Q.coloring (hQ.trans hP)
      have hgy : g y = i := (hg y i).mpr (hQi.symm ▸ Finset.mem_union_right _ C.anchor)
      have hgv : g v = a := (hg v a).mpr (hQa.symm ▸
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hYa hv,hn⟩))
      exact hi (hgy.symm.trans ((hY g y hy v hv).trans hgv))
    have hL (v : F.Vertex) (hv : v ∈ C.left) : (neighbors F (P.cls a) v).card ≤ 2 :=
      hcap v a (fun h => hi (((hc v i).mp (C.left_sub hv)).symm.trans h.symm))
    have hR (v : F.Vertex) (hv : v ∈ C.right) : (neighbors F (P.cls i) v).card ≤ 2 :=
      hcap v i (fun h => hi (h.trans ((hc v a).mp (C.right_sub hv))))
    have heL := Finset.sum_le_sum (s := C.left) (g := fun _ => 2) hL
    have heR := Finset.sum_le_sum (s := C.right \ low i) (g := fun _ => 2)
      (fun v hv => hR v (Finset.mem_sdiff.mp hv).1)
    have heY := Finset.sum_le_sum (s := low i) (g := fun _ => 1)
      (fun _ hv => (Finset.mem_filter.mp hv).2)
    have hsub : low i ⊆ C.right := (Finset.filter_subset _ _).trans hYC
    have hpart := Finset.card_sdiff_add_card_eq_card hsub
    have hsum := Finset.sum_sdiff (f := fun v => (neighbors F (P.cls i) v).card) hsub
    rw [C.left_sum] at heL
    rw [C.right_sum] at hsum
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.mul_one] at heL heR heY
    change C.edges ≤ C.left.card * 2 at heL
    change _ ≤ (C.right \ low i).card * 2 at heR
    change _ ≤ (low i).card at heY
    have hsize := C.size_le
    omega
  let I := Finset.univ.erase a
  have hI : 1 < I.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hI
  have hia := (Finset.mem_erase.mp hi).1
  have hja := (Finset.mem_erase.mp hj).1
  have hcover : Y ⊆ low i ∪ low j := by
    intro v hv
    have hva : f v = a := (hc v a).mp (hYa hv)
    by_contra h
    have hni : ¬ (neighbors F (P.cls i) v).card ≤ 1 :=
      fun hh => h (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hh⟩))
    have hnj : ¬ (neighbors F (P.cls j) v).card ≤ 1 :=
      fun hh => h (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,hh⟩))
    let J := ((Finset.univ.erase a).erase i).erase j
    have hJ : J.card = p-3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm,hj⟩),
        Finset.card_erase_of_mem hi,Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,Fintype.card_fin]
      omega
    have hk := P.degree_budget hd J (P.cls i ∪ P.cls j) v (fun d hd => by
      obtain ⟨hdj,hd⟩ := Finset.mem_erase.mp hd
      exact Finset.disjoint_union_right.mpr ⟨P.disjoint (Finset.mem_erase.mp hd).1,P.disjoint hdj⟩)
      (fun d hd => by
        have ha := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))).1
        obtain ⟨w,hw,he⟩ := hsee v d (hva.symm ▸ ha)
        exact ⟨w,(hc w d).mpr he,hw⟩)
    rw [count_neighbors_union (P.disjoint hij)] at hk
    omega
  have h := (Finset.card_le_card hcover).trans (Finset.card_union_le (low i) (low j))
  have hi := hlow i hia
  have hj := hlow j hja
  omega

end
end ChenLihWu.Certificate
