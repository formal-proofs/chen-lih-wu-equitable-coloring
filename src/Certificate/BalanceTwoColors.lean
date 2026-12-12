module

public import Certificate.CountTwoColors
public import Certificate.CliqueAttachmentCut

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

variable {F : FiniteGraph} {p : ℕ}

/-- A proper coloring can be balanced if every two-color subgraph of every
proper coloring has maximum degree at most two. -/
theorem equitable_of_two_color_degree
    (hcol : F.graph.Colorable p)
    (hD : ∀ (f : F.graph.Coloring (Fin p)) v c, (neighbors F (fiber f c) v).card ≤ 2) :
    F.Equitable p := by
  classical
  let cost (P : ClassPartition F p) := ∑ c, (P.cls c).card ^ 2
  let M (n : ℕ) := ∃ P : ClassPartition F p, P.used = Finset.univ ∧ cost P = n
  obtain ⟨f⟩ := hcol
  have hM : ∃ n, M n := ⟨_,ClassPartition.ofColoring f,ClassPartition.ofColoring_used f,rfl⟩
  obtain ⟨P,hP,hmin⟩ := Nat.find_spec hM
  obtain ⟨g,hg⟩ := P.coloring hP
  have hcls (c : Fin p) : P.cls c = fiber g c := by
    ext v
    simpa [fiber] using (hg v c).symm
  have hcnt (c : Fin p) : colorClassSize g c = (P.cls c).card := by
    rw [hcls,colorClassSize,fiber_card,Nat.card_eq_fintype_card]
  refine ⟨g,fun i j => ?_⟩
  have hbnd (a b : Fin p) : (P.cls a).card ≤ (P.cls b).card+1 := by
    by_contra! hn
    have hab : a ≠ b := fun h => by rw [h] at hn; omega
    let X := P.cls a ∪ P.cls b
    let f₂ (v : F.Vertex) : Fin 2 := if v ∈ P.cls a then 0 else 1
    have hX : TwoColorableOn F X := by
      refine ⟨f₂,fun _ _ => Finset.mem_univ _,?_⟩
      intro v hv w hw ha he
      by_cases hv' : v ∈ P.cls a <;> by_cases hw' : w ∈ P.cls a
      · exact P.independent a v hv' w hw' ha
      · simp [f₂,hv',hw'] at he
      · simp [f₂,hv',hw'] at he
      · exact P.independent b v ((Finset.mem_union.mp hv).resolve_left hv')
          w ((Finset.mem_union.mp hw).resolve_left hw') ha
    have hdeg (v : F.Vertex) (hv : v ∈ X) : (neighbors F X v).card ≤ 2 := by
      rcases Finset.mem_union.mp hv with hv | hv
      · have hsub : neighbors F X v ⊆ neighbors F (P.cls b) v := by
          intro w hw
          obtain ⟨hw,ha⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_filter.mpr ⟨(Finset.mem_union.mp hw).resolve_left
            (fun h => P.independent a v hv w h ha),ha⟩
        exact (Finset.card_le_card hsub).trans (hcls b ▸ hD g v b)
      · have hsub : neighbors F X v ⊆ neighbors F (P.cls a) v := by
          intro w hw
          obtain ⟨hw,ha⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_filter.mpr ⟨(Finset.mem_union.mp hw).resolve_right
            (fun h => P.independent b v hv w h ha),ha⟩
        exact (Finset.card_le_card hsub).trans (hcls a ▸ hD g v a)
    obtain ⟨e,he⟩ := equitable_two_of_colorable hX hdeg
    obtain ⟨C,hC,hCc,_⟩ := ClassPartition.of_induced_profile e
    let L := C.cls 0
    let R := C.cls 1
    have hLR : L ∪ R = X := by
      rw [← hC]
      ext v
      rw [C.mem_used,Finset.mem_union]
      constructor
      · rintro (h | h)
        · exact ⟨0,h⟩
        · exact ⟨1,h⟩
      · rintro ⟨i,hi⟩
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr hi
    have hdis : Disjoint L R := C.disjoint (show (0 : Fin 2) ≠ 1 by decide)
    have hL : L.card = colorClassSize e 0 := by rw [hCc,fiber_card,Nat.card_eq_fintype_card]; rfl
    have hR : R.card = colorClassSize e 1 := by rw [hCc,fiber_card,Nat.card_eq_fintype_card]; rfl
    have hbal : L.card ≤ R.card+1 ∧ R.card ≤ L.card+1 := by rw [hL,hR]; exact he 0 1
    have hsum : L.card + R.card = (P.cls a).card + (P.cls b).card := by
      rw [← Finset.card_union_of_disjoint hdis,hLR,Finset.card_union_of_disjoint (P.disjoint hab)]
    let Q := P.replacePair a b hab L R hdis (C.independent 0) (C.independent 1) hLR
    have hQ : Q.used = Finset.univ := (P.replacePair_used _ _ _ _ _ _ _ _ _).trans hP
    have hQa : Q.cls a = L := by simp [Q,ClassPartition.replacePair_cls]
    have hQb : Q.cls b = R := by simp [Q,ClassPartition.replacePair_cls,hab.symm]
    let Z := ((Finset.univ : Finset (Fin p)).erase a).erase b
    have hcost (T : ClassPartition F p) :
        cost T = (∑ c ∈ Z, (T.cls c).card^2) + (T.cls b).card^2 + (T.cls a).card^2 := by
      have h₁ := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin p)))
        (fun c => (T.cls c).card^2) (Finset.mem_univ a)
      have h₂ := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin p)).erase a)
        (fun c => (T.cls c).card^2) (Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ b⟩)
      change (∑ c ∈ (Finset.univ : Finset (Fin p)).erase a, (T.cls c).card^2) + _ = cost T at h₁
      rw [← h₁,← h₂]
    have hsame : ∑ c ∈ Z, (Q.cls c).card^2 = ∑ c ∈ Z, (P.cls c).card^2 := by
      apply Finset.sum_congr rfl
      intro c hc
      have hb := (Finset.mem_erase.mp hc).1
      have ha := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1
      simp [Q,ClassPartition.replacePair_cls,ha,hb]
    have hlt : L.card^2+R.card^2 < (P.cls a).card^2+(P.cls b).card^2 := by
      let A : ℤ := (P.cls a).card
      let B : ℤ := (P.cls b).card
      let L' : ℤ := L.card
      let R' : ℤ := R.card
      have hp : 2 ≤ A-B := by dsimp [A,B]; omega
      have hq₁ : L'-R' ≤ 1 := by dsimp [L',R']; omega
      have hq₂ : -1 ≤ L'-R' := by dsimp [L',R']; omega
      have heq : L'+R' = A+B := by dsimp [L',R',A,B]; exact_mod_cast hsum
      have hsq₁ : 4 ≤ (A-B)^2 := by nlinarith [mul_nonneg (show 0 ≤ A-B-2 by omega) (show 0 ≤ A-B+2 by omega)]
      have hsq₂ : (L'-R')^2 ≤ 1 := by
        nlinarith [mul_nonneg (show 0 ≤ 1-(L'-R') by omega) (show 0 ≤ 1+(L'-R') by omega)]
      have htotal := congrArg (fun x : ℤ => x^2) heq
      have hlt : L'^2+R'^2 < A^2+B^2 := by nlinarith
      dsimp [L',R',A,B] at hlt
      exact_mod_cast hlt
    have hlt' : cost Q < Nat.find hM := by
      rw [← hmin,hcost Q,hcost P,hsame,hQa,hQb]
      omega
    exact Nat.find_min hM hlt' ⟨Q,hQ,rfl⟩
  simp only [hcnt]
  exact ⟨hbnd i j,hbnd j i⟩

end
end ChenLihWu.Certificate
