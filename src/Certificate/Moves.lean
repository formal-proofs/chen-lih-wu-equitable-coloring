module

public import Certificate.SingleExit

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

namespace Almost

variable {F : FiniteGraph} {k s : ℕ}

def moveColor (φ : Almost F k s) (x : F.Vertex) (v : F.Vertex) : Option (Fin k) :=
  if v = x then some φ.small else φ.color v

theorem move_fiber (φ : Almost F k s) {c : Fin k} {x : F.Vertex}
    (hc : c ≠ φ.small) (hx : x ∈ φ.cls c) (d : Fin k) :
    fiber (φ.moveColor x) (some d) =
      if d = c then (φ.cls c).erase x else
        if d = φ.small then insert x (φ.cls d) else φ.cls d := by
  have hxcol : φ.color x = some c := by simpa [cls,fiber] using hx
  apply Finset.ext
  intro v
  rw [mem_fiber]
  by_cases hv : v = x
  · subst v
    by_cases hdc : d = c
    · subst d
      simp [moveColor,Ne.symm hc]
    · by_cases hds : d = φ.small
      · subst d
        simp [moveColor,hdc]
      · simp [fiber,cls,moveColor,hdc,hds,hxcol,Ne.symm hdc,Ne.symm hds]
  · by_cases hdc : d = c
    · subst d
      simp [fiber,cls,moveColor,hv]
    · by_cases hds : d = φ.small
      · subst d
        simp [fiber,cls,moveColor,hv,hdc]
      · simp [fiber,cls,moveColor,hv,hdc,hds]

/-- A legal move is constructed, including properness and all class sizes. -/
def move (φ : Almost F k s) (c : Fin k) (x : F.Vertex)
    (hc : c ≠ φ.small) (hx : x ∈ φ.cls c)
    (hmiss : ∀ y ∈ φ.cls φ.small, ¬ F.graph.Adj x y) : Almost F k s := by
  have hxcol : φ.color x = some c := by simpa [cls,fiber] using hx
  have hxsmall : x ∉ φ.cls φ.small := by simp [cls,fiber,hxcol,hc]
  have hfull : (φ.cls c).card = s := by simpa [cls,hc] using φ.sizes c
  have hs : 0 < s := by
    have := Finset.card_pos.mpr ⟨x,hx⟩
    omega
  have hxu : x ≠ φ.uncolored := by
    intro he
    have hn := (φ.uncolored_iff x).mpr he
    simp [hxcol] at hn
  refine {
    color := φ.moveColor x
    uncolored := φ.uncolored
    small := c
    uncolored_iff := ?_
    proper := ?_
    sizes := ?_ }
  · intro v
    by_cases hv : v = x
    · subst v
      simp [moveColor,hxu]
    · simp [moveColor,hv,φ.uncolored_iff]
  · intro v w d hadj hvcol hwcol
    by_cases hv : v = x
    · subst v
      have hd : d = φ.small := by simpa [moveColor] using hvcol.symm
      subst d
      by_cases hw : w = x
      · subst w
        exact F.graph.irrefl hadj
      · have hwo : φ.color w = some φ.small := by simpa [moveColor,hw] using hwcol
        exact hmiss w (by simpa [cls,fiber] using hwo) hadj
    · by_cases hw : w = x
      · subst w
        have hd : d = φ.small := by simpa [moveColor] using hwcol.symm
        subst d
        have hvo : φ.color v = some φ.small := by simpa [moveColor,hv] using hvcol
        exact hmiss v (by simpa [cls,fiber] using hvo) hadj.symm
      · exact φ.proper v w d hadj (by simpa [moveColor,hv] using hvcol)
          (by simpa [moveColor,hw] using hwcol)
  · intro d
    rw [φ.move_fiber hc hx d]
    by_cases hdc : d = c
    · subst d
      simp [Finset.card_erase_of_mem hx,hfull]
    · by_cases hds : d = φ.small
      · subst d
        have hsmall : (φ.cls φ.small).card = s - 1 := by
          simpa [cls] using φ.sizes φ.small
        simp [hdc,hxsmall,hsmall]
        omega
      · simpa [hdc,hds,cls] using φ.sizes d

@[simp] theorem move_small (φ : Almost F k s) (c x hc hx hm) :
    (φ.move c x hc hx hm).small = c := rfl

theorem move_cls (φ : Almost F k s) (c x hc hx hm) (d : Fin k) :
    (φ.move c x hc hx hm).cls d = if d = c then (φ.cls c).erase x else
      if d = φ.small then insert x (φ.cls d) else φ.cls d :=
  φ.move_fiber hc hx d

theorem source_accessible (φ : Almost F k s) (c : Fin k) (x : F.Vertex)
    (hc : c ≠ φ.small) (hx : x ∈ φ.cls c)
    (hm : ∀ y ∈ φ.cls φ.small, ¬ F.graph.Adj x y) : c ∈ φ.accessible := by
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,Relation.ReflTransGen.single ⟨hc,x,hx,hm⟩⟩

theorem move_A (φ : Almost F k s) (c x hc hx hm)
    (hacc : (φ.move c x hc hx hm).accessible = φ.accessible) :
    (φ.move c x hc hx hm).A = φ.A := by
  have hca := φ.source_accessible c x hc hx hm
  have hsa := φ.small_accessible
  have hxcol : φ.color x = some c := by simpa [cls,fiber] using hx
  ext v
  simp only [A,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [hacc]
  change (∃ d ∈ φ.accessible, φ.moveColor x v = some d) ↔
    ∃ d ∈ φ.accessible, φ.color v = some d
  by_cases hv : v = x
  · subst v
    simp [moveColor,hxcol,hca,hsa]
  · simp [moveColor,hv]

end Almost

namespace State

variable {F : FiniteGraph} {k s : ℕ}

/-- Accessibility is the only substantive invariant needed for a legal move:
the partition, extremality and residual extension property follow in Lean. -/
def move (S : State F k s) (c : Fin k) (x : F.Vertex)
    (hc : c ≠ S.φ.small) (hx : x ∈ S.φ.cls c)
    (hm : ∀ y ∈ S.φ.cls S.φ.small, ¬ F.graph.Adj x y)
    (hacc : (S.φ.move c x hc hx hm).accessible = S.φ.accessible) : State F k s := by
  let ψ := S.φ.move c x hc hx hm
  have hA : ψ.A = S.φ.A := S.φ.move_A c x hc hx hm hacc
  have hB : ψ.B = S.φ.B := by simp [Almost.B,hA]
  have ha : ψ.a = S.φ.a := by simp [Almost.a,ψ,hacc]
  have hb : ψ.b = S.φ.b := by simp [Almost.b,ha]
  have hmax : ∀ χ : Almost F k s, χ.a ≤ ψ.a := fun χ => ha.symm ▸ S.maximal χ
  refine ⟨ψ,hmax,?_,?_,?_,?_⟩
  · simpa [ha] using S.accessible_ge
  · simpa [hb] using S.residual_pos
  · simpa only [Almost.GoodPartition,hb,hB] using S.good
  · intro hbψ
    obtain ⟨hext,hge⟩ := S.remaining_extremal (hb ▸ hbψ)
    refine ⟨⟨hmax,?_,?_⟩,ha.symm ▸ hge⟩
    · intro χ hχ
      rw [hA]
      exact hext.2.1 χ (hχ.trans ha)
    · intro χ hχ he
      rw [hB]
      exact hext.2.2 χ (hχ.trans ha) (by simpa [hA] using he)

theorem move_same (S : State F k s) (c x hc hx hm hacc) :
    S.SamePartition (S.move c x hc hx hm hacc) :=
  ⟨hacc,S.φ.move_A c x hc hx hm hacc⟩

end State

namespace Directed

open Relation
variable {α : Type} (r : α → α → Prop)

/-- Start at the last occurrence of the source on the route. -/
theorem first_avoiding_source {x y : α} (h : ReflTransGen r x y) (hne : x ≠ y) :
    ∃ d, d ≠ x ∧ r x d ∧ ReflTransGen (Avoid r x) d y := by
  have haux : ∀ {y}, ReflTransGen r x y → y = x ∨
      ∃ d, d ≠ x ∧ r x d ∧ ReflTransGen (Avoid r x) d y := by
    intro y h
    induction h with
    | refl => exact Or.inl rfl
    | @tail a b hxa hab ih =>
      by_cases hbx : b = x
      · exact Or.inl hbx
      · right
        rcases ih with rfl | ⟨d,hd,hxd,hda⟩
        · exact ⟨b,hbx,hab,.refl⟩
        · exact ⟨d,hd,hxd,hda.tail ⟨avoid_end_ne r hda hd,hbx,hab⟩⟩
  exact (haux h).resolve_left (Ne.symm hne)

theorem avoid_set_of_no_route {P : Finset α} {x o : α} (h : ReflTransGen r x o)
    (hP : ∀ c ∈ P, ¬ ReflTransGen r c o) :
    ReflTransGen (fun a b => a ∉ P ∧ b ∉ P ∧ r a b) x o := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b hab hbo ih =>
    exact ih.head ⟨fun ha => hP a ha (hbo.head hab),fun hb => hP b hb hbo,hab⟩

end Directed

end
end ChenLihWu.Certificate
