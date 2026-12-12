module

public import Certificate.MoveAccessibility

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open Relation

namespace Almost

variable {F : FiniteGraph} {k s : ℕ}

def verticesOfColors (φ : Almost F k s) (U : Finset (Fin k)) : Finset F.Vertex :=
  Finset.univ.filter (fun v => ∃ c ∈ U, φ.color v = some c)

theorem mem_verticesOfColors (φ : Almost F k s) (U : Finset (Fin k)) (v : F.Vertex) :
    v ∈ φ.verticesOfColors U ↔ ∃ d ∈ U, v ∈ φ.cls d := by
  simp [verticesOfColors,cls,fiber]

/-- The arc-to-small case of manuscript Lemma 5.3 for families of full
accessible colors. -/
def DegreeObstruction (φ : Almost F k s) : Prop :=
  ∀ U : Finset (Fin k), U ⊂ φ.accessible → φ.small ∉ U → (∃ c ∈ U, φ.Arc c φ.small) →
    ∃ v ∈ φ.B ∪ φ.verticesOfColors U,
      φ.b + U.card < (neighbors F (φ.B ∪ φ.verticesOfColors U) v).card

theorem move_cls_sub (φ : Almost F k s) (c x hc hx hm) (d : Fin k)
    (hd : d ≠ φ.small) : (φ.move c x hc hx hm).cls d ⊆ φ.cls d := by
  rw [φ.move_cls c x hc hx hm d]
  by_cases hdc : d = c
  · subst d
    rw [ite_eq_left rfl]
    exact Finset.erase_subset _ _
  · rw [ite_eq_right hdc,ite_eq_right hd]

theorem arc_survives_move (φ : Almost F k s) (c x hc hx hm) (a d : Fin k)
    (hac : a ≠ c) (has : a ≠ φ.small) (hds : d ≠ φ.small) (harc : φ.Arc a d) :
    (φ.move c x hc hx hm).Arc a d := by
  obtain ⟨had,y,hy,hmiss⟩ := harc
  refine ⟨had,y,?_,?_⟩
  · rw [φ.move_cls c x hc hx hm a,ite_eq_right hac,ite_eq_right has]
    exact hy
  · exact fun z hz => hmiss z (φ.move_cls_sub c x hc hx hm d hds hz)

end Almost

namespace State

variable {F : FiniteGraph} {k s : ℕ}

/-- The vertices lost from accessibility are precisely the newly residual
vertices; neither changed class is lost. -/
theorem moved_residual (hm : Minimal k s F) (S : State F k s) (c : Fin k) (x : F.Vertex)
    (hc : c ≠ S.φ.small) (hx : x ∈ S.φ.cls c)
    (hmiss : ∀ y ∈ S.φ.cls S.φ.small, ¬ F.graph.Adj x y) :
    let ψ := S.φ.move c x hc hx hmiss
    ψ.B = S.φ.B ∪ S.φ.verticesOfColors (S.φ.accessible \ ψ.accessible) := by
  classical
  let ψ := S.φ.move c x hc hx hmiss
  have hsub : ψ.accessible ⊆ S.φ.accessible := move_no_new hm S c x hc hx hmiss
  have hca := S.φ.source_accessible c x hc hx hmiss
  have hcn : c ∈ ψ.accessible := ψ.small_accessible
  have hsn : S.φ.small ∈ ψ.accessible := S.φ.old_small_accessible c x hc hx hmiss
  have hxcol : S.φ.color x = some c := by simpa [Almost.cls,fiber] using hx
  change ψ.B = _
  ext v
  simp only [Almost.B,Almost.A,Almost.verticesOfColors,Finset.mem_union,Finset.mem_sdiff,
    Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hv : v = x
  · subst v
    have hψx : ψ.color x = some S.φ.small := by simp [ψ,Almost.move,Almost.moveColor]
    simp [hψx,hxcol,hca,hsn]
    exact hcn
  · have hψv : ψ.color v = S.φ.color v := by simp [ψ,Almost.move,Almost.moveColor,hv]
    cases hcol : S.φ.color v with
    | none => simp [hψv,hcol]
    | some d =>
      have hdsub : d ∈ ψ.accessible → d ∈ S.φ.accessible := fun hd => hsub hd
      simp [hψv,hcol]
      tauto

/-- Lemma 5.5(i) follows from the degree obstruction. Any lost color
family has a disappearing arc into the old small color. -/
theorem move_preserves_of_obstruction (hm : Minimal k s F) (S : State F k s)
    (hobs : S.φ.DegreeObstruction) (c : Fin k) (x : F.Vertex)
    (hc : c ≠ S.φ.small) (hx : x ∈ S.φ.cls c)
    (hmiss : ∀ y ∈ S.φ.cls S.φ.small, ¬ F.graph.Adj x y) :
    (S.φ.move c x hc hx hmiss).accessible = S.φ.accessible := by
  classical
  let ψ := S.φ.move c x hc hx hmiss
  have hsub : ψ.accessible ⊆ S.φ.accessible := move_no_new hm S c x hc hx hmiss
  apply Finset.Subset.antisymm hsub
  by_contra hn
  obtain ⟨d,hd,hnd⟩ := Finset.not_subset.mp hn
  let U := S.φ.accessible \ ψ.accessible
  have hdU : d ∈ U := Finset.mem_sdiff.mpr ⟨hd,hnd⟩
  have hcn : c ∈ ψ.accessible := ψ.small_accessible
  have hsn : S.φ.small ∈ ψ.accessible := S.φ.old_small_accessible c x hc hx hmiss
  have hsout : S.φ.small ∉ U := fun h => (Finset.mem_sdiff.mp h).2 hsn
  have hproper : U ⊂ S.φ.accessible := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.sdiff_subset,?_⟩
    intro he
    exact hsout (he.symm ▸ S.φ.small_accessible)
  obtain ⟨a,ha,b,hb,hab,hbo⟩ := Directed.exit_on_route S.φ.Arc
    (Finset.mem_filter.mp hd).2 hdU hsout
  have hbOld : b ∈ S.φ.accessible := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbo⟩
  have hbNew : b ∈ ψ.accessible := by
    by_contra hbNew
    exact hb (Finset.mem_sdiff.mpr ⟨hbOld,hbNew⟩)
  have hac : a ≠ c := by intro he; subst a; exact (Finset.mem_sdiff.mp ha).2 hcn
  have has : a ≠ S.φ.small := by intro he; subst a; exact hsout ha
  have hbs : b = S.φ.small := by
    by_contra hbs
    have hnewarc := S.φ.arc_survives_move c x hc hx hmiss a b hac has hbs hab
    have hnewa : a ∈ ψ.accessible := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,((Finset.mem_filter.mp hbNew).2).head hnewarc⟩
    exact (Finset.mem_sdiff.mp ha).2 hnewa
  have haroot : ∃ a ∈ U, S.φ.Arc a S.φ.small := ⟨a,ha,hbs ▸ hab⟩
  obtain ⟨v,hv,hlower⟩ := hobs U hproper hsout haroot
  have hB : ψ.B = S.φ.B ∪ S.φ.verticesOfColors U := moved_residual hm S c x hc hx hmiss
  have hvψ : v ∈ ψ.B := hB.symm ▸ hv
  have hupper := ψ.residual_degree hm v hvψ
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  change U.card + ψ.a = S.φ.a at hcard
  have hsumOld := S.φ.a_add_b
  have hsumNew := ψ.a_add_b
  have hbnum : ψ.b = S.φ.b + U.card := by omega
  rw [hbnum,hB] at hupper
  omega

end State

end
end ChenLihWu.Certificate
