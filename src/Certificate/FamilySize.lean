module

public import Certificate.FamilyContacts
public import Certificate.FamilyRecolor

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators
open Relation

namespace SingleExit

variable {F : FiniteGraph} {k s : ℕ} {S : State F k s}

/-- Lemma 6.1's size bound from the movable-degree excess in one member. -/
theorem size_at_least_palette (hm : Minimal k s F) (R : SingleExit S)
    (hmove : State.MovePreservation (F := F) (k := k) (s := s)) (hcontact : S.TreeContact) :
    S.φ.b ≤ R.members.card := by
  obtain ⟨c,hc⟩ := R.nonempty
  have hlo := S.movable_excess_of_contact hm hmove hcontact c (R.terminal c hc)
  by_contra hn
  have hu : (∑ x ∈ S.φ.movable c, (neighbors F S.φ.B x).card) ≤
      2 * S.φ.b * (S.φ.movable c).card := by
    calc
      _ ≤ ∑ _x ∈ S.φ.movable c, 2 * S.φ.b := Finset.sum_le_sum fun x hx => by
        have hd := R.member_degree hm S c hc x (Finset.mem_filter.mp hx).1
        omega
      _ = _ := by simp [Nat.mul_comm]
  omega

def maxResidualVertices (R : SingleExit S) : Finset F.Vertex :=
  (R.members.biUnion S.φ.cls).filter
    (fun x => (neighbors F S.φ.B x).card = S.φ.b + R.members.card + 1)

private theorem max_mem (R : SingleExit S) {x : F.Vertex} (hx : x ∈ R.maxResidualVertices) :
    ∃ c ∈ R.members, x ∈ S.φ.cls c := Finset.mem_biUnion.mp (Finset.mem_filter.mp hx).1

theorem max_misses (hm : Minimal k s F) (R : SingleExit S)
    {x : F.Vertex} (hx : x ∈ R.maxResidualVertices) (d : Fin k) (hd : d ∈ insert R.exit R.members) :
    ∀ y ∈ S.φ.cls d, ¬ F.graph.Adj x y := by
  obtain ⟨c,hc,hxc⟩ := R.max_mem hx
  exact R.member_misses_at_degree hm hc hxc (Finset.mem_filter.mp hx).2 d hd

theorem two_max_residual_vertices (hm : Minimal k s F) (R : SingleExit S)
    (hmove : State.MovePreservation (F := F) (k := k) (s := s)) (hcontact : S.TreeContact)
    (hr : R.members.card = S.φ.b) {c : Fin k} (hc : c ∈ R.members) :
    2 ≤ (S.φ.cls c ∩ R.maxResidualVertices).card := by
  classical
  let M := S.φ.movable c
  let X := R.maxResidualVertices
  have hlo := S.movable_excess_of_contact hm hmove hcontact c (R.terminal c hc)
  have hup : (∑ x ∈ M, (neighbors F S.φ.B x).card) ≤
      2 * S.φ.b * M.card + (M.filter (· ∈ X)).card := by
    calc
      _ ≤ ∑ x ∈ M, (2 * S.φ.b + if x ∈ X then 1 else 0) := by
        apply Finset.sum_le_sum
        intro x hx
        have hxc := (Finset.mem_filter.mp hx).1
        have hd := R.member_degree hm S c hc x hxc
        split_ifs with h
        · omega
        · have hn : (neighbors F S.φ.B x).card ≠ 2 * S.φ.b + 1 := by
            intro he
            apply h
            exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c,hc,hxc⟩,by omega⟩
          omega
      _ = _ := by
        have hconst : (∑ _x ∈ M, 2 * S.φ.b) = 2 * S.φ.b * M.card := by
          simp [Nat.mul_comm]
        have hcount : (∑ x ∈ M, if x ∈ X then 1 else 0) = (M.filter (· ∈ X)).card := by
          rw [← Finset.sum_filter]
          exact Finset.sum_const_nat (fun _ _ => rfl) |>.trans (Nat.mul_one _)
        rw [Finset.sum_add_distrib,hconst,hcount]
  have hsub : M.filter (· ∈ X) ⊆ S.φ.cls c ∩ X := by
    intro x hx
    obtain ⟨hxM,hxX⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hxM).1,hxX⟩
  have hcard := Finset.card_le_card hsub
  change 2 * S.φ.b * M.card + 2 ≤ ∑ x ∈ M, (neighbors F S.φ.B x).card at hlo
  change 2 ≤ (S.φ.cls c ∩ X).card
  omega

/-- The redistribution used in Lemma 6.5 exposes each required puncture
using one shift to the exit and swaps of the maximum-degree vertices. -/
private theorem expose_reassigned_puncture (hm : Minimal k s F) (R : SingleExit S)
    (hmove : State.MovePreservation (F := F) (k := k) (s := s)) (hcontact : S.TreeContact)
    (hr : R.members.card = S.φ.b) {c : Fin k} (hc : c ∈ R.members)
    {Y : Finset F.Vertex} (hY : Y ⊆ R.maxResidualVertices)
    (hYc : Y.card = (S.φ.cls c ∩ R.maxResidualVertices).card)
    {x : F.Vertex} (hx : x ∈ S.φ.nonlight c ∩ (S.φ.cls c \ R.maxResidualVertices) ∪ Y) :
    S.CanBeSmall (((S.φ.cls c \ R.maxResidualVertices) ∪ Y).erase x) := by
  classical
  let W := R.maxResidualVertices
  obtain ⟨T,hST,hTs,hTsub,hTfix⟩ := R.expose_exit hmove
  have hTm : T.φ.small ∉ R.members := hTs.symm ▸ R.exit_notMem
  have hcover (v : F.Vertex) (hv : v ∈ W) : ∃ d ∈ R.members, v ∈ T.φ.cls d := by
    obtain ⟨d,hd,hv⟩ := R.max_mem hv
    exact ⟨d,hd,(hTfix d hd).symm ▸ hv⟩
  have hmiss (v : F.Vertex) (hv : v ∈ W) (d : Fin k) (hd : d ∈ insert T.φ.small R.members)
      (z : F.Vertex) (hz : z ∈ T.φ.cls d) : ¬ F.graph.Adj v z := by
    rw [hTs] at hd
    exact R.max_misses hm hv d hd z (hTsub d hd hz)
  obtain ⟨U,hTU,hUs,hUc,hUoff,hUremain⟩ :=
    T.assign_to_class hmove R.members hTm W hcover hmiss c hc Y hY (by rwa [hTfix c hc])
  have hUE : U.φ.cls R.exit = T.φ.cls R.exit := hUoff R.exit R.exit_notMem
  have hUexit : U.φ.small = R.exit := hUs.trans hTs
  have hUfixed (d : Fin k) (hd : d ∈ R.members) :
      U.φ.cls d \ W = S.φ.cls d \ W := (hUremain d).trans (congrArg (· \ W) (hTfix d hd))
  have hUcap : U.φ.cls c = (S.φ.cls c \ W) ∪ Y := by rwa [hTfix c hc] at hUc
  have hUmem : x ∈ U.φ.cls c := by
    rw [hUcap]
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mp h).2
    · exact Finset.mem_union_right _ h
  obtain ⟨d,hd,hdc,hmissOld⟩ : ∃ d ∈ insert R.exit R.members, d ≠ c ∧
      ∀ z ∈ S.φ.cls d, ¬ F.graph.Adj x z := by
    rcases Finset.mem_union.mp hx with hx' | hx'
    · have hxN := (Finset.mem_inter.mp hx').1
      obtain ⟨hxC,d,hda,hdc,hm⟩ := Finset.mem_filter.mp
        (S.φ.nonlight_sub_movable hm c (R.accessible hc) hxN)
      have hd : d ∈ insert R.exit R.members := by
        by_cases hd : d ∈ R.members
        · exact Finset.mem_insert_of_mem hd
        · rw [R.unique_exit c hc d hda hd ⟨hdc.symm,x,hxC,hm⟩]
          exact Finset.mem_insert_self _ _
      exact ⟨d,hd,hdc,hm⟩
    · exact ⟨R.exit,Finset.mem_insert_self _ _,fun h => R.exit_notMem (h.symm ▸ hc),
        R.max_misses hm (hY hx') _ (Finset.mem_insert_self _ _)⟩
  have hfamily (z : F.Vertex) (hz : z ∈ W) (e : Fin k)
      (he : e ∈ insert R.exit R.members) (w : F.Vertex) (hw : w ∈ U.φ.cls e) :
      ¬ F.graph.Adj z w := by
    rcases Finset.mem_insert.mp he with rfl | he
    · exact R.max_misses hm hz _ (Finset.mem_insert_self _ _) w (hTsub _ (Finset.mem_insert_self _ _) (hUE ▸ hw))
    · by_cases hwW : w ∈ W
      · obtain ⟨j,hj,hjw⟩ := R.max_mem hwW
        exact R.max_misses hm hz j (Finset.mem_insert_of_mem hj) w hjw
      · have hw' := Finset.mem_sdiff.mpr ⟨hw,hwW⟩
        rw [hUfixed e he] at hw'
        exact R.max_misses hm hz _ (Finset.mem_insert_of_mem he) w (Finset.mem_sdiff.mp hw').1
  have hmissU : ∀ z ∈ U.φ.cls d, ¬ F.graph.Adj x z := by
    intro z hz
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact hmissOld z (hTsub _ (Finset.mem_insert_self _ _) (hUE ▸ hz))
    · by_cases hzW : z ∈ W
      · exact fun ha => hfamily z hzW c (Finset.mem_insert_of_mem hc) x hUmem ha.symm
      · have hz' := Finset.mem_sdiff.mpr ⟨hz,hzW⟩
        rw [hUfixed d hd] at hz'
        exact hmissOld z (Finset.mem_sdiff.mp hz').1
  have hcU : c ≠ U.φ.small := fun he => R.exit_notMem ((he.trans hUexit) ▸ hc)
  have hroute : ReflTransGen (fun i j => i ∉ ({c} : Finset (Fin k)) ∧
      j ∉ ({c} : Finset (Fin k)) ∧ U.φ.Arc i j) d U.φ.small := by
    by_cases he : d = U.φ.small
    · rw [he]
    have hdR := (Finset.mem_insert.mp hd).resolve_left (fun h => he (h.trans hUexit.symm))
    have hSameCard : (U.φ.cls d ∩ W).card = (S.φ.cls d ∩ W).card := by
      have hds : d ≠ S.φ.small := fun h => R.small_notMem (h ▸ hdR)
      exact Almost.card_inter_eq_of_full he hds (hUfixed d hdR)
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (U.φ.cls d ∩ W).card by
      rw [hSameCard]
      have ht : 2 ≤ (S.φ.cls d ∩ W).card := R.two_max_residual_vertices hm hmove hcontact hr hdR
      omega)
    exact .single ⟨by simpa using hdc,by simpa using hcU.symm,he,z,
      (Finset.mem_inter.mp hz).1,fun v hv =>
        hfamily z (Finset.mem_inter.mp hz).2 _ (hUexit.symm ▸ Finset.mem_insert_self _ _) v hv⟩
  obtain ⟨V,hUV,hVs,hVsub,hVfixed⟩ := U.expose hmove {c} d (by simpa using hdc) hroute
  have hVclass := hVfixed c (Finset.mem_singleton_self _)
  have hcV : c ≠ V.φ.small := fun he => hdc (hVs.symm.trans he.symm)
  have hxV : x ∈ V.φ.cls c := hVclass.symm ▸ hUmem
  have hmV : ∀ z ∈ V.φ.cls V.φ.small, ¬ F.graph.Adj x z := by
    intro z hz
    rw [hVs] at hz
    exact hmissU z (hVsub hz)
  obtain ⟨J,hVJ,hJs,hJc,_,_⟩ := V.move_with_classes hmove hcV hxV hmV
  refine ⟨J,hST.trans (hTU.trans (hUV.trans hVJ)),?_⟩
  rw [hJs,hJc,hVclass,hUcap]

/-- Lemma 6.5's tree count forces all maximum-degree family vertices to
have the same (2b+1) residual neighbors in the equality case. -/
theorem common_neighbors_at_size (hm : Minimal k s F) (R : SingleExit S)
    (hmove : State.MovePreservation (F := F) (k := k) (s := s)) (hcontact : S.TreeContact)
    (hstructure : S.ResidualNeighborhoodCliques) (hrooted : S.RootedTreeExchange)
    (hb : 2 ≤ S.φ.b) (hr : R.members.card = S.φ.b) :
    ∃ Q : Finset F.Vertex, Q ⊆ S.φ.B ∧ Q.card = 2*S.φ.b+1 ∧
      ∀ x ∈ R.maxResidualVertices, neighbors F S.φ.B x = Q := by
  classical
  obtain ⟨c,hc⟩ := R.nonempty
  let W := R.maxResidualVertices
  let I := S.φ.cls c \ W
  let U := I ∩ S.φ.light c
  let V := I \ U
  let h := (S.φ.cls c ∩ W).card
  let q := W.card - h
  have hS : (S.φ.cls c).card = s := by
    simpa [Almost.cls,(R.terminal c hc).2.1] using S.φ.sizes c
  have hsize : U.card + V.card + h = s := by
    have h₁ : V.card + U.card = I.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : U ⊆ I)
    have h₂ : I.card + h = (S.φ.cls c).card := Finset.card_sdiff_add_card_inter _ W
    omega
  have hh : 2 ≤ h := R.two_max_residual_vertices hm hmove hcontact hr hc
  have hW : W.card = h+q := by
    have := Finset.card_le_card (Finset.inter_subset_right : S.φ.cls c ∩ W ⊆ W)
    dsimp [q]
    omega
  have hq : 1 ≤ q := by
    obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 < (R.members.erase c).card by
      rw [Finset.card_erase_of_mem hc,hr]; omega)
    have hdR := Finset.mem_of_mem_erase hd
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (S.φ.cls d ∩ W).card by
      have : 2 ≤ (S.φ.cls d ∩ W).card := R.two_max_residual_vertices hm hmove hcontact hr hdR
      omega)
    have hxW := (Finset.mem_inter.mp hx).2
    have hX : x ∉ S.φ.cls c ∩ W := fun hh' => (Finset.mem_erase.mp hd).1
      (S.φ.classes_eq_of_mem (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hh').1)
    have hs := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_right,fun he => hX (he.symm ▸ hxW)⟩)
    change h < W.card at hs
    exact Nat.sub_pos_of_lt hs
  have hUc : U ⊆ S.φ.cls c := Finset.inter_subset_left.trans Finset.sdiff_subset
  apply (S.common_neighbors_of_punctures hm hb hcontact hstructure hrooted U V W
    (hUc.trans (S.φ.cls_sub_A c (R.accessible hc)))
    (fun x hx y hy => S.φ.cls_independent c x (hUc hx) y (hUc hy))
    (Finset.disjoint_left.mpr fun _ hu hw =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).1).2 hw)
    h q hh hq hsize hW ?_ ?_ ?_ ?_).2
  · intro u hu
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
  · intro v hv
    obtain ⟨hvI,hvU⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hvc,hvW⟩ := Finset.mem_sdiff.mp hvI
    have hd := R.member_degree hm S c hc v hvc
    by_contra hn
    apply hvW
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c,hc,hvc⟩,by omega⟩
  · intro w hw
    have hd := (Finset.mem_filter.mp hw).2
    omega
  · intro Y hY hYc x hx
    have hUV : U ∪ V = I := Finset.union_sdiff_of_subset Finset.inter_subset_left
    have hnon (v : F.Vertex) (hv : v ∈ V) : v ∈ S.φ.nonlight c ∩ I := by
      obtain ⟨hvI,hvU⟩ := Finset.mem_sdiff.mp hv
      have hvc := (Finset.mem_sdiff.mp hvI).1
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvc,?_⟩,hvI⟩
      by_contra hn
      exact hvU (Finset.mem_inter.mpr ⟨hvI,Finset.mem_filter.mpr ⟨hvc,by omega⟩⟩)
    have hx' : x ∈ S.φ.nonlight c ∩ I ∪ Y := by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (hnon x hx)
      · exact Finset.mem_union_right _ hx
    have hp := R.expose_reassigned_puncture hm hmove hcontact hr hc hY hYc hx'
    have hxU : x ∉ U := by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_sdiff.mp hx).2
      · exact fun hu => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).1).2 (hY hx)
    have he : U ∪ (V ∪ Y).erase x = (I ∪ Y).erase x := by
      rw [← hUV]
      ext v
      simp only [Finset.mem_union,Finset.mem_erase]
      by_cases hv : v = x
      · subst v; simp [hxU]
      · tauto
    exact he.symm ▸ hp

end SingleExit

end
end ChenLihWu.Certificate
