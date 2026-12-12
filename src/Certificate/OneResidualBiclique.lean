module

public import Certificate.ExceptionalRouting

@[expose] public section

namespace ChenLihWu.Certificate.State

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

variable {F : FiniteGraph} {k s : ℕ}

/-- The one-residual-color case of the biclique repair in Corollary 5.2.
Two vertices in a full class and one in the small class are complete to
three residual vertices. The two full-class vertices miss the small class
and have no residual neighbors beyond this biclique. -/
def OneResidualBicliqueRepair (S : State F k s) : Prop :=
  S.φ.b = 1 → ∀ (c : Fin k), c ∈ S.φ.accessible → c ≠ S.φ.small →
    ∀ x₁ ∈ S.φ.cls c, ∀ x₂ ∈ S.φ.cls c, x₁ ≠ x₂ → ∀ w ∈ S.φ.cls S.φ.small,
      ∀ Q : Finset F.Vertex, Q ⊆ S.φ.B → Q.card = 3 →
        neighbors F S.φ.B x₁ = Q → neighbors F S.φ.B x₂ = Q →
        (∀ y ∈ Q, F.graph.Adj w y) →
        (∀ v ∈ S.φ.cls S.φ.small, ¬ F.graph.Adj x₁ v ∧ ¬ F.graph.Adj x₂ v) →
          F.Equitable k

/-- From three exceptional vertices, construct the actual biclique and
expose its exit as small. Only the final biclique repair is a hypothesis. -/
theorem one_exception_bound_of_repair (hm : Minimal k s F) (S : State F k s)
    (hmove : MovePreservation (F := F) (k := k) (s := s))
    (hrepair : ∀ T : State F k s, T.OneResidualBicliqueRepair)
    (R : SingleExit S) (c : Fin k) (hc : c ∈ R.members) (hb : S.φ.b = 1)
    (htwo : 2 ≤ (S.φ.nonlight c).card) (hreturn : S.PairReturns c) :
    (S.φ.exceptional c).card ≤ 2 := by
  classical
  by_contra hn
  obtain ⟨Q,hQ,hQcard⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ (S.φ.exceptional c).card by omega)
  obtain ⟨y₀,hy₀⟩ := Finset.card_pos.mp (show 0 < Q.card by omega)
  have hQB : Q ⊆ S.φ.B := hQ.trans (S.φ.exceptional_sub_B c)
  have hsee (y : F.Vertex) (hy : y ∈ Q) := S.exceptional_sees_nonlight hm hmove R c hc (hQ hy)
  have hR := (hsee y₀ hy₀).1
  obtain ⟨x₁,hx₁,x₂,hx₂,hne⟩ := Finset.one_lt_card.mp htwo
  have hx₁c := (Finset.mem_filter.mp hx₁).1
  have hx₂c := (Finset.mem_filter.mp hx₂).1
  have hxNeighbors (x : F.Vertex) (hx : x ∈ S.φ.nonlight c) : neighbors F S.φ.B x = Q := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro y hy
      exact Finset.mem_filter.mpr ⟨hQB hy,((hsee y hy).2 x hx).1.symm⟩
    · have h := R.member_degree hm S c hc x (Finset.mem_filter.mp hx).1
      simpa [hb,hR,hQcard] using h
  have hneighborPair (y : F.Vertex) (hy : y ∈ Q) :
      neighbors F (S.φ.cls c) y = {x₁,x₂} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · have h₁ := Finset.mem_filter.mpr ⟨hx₁c,((hsee y hy).2 x₁ hx₁).1⟩
      have h₂ := Finset.mem_filter.mpr ⟨hx₂c,((hsee y hy).2 x₂ hx₂).1⟩
      exact Finset.insert_subset h₁ (Finset.singleton_subset_iff.mpr h₂)
    · have hdeg := (Finset.mem_filter.mp (hQ hy)).2.1
      rw [hdeg]
      simp [hne]
  obtain ⟨w,hw,hmissW,V,hV,hsmall,hnew⟩ := hreturn x₁ hx₁ x₂ hx₂ hne
  have hwQ (y : F.Vertex) (hy : y ∈ Q) : F.graph.Adj y w := by
    obtain ⟨v,hv,ha⟩ := V.φ.residual_sees hm y (hV.B_eq.symm ▸ hQB hy) _ V.φ.small_accessible
    rw [hsmall,hnew] at hv
    rcases Finset.mem_insert.mp hv with he | hv'
    · exact he ▸ ha
    · have hvC := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv')
      have hmem : v ∈ neighbors F (S.φ.cls c) y := Finset.mem_filter.mpr ⟨hvC,ha⟩
      rw [hneighborPair y hy] at hmem
      rcases Finset.mem_insert.mp hmem with he | he
      · exact ((Finset.mem_erase.mp (Finset.mem_of_mem_erase hv')).1 he).elim
      · exact ((Finset.mem_erase.mp hv').1 (Finset.mem_singleton.mp he)).elim
  obtain ⟨z,hza,hwcol⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  have hwz : w ∈ S.φ.cls z := by simpa [Almost.cls,fiber] using hwcol
  have hzc : z ≠ c := fun he => (Finset.mem_sdiff.mp hw).2 (he ▸ hwz)
  obtain ⟨hyb,hy₂,hyr,_⟩ := Finset.mem_filter.mp (hQ hy₀)
  obtain ⟨hzE,_,_⟩ := S.exceptional_routes hm hmove R c hc hyb hy₂ hyr z hza hzc hwz
    (hwQ y₀ hy₀) hmissW
  have hs (d : Fin k) (hd : d ∈ S.φ.accessible) (hdc : d ≠ c) :
      (neighbors F (S.φ.cls d) y₀).card = 1 :=
    S.φ.solo_outside_exception hm (R.accessible hc) hyb hy₂ hyr S.residual_pos d hd hdc
  obtain ⟨T,hT,hTs,hTsub,hTfixed,hTn⟩ := S.expose_preserving_solo hm hmove R.members hc
    R.exit_notMem R.exit_route hyb hs
  have hcT : c ∈ T.φ.accessible := hT.1.symm ▸ R.accessible hc
  have hcs : c ≠ T.φ.small := fun he => R.exit_notMem ((he.trans hTs) ▸ hc)
  have hE : R.exit ≠ c := fun he => R.exit_notMem (he.symm ▸ hc)
  have hwOld : w ∈ neighbors F (S.φ.cls R.exit) y₀ :=
    Finset.mem_filter.mpr ⟨hzE ▸ hwz,hwQ y₀ hy₀⟩
  have hwT : w ∈ T.φ.cls T.φ.small := by
    rw [hTs]
    exact (Finset.mem_filter.mp ((hTn R.exit R.exit_accessible hE).symm ▸ hwOld)).1
  have hTc := hTfixed c hc
  apply hm.bad (hrepair T (hT.b_eq.trans hb) c hcT hcs x₁ (hTc.symm ▸ hx₁c) x₂
    (hTc.symm ▸ hx₂c) hne w hwT Q ?_ hQcard ?_ ?_ ?_ ?_)
  · exact hT.B_eq.symm ▸ hQB
  · rw [hT.B_eq]
    exact hxNeighbors x₁ hx₁
  · rw [hT.B_eq]
    exact hxNeighbors x₂ hx₂
  · exact fun y hy => (hwQ y hy).symm
  · intro v hv
    rw [hTs] at hv
    exact ⟨((hsee y₀ hy₀).2 x₁ hx₁).2 v (hTsub hv),
      ((hsee y₀ hy₀).2 x₂ hx₂).2 v (hTsub hv)⟩

end
end ChenLihWu.Certificate.State
