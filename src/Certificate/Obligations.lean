module

public import Certificate.Representatives
public import Certificate.CountConstruction
public import Certificate.SingleExit
public import Certificate.TerminalCount
public import Certificate.Shift
public import Certificate.MoveObstruction
public import Certificate.ProposalBound
public import Certificate.TerminalHigh
public import Certificate.TreeContact
public import Certificate.ResidualCliques
public import Certificate.ResidualOne
public import Certificate.MatchingHall
public import Certificate.SmallReplacement
public import Certificate.OneMatching
public import Certificate.TerminalNonlight
public import Certificate.ExchangeNeighborhood
public import Certificate.TreeExchange
public import Certificate.OneResidualBiclique
public import Certificate.MultiMatching
public import Certificate.PairReturn
public import Certificate.CommonPairReturn
public import Certificate.ClosedReach
public import Certificate.FamilyBiclique
public import Certificate.ArcBiclique
public import Certificate.ClosedBiclique
public import Certificate.RigidRemainder
public import Certificate.FamilyRepairViaArc
public import Certificate.ArcParitySetup
public import Certificate.ParityFinish
public import Certificate.CliqueAttachment
public import Certificate.ThreeColors
public import Certificate.ExtremalFinish

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

/-- Corollary 5.2 with an arc from the distinguished full class to the
small class. The induced biclique and its equitable residual remainder
are already supplied. -/
theorem arc_biclique_repair {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (D : S.ArcSide) (W : D.Biclique) : F.Equitable k := by
  obtain ⟨P⟩ := W.parity_preparation hm
  exact P.equitable hm

/-- Lemma 5.5(i), from the smaller-palette obstruction of Lemma 5.3. -/
theorem legal_move_preserves_accessibility {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (c : Fin k) (x : F.Vertex)
    (hc : c ≠ S.φ.small) (hx : x ∈ S.φ.cls c)
    (hmiss : ∀ y ∈ S.φ.cls S.φ.small, ¬ F.graph.Adj x y) :
    (S.φ.move c x hc hx hmiss).accessible = S.φ.accessible :=
  S.move_preserves_of_obstruction hm
    (State.ArcSide.degree_obstruction_of_repairs hm odd_component_with_rigid_remainder
      (arc_biclique_repair hm S)) c x hc hx hmiss

/-- Section 7.3's recolorings, assembled from legal single moves. The route
avoids the family, and the witness-degree bound is proved from its unique exit. -/
theorem shift_exit_witness {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (R : SingleExit S) :
    ∃ (T U : State F k s) (z : F.Vertex),
      S.SamePartition T ∧ S.SamePartition U ∧
      (∀ c ∈ R.members, T.φ.cls c = S.φ.cls c) ∧
      U.φ.small ∈ R.members ∧
      (∀ c, c ∉ R.members → U.φ.cls c = T.φ.cls c ∨
        U.φ.cls c = insert z (T.φ.cls c)) ∧
      (neighbors F S.φ.B z).card ≤ S.φ.b + R.members.card + 1 :=
  shift_family hm (legal_move_preserves_accessibility hm) S R

/-- The small-class three-by-three biclique repairs through an exterior
witness and the full-class case of Corollary 5.2. -/
theorem one_residual_biclique_repair {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) : S.OneResidualBicliqueRepair :=
  S.one_residual_biclique_repair_of_arc hm (legal_move_preserves_accessibility hm)
    (arc_biclique_repair hm)

/-- The shared-destination case of Lemma 5.4 follows from the existing
one-residual-color biclique repair. -/
theorem one_residual_small_reach {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (hb : S.φ.b = 1) (c : Fin k)
    (hc : c ∈ S.φ.accessible) (_hcs : c ≠ S.φ.small)
    (_htwo : 2 ≤ (S.φ.smallArcWitnesses c).card) : S.φ.Reach S.φ.small c :=
  S.small_reach_of_one_residual_repair hm hb odd_component_with_rigid_remainder
    (one_residual_biclique_repair hm S) c hc

/-- Lemma 6.7's first assertion for `b=1`, including both destination cases. -/
theorem terminal_one_pair_return {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (R : SingleExit S) (c : Fin k)
    (hc : c ∈ R.members) (hb : S.φ.b = 1) : S.PairReturns c :=
  S.pair_returns_of_small_reach hm (legal_move_preserves_accessibility hm)
    R c hc (fun T hT => one_residual_small_reach hm T (hT.b_eq.trans hb) c)

/-- The already-small case of Corollary 5.2 follows by routing an exterior
witness into the biclique family and applying the arc repair. -/
theorem family_biclique_repair {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (_hb : 2 ≤ S.φ.b)
    (W : S.FamilyBiclique) : F.Equitable k :=
  W.repair_via_arc hm (legal_move_preserves_accessibility hm)
    (arc_biclique_repair hm)

/-- The odd biclique case in Lemma 5.4 follows from the rigid remainder
and the same Corollary 5.2 repair used in Lemma 6.4. -/
theorem closed_side_biclique_repair {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (hb : 2 ≤ S.φ.b)
    (U : Finset (Fin k)) (hU : U ⊂ S.φ.accessible) (hs : S.φ.small ∈ U)
    (hclosed : ∀ d ∈ U, ∀ e ∈ S.φ.accessible, S.φ.Arc d e → e ∈ U) :
    let p := S.φ.b + U.card
    let J := F.induced (S.φ.closedSide U)
    Odd p → (∃ C : J.graph.ConnectedComponent,
      ChenLihWu.IsCompleteBipartiteGraph p C.toSimpleGraph) →
    F.Equitable k :=
  fun _ _ => by
    have hd := S.φ.closedSide_degree hm hU.subset hclosed
    have hp : 3 ≤ S.φ.b + U.card := by
      have hpos := Finset.card_pos.mpr ⟨_,hs⟩
      omega
    have hrigid := S.closed_side_rigid_component hm hU hs hp hd odd_component_with_rigid_remainder
    obtain ⟨W⟩ := S.closed_side_family_biclique hm hU.subset hs hd hrigid
    exact family_biclique_repair hm S hb W

/-- Lemma 6.7's first assertion for at least two residual colors. -/
theorem terminal_pair_return {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (R : SingleExit S) (c : Fin k)
    (hc : c ∈ R.members) (hb : 2 ≤ S.φ.b) : S.PairReturns c :=
  S.pair_returns_of_small_reach hm (legal_move_preserves_accessibility hm)
    R c hc (fun T hT hcT _ _ =>
      let hbT : 2 ≤ T.φ.b := hT.b_eq.symm ▸ hb
      T.small_reach_of_closed_side_repair hm hbT (closed_side_biclique_repair hm T hbT) c hcT)

/-- Lemma 3.5(ii),(iii): accessible neighborhoods of saturated residual
vertices are cliques; intersecting such neighborhoods are equal and their
residual vertices are adjacent. -/
theorem extremal_accessible_neighborhoods {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (hb : 2 ≤ S.φ.b) : S.AccessibleNeighborhoodCliques :=
  State.accessible_neighborhood_cliques hm S hb

/-- Kierstead–Kostochka, Section 2, Proposition 12, via Proposition 3.1(iii). -/
theorem minimal_clique_attachment {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (hk : 4 ≤ k) : F.CliqueAttachment k :=
  hm.clique_attachment hk

/-- Lemma 4.1(ii), proved by the saturated-neighborhood and clique-attachment
argument, including the two boundary-free vertices in each residual clique. -/
theorem residual_neighborhood_cliques {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (hb : 2 ≤ S.φ.b) :
    S.ResidualNeighborhoodCliques := by
  have hk : 4 ≤ k := by
    have ha := S.accessible_ge
    have hab := S.φ.a_add_b
    omega
  exact State.residual_cliques_of_structure hm S hb
    (extremal_accessible_neighborhoods hm S hb) (minimal_clique_attachment hm hk)

/-- Lemma 4.2: a possible sole contact at a low-degree root forces each
owner's children in the actual incidence tree to form a residual clique. -/
theorem tree_children_clique {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (hb : 2 ≤ S.φ.b) : S.RootedTreeExchange := by
  have hk : 4 ≤ k := by
    have ha := S.accessible_ge
    have hab := S.φ.a_add_b
    omega
  exact State.rooted_tree_exchange hm S hb (extremal_accessible_neighborhoods hm S hb)
    (minimal_clique_attachment hm hk)

/-- Corollary 4.3, proved by selecting two low-degree roots and proving
that the two child-clique structures cannot have different roots. -/
theorem tree_small_contact {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (hb : 2 ≤ S.φ.b) : S.TreeContact :=
  State.tree_contact_of_roots hm S hb (residual_neighborhood_cliques hm S hb)
    (tree_children_clique hm S hb)

/-- Lemma 6.5. The incidence count forces common neighbors at equality,
and a return route produces the biclique of Corollary 5.2. -/
theorem single_exit_size {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (R : SingleExit S)
    (hb : 2 ≤ S.φ.b) : S.φ.b + 1 ≤ R.members.card := by
  have hmove := legal_move_preserves_accessibility hm
  have hcontact := tree_small_contact hm S hb
  have hlo := R.size_at_least_palette hm hmove hcontact
  by_contra hn
  have hr : R.members.card = S.φ.b := by omega
  obtain ⟨Q,hQ,hQc,hneighbors⟩ := R.common_neighbors_at_size hm hmove hcontact
    (residual_neighborhood_cliques hm S hb) (tree_children_clique hm S hb) hb hr
  have hreach (T : State F k s) (hST : S.SamePartition T) (c : Fin k) (hc : c ∈ T.φ.accessible) :
      T.φ.Reach T.φ.small c := by
    have hbT : 2 ≤ T.φ.b := hST.b_eq.symm ▸ hb
    exact T.small_reach_of_closed_side_repair hm hbT (closed_side_biclique_repair hm T hbT) c hc
  obtain ⟨T,hST,⟨W⟩⟩ := S.family_biclique_of_common_neighbors hm hmove R hr hreach
    Q hQ hQc hneighbors (fun _ hc => R.two_max_residual_vertices hm hmove hcontact hr hc)
  exact hm.bad (family_biclique_repair hm T (hST.b_eq.symm ▸ hb) W)

/-- Lemma 6.3(i), via the incidence-tree contact and one-color Hall arguments. -/
theorem terminal_has_two_nonlight {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (c : Fin k) (hc : S.φ.Terminal c) :
    2 ≤ (S.φ.nonlight c).card :=
  State.two_nonlight_of_contact hm S (legal_move_preserves_accessibility hm)
    (tree_small_contact hm) c hc

/-- Lemmas 6.6 and 6.8(i) for at least two residual colors. -/
theorem terminal_light_matching {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (R : SingleExit S) (c : Fin k)
    (hc : c ∈ R.members) (hb : 2 ≤ S.φ.b) (blocks : Finset (Finset F.Vertex))
    (hblocks : ResidualCliqueFamily F S.φ.b S.φ.B blocks)
    (Y : Finset F.Vertex) (hY : Y ⊆ S.φ.B) (hI : Independent F Y)
    (hcover : ∀ y ∈ Y, (neighbors F (S.φ.cls c) y).card = 1 ∨
      ∃ Q ∈ blocks, y ∈ Q) : Nonempty (NeighborMatching F Y (S.φ.light c)) := by
  have hmove := legal_move_preserves_accessibility hm
  have ht := R.terminal c hc
  have hsize : 2 ≤ R.members.card := by
    have := single_exit_size hm S R hb
    omega
  exact S.light_matching_of_pair_returns hm c ht hb hmove
    (terminal_pair_return hm S R c hc hb) (terminal_has_two_nonlight hm S c ht)
    (S.exceptional_empty_of_family_size hm hmove R c hc hsize) blocks hblocks Y hY hI hcover

/-- With one residual color, Lemma 6.8(i) matches any independent set outside
the exceptional vertices into the light vertices of the terminal class. -/
theorem terminal_one_light_matching {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (R : SingleExit S) (c : Fin k)
    (hc : c ∈ R.members) (hb : S.φ.b = 1) (Y : Finset F.Vertex)
    (hY : Y ⊆ S.φ.B \ S.φ.exceptional c) (hI : Independent F Y) :
    Nonempty (NeighborMatching F Y (S.φ.light c)) :=
  State.one_matching_of_returns hm S c (R.terminal c hc) hb (legal_move_preserves_accessibility hm)
    (terminal_one_pair_return hm S R c hc hb)
    (terminal_has_two_nonlight hm S c (R.terminal c hc)) Y hY hI

/-- Lemma 6.6 for one residual color. The exceptional triple supplies the
biclique required by Corollary 5.2. -/
theorem terminal_one_exception_bound {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (R : SingleExit S) (c : Fin k)
    (hc : c ∈ R.members) (hb : S.φ.b = 1) : (S.φ.exceptional c).card ≤ 2 :=
  State.one_exception_bound_of_repair hm S (legal_move_preserves_accessibility hm)
    (one_residual_biclique_repair hm) R c hc hb
    (terminal_has_two_nonlight hm S c (R.terminal c hc))
    (terminal_one_pair_return hm S R c hc hb)

/-- Lemma 6.9, proved by the one-color matching count. The contrary case
is `b=1`, correcting the manuscript's `b=0` typo. -/
theorem residual_at_least_two {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) : 2 ≤ S.φ.b := by
  by_contra hn
  have hb : S.φ.b = 1 := by
    have hpos := S.residual_pos
    omega
  obtain ⟨R⟩ := single_exit_exists S
  obtain ⟨c,hc⟩ := R.nonempty
  have hind := State.residual_one_independent hm S hb
  obtain ⟨M⟩ := terminal_one_light_matching hm S R c hc hb (S.φ.B \ S.φ.exceptional c)
    (Finset.Subset.refl _) (hind.mono Finset.sdiff_subset)
  exact exclude_residual_one S c (R.terminal c hc).2.1 hb
    (terminal_has_two_nonlight hm S c (R.terminal c hc))
    (terminal_one_exception_bound hm S R c hc hb) M

theorem Minimal.palette_at_least_four {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) : 4 ≤ k := by
  by_contra! h
  have hk : k = 3 := by have := hm.palette_ge; omega
  subst k
  obtain ⟨S⟩ := hm.three_state
  have ha := S.accessible_ge
  have hb := residual_at_least_two hm S
  have hab := S.φ.a_add_b
  omega

/-- The extremal partition of Section 3 with its two-color sparsity witness. -/
theorem extremal_setup {F : FiniteGraph} {k s : ℕ} (hm : Minimal k s F) :
    ∃ S : State F k s, S.φ.SparseTwo :=
  hm.extremal_state hm.palette_at_least_four

/-- Lemma 7.1(i), assembled from the matching and the structural capacity.
All representative selection, cardinality, and transport steps are proved. -/
theorem terminal_count_bound {F : FiniteGraph} {k s b : ℕ}
    {B C : Finset F.Vertex} (hm : Minimal k s F)
    (S : State F k s) (R : SingleExit S) (c : Fin k) (hc : c ∈ R.members)
    (D : Representatives F b B C) (hb : b = S.φ.b) (hB : B = S.φ.B)
    (hC : C = S.φ.cls c) (hp : D.proposals = ∅) : D.wp ≤ (s : ℚ) - 2 := by
  subst b B C
  have htwo := terminal_has_two_nonlight hm S c (R.terminal c hc)
  have hcapacity := S.φ.light_card_bound c (R.terminal c hc).2.1 htwo
  have hb := residual_at_least_two hm S
  obtain ⟨Y,hY,hI,hcard,hcover⟩ := D.choose_independent hb
  obtain ⟨M⟩ := terminal_light_matching hm S R c hc hb D.blocks D.clique_family Y hY hI hcover
  rw [D.wp_eq_card hcard hp]
  have hcount : (Y.card : ℚ) ≤ (S.φ.light c).card := by exact_mod_cast M.card_le
  exact hcount.trans hcapacity

/-- Lemma 6.3(ii), proved by the component/tree degree count and the
finite high/medium deduction using the tree contact from Corollary 4.3. -/
theorem terminal_has_two_high {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (R : SingleExit S) (c : Fin k)
    (hc : c ∈ R.members) (hb : 3 ≤ S.φ.b) (hr : R.members.card ≤ 2 * S.φ.b - 2) :
    2 ≤ (S.φ.high c).card := by
  apply State.two_high_of_excess hm S R c hc hb hr
    (terminal_has_two_nonlight hm S c (R.terminal c hc))
  exact State.movable_excess_of_contact hm S (legal_move_preserves_accessibility hm)
    (tree_small_contact hm S (by omega)) c (R.terminal c hc)

/-- The second assertion of Lemma 6.7. The proof chooses the last incoming
witness from a member of the single-exit family. -/
theorem terminal_common_pair_return {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (R : SingleExit S) (c : Fin k)
    (hc : c ∈ R.members) (hb : 3 ≤ S.φ.b) (hr : R.members.card ≤ 2 * S.φ.b - 2) :
    ∃ d ∈ R.members, ∃ w ∈ S.φ.cls d,
      ∀ x₁ ∈ S.φ.high c, ∀ x₂ ∈ S.φ.high c, x₁ ≠ x₂ → S.PairReturn c x₁ x₂ w :=
  State.common_pair_return_of_contact hm S (legal_move_preserves_accessibility hm)
    (tree_small_contact hm S (by omega)) R c hc hb hr

/-- Lemma 6.8(ii), using the common return vertex and the light matching
on the covered vertices. -/
theorem terminal_return_matching {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (R : SingleExit S) (c : Fin k)
    (hc : c ∈ R.members) (hb : 3 ≤ S.φ.b) (hr : R.members.card ≤ 2 * S.φ.b - 2) :
    ∃ w : F.Vertex, (neighbors F S.φ.B w).card ≤ S.φ.b + R.members.card + 1 ∧
      ∀ (blocks : Finset (Finset F.Vertex)), ResidualCliqueFamily F S.φ.b S.φ.B blocks →
        ∀ (Y : Finset F.Vertex), Y ⊆ S.φ.B →
          (∀ z ∈ Y, (neighbors F (S.φ.cls c) z).card = 1 ∨ ∃ Q ∈ blocks, z ∈ Q) →
          ∀ y ∈ S.φ.B, (neighbors F (S.φ.cls c) y).card = 2 → y ∉ Y →
            Independent F (insert y Y) → ¬ F.graph.Adj w y →
            Nonempty (NeighborMatching F (insert y Y) (S.φ.nonhigh c)) := by
  obtain ⟨d,hd,w,hw,hreturn⟩ := terminal_common_pair_return hm S R c hc hb hr
  refine ⟨w,R.member_degree hm S d hd w hw,?_⟩
  intro blocks hblocks Y hY hcover y hy hdeg _ hI hwmiss
  have hb' : 2 ≤ S.φ.b := by omega
  obtain ⟨M⟩ := terminal_light_matching hm S R c hc hb' blocks hblocks Y hY
    (hI.mono (Finset.subset_insert _ _)) hcover
  have hmove := legal_move_preserves_accessibility hm
  have hsize : 2 ≤ R.members.card := by
    have hs := single_exit_size hm S R hb'
    omega
  exact S.augmented_matching_of_common_return hm c (R.terminal c hc) hb' hmove
    (terminal_has_two_high hm S R c hc hb hr)
    (S.exceptional_empty_of_family_size hm hmove R c hc hsize)
    w hreturn blocks hblocks Y hY hcover M y hy hdeg hI hwmiss

/-- Lemma 7.1(ii): finite reservation, double counting and simultaneous choice
are proved from the two local structural and matching statements above. -/
theorem terminal_proposal_bound {F : FiniteGraph} {k s : ℕ}
    (hm : Minimal k s F) (S : State F k s) (R : SingleExit S)
    (hb : 3 ≤ S.φ.b) (hr : R.members.card ≤ 2 * S.φ.b - 2) :
    ∃ Z : Fin k → Finset F.Vertex,
      (∀ c, (Z c).card ≤ S.φ.b + R.members.card + 1) ∧
      ∀ c ∈ R.members, ∀ {b : ℕ} {B C : Finset F.Vertex}
        (D : Representatives F b B C), b = S.φ.b → B = S.φ.B → C = S.φ.cls c →
        Disjoint D.proposals (Z c) → D.wp ≤ (s : ℚ) - 2 := by
  classical
  have hlocal (c : Fin k) (hc : c ∈ R.members) :
      ∃ Z : Finset F.Vertex, Z.card ≤ S.φ.b + R.members.card + 1 ∧
        ∀ D : Representatives F S.φ.b S.φ.B (S.φ.cls c),
          Disjoint D.proposals Z → D.wp ≤ (s : ℚ) - 2 := by
    obtain ⟨w,hw,haugment⟩ := terminal_return_matching hm S R c hc hb hr
    refine ⟨neighbors F S.φ.B w,hw,?_⟩
    intro D hdis
    have hbound := S.φ.nonhigh_card_bound c (R.terminal c hc).2.1
      (terminal_has_two_high hm S R c hc hb hr)
    apply le_trans (b := ((S.φ.nonhigh c).card : ℚ)) ?_ hbound
    apply D.weight_bound hb (S.φ.nonhigh c) (S.φ.light c)
      (Finset.filter_subset _ _) (S.φ.light_sub_nonhigh c)
      (fun _ hv => (Finset.mem_filter.mp hv).2)
      (fun _ hv => (Finset.mem_filter.mp hv).2)
    · intro I f hf
      exact terminal_light_matching hm S R c hc (by omega) D.blocks D.clique_family
        (D.chosen I f) (D.chosen_sub I hf) (D.chosen_independent I hf)
        (D.chosen_cover I hf)
    · intro I f hf y hy
      apply haugment D.blocks D.clique_family (D.chosen I f) (D.chosen_sub I hf)
        (D.chosen_cover I hf) y (D.proposals_sub hy) (D.proposals_degree y hy)
        (D.proposal_not_chosen I hf hy) (D.proposal_insert_independent I hf hy)
      intro ha
      exact Finset.disjoint_left.mp hdis hy
        (Finset.mem_filter.mpr ⟨D.proposals_sub hy,ha⟩)
  choose Z hZ using (fun c : {c // c ∈ R.members} => hlocal c.val c.property)
  let forbidden (c : Fin k) := if hc : c ∈ R.members then Z ⟨c,hc⟩ else ∅
  refine ⟨forbidden,?_,?_⟩
  · intro c
    by_cases hc : c ∈ R.members
    · simpa [forbidden,hc] using (hZ ⟨c,hc⟩).1
    · simp [forbidden,hc]
  · intro c hc b B C D hb hB hC hdis
    subst b B C
    apply (hZ ⟨c,hc⟩).2 D
    simpa [forbidden,hc] using hdis

end
end ChenLihWu.Certificate
