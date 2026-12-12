module

public import Certificate.TreeContact

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open scoped BigOperators

/-- The forbidden clique-attachment pattern in manuscript Proposition 3.1(iii). -/
def FiniteGraph.CliqueAttachment (F : FiniteGraph) (k : ℕ) : Prop :=
  ∀ Q : Finset F.Vertex, Clique F Q → Q.card + 1 = k →
    ∀ x, x ∉ Q → (neighbors F Q x).card ≤ 1

namespace Almost

variable {F : FiniteGraph} {k s : ℕ}

theorem A_disjoint_B (φ : Almost F k s) : Disjoint φ.A φ.B := by
  exact Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha)

/-- Residual saturation forces the accessible degree to be exactly `a`.
This derived cardinality is proved, rather than put into a replacement axiom. -/
theorem saturated_accessible_card (φ : Almost F k s) (hm : Minimal k s F)
    (x : F.Vertex) (hx : x ∈ φ.B) (hfull : (neighbors F φ.B x).card = φ.b) :
    (neighbors F φ.A x).card = φ.a := by
  have himage : φ.accessible.image Option.some ⊆ (neighbors F φ.A x).image φ.color := by
    intro q hq
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨v,hv,hav⟩ := φ.residual_sees hm x hx c hc
    have hvcol : φ.color v = some c := by simpa [cls,fiber] using hv
    have hvA := φ.cls_sub_A c hc hv
    exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hvA,hav⟩,hvcol⟩
  have hlower : φ.a ≤ (neighbors F φ.A x).card := by
    calc
      φ.a = (φ.accessible.image Option.some).card :=
        (Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)).symm
      _ ≤ ((neighbors F φ.A x).image φ.color).card := Finset.card_le_card himage
      _ ≤ (neighbors F φ.A x).card := Finset.card_image_le
  have hpart := φ.neighbor_partition x
  have hdeg := hm.admissible.degree_bound x
  have hab := φ.a_add_b
  omega

end Almost

namespace State

variable {F : FiniteGraph} {k s : ℕ}

/-- The clique and common-neighbor conclusions of manuscript Lemma 3.5(ii),(iii).
Its accessible-degree hypothesis matches the manuscript; the correspondence
from residual saturation is the ordinary lemma above. -/
def AccessibleNeighborhoodCliques (S : State F k s) : Prop :=
  ∀ p ∈ S.φ.B, (neighbors F S.φ.A p).card = S.φ.a →
    Clique F (neighbors F S.φ.A p) ∧
      ∀ q ∈ S.φ.B, q ≠ p → (neighbors F S.φ.A q).card = S.φ.a →
        (neighbors F S.φ.A p ∩ neighbors F S.φ.A q).Nonempty →
          neighbors F S.φ.A p = neighbors F S.φ.A q ∧ F.graph.Adj p q

end State

theorem clique_erase_neighbors {F : FiniteGraph} {B Q : Finset F.Vertex}
    (hQB : Q ⊆ B) (hQ : Clique F Q) {x : F.Vertex} (hx : x ∈ Q) :
    Q.erase x ⊆ neighbors F B x := by
  intro y hy
  obtain ⟨hyx,hy⟩ := Finset.mem_erase.mp hy
  exact Finset.mem_filter.mpr ⟨hQB hy,hQ x hx y hy hyx.symm⟩

theorem clique_free_not_full {F : FiniteGraph} {B Q : Finset F.Vertex} {b : ℕ}
    (hcard : Q.card = b) {x : F.Vertex} (hx : x ∈ Q)
    (hfree : neighbors F B x ⊆ Q) : (neighbors F B x).card ≠ b := by
  have hsub : neighbors F B x ⊆ Q.erase x := by
    intro y hy
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.ne.symm,hfree hy⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx,hcard] at hle
  have hpos : 0 < b := hcard ▸ Finset.card_pos.mpr ⟨x,hx⟩
  omega

theorem clique_nonfull_free {F : FiniteGraph} {k s : ℕ} (hm : Minimal k s F)
    (S : State F k s) {Q : Finset F.Vertex} (hQB : Q ⊆ S.φ.B)
    (hQ : Clique F Q) (hcard : Q.card = S.φ.b) {x : F.Vertex} (hx : x ∈ Q)
    (hnot : (neighbors F S.φ.B x).card ≠ S.φ.b) : neighbors F S.φ.B x ⊆ Q := by
  have hsub := clique_erase_neighbors hQB hQ hx
  have hdeg := S.φ.residual_degree hm x (hQB hx)
  have hle : (neighbors F S.φ.B x).card ≤ (Q.erase x).card := by
    rw [Finset.card_erase_of_mem hx,hcard]
    omega
  have he : Q.erase x = neighbors F S.φ.B x := Finset.eq_of_subset_of_card_le hsub hle
  intro y hy
  exact Finset.erase_subset _ _ (he.symm ▸ hy)

namespace State

variable {F : FiniteGraph} {k s : ℕ}

theorem full_residual_neighbors_clique (hm : Minimal k s F) (S : State F k s)
    (hstructure : S.AccessibleNeighborhoodCliques) (u : F.Vertex) (hu : u ∈ S.φ.A) :
    Clique F ((neighbors F S.φ.B u).filter
      (fun p => (neighbors F S.φ.B p).card = S.φ.b)) := by
  intro p hp q hq hpq
  obtain ⟨hpN,hpFull⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqN,hqFull⟩ := Finset.mem_filter.mp hq
  have hpB := (Finset.mem_filter.mp hpN).1
  have hqB := (Finset.mem_filter.mp hqN).1
  have hpA := S.φ.saturated_accessible_card hm p hpB hpFull
  have hqA := S.φ.saturated_accessible_card hm q hqB hqFull
  have hcommon : (neighbors F S.φ.A p ∩ neighbors F S.φ.A q).Nonempty :=
    ⟨u,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hu,(Finset.mem_filter.mp hpN).2.symm⟩,
      Finset.mem_filter.mpr ⟨hu,(Finset.mem_filter.mp hqN).2.symm⟩⟩⟩
  exact ((hstructure p hpB hpA).2 q hqB hpq.symm hqA hcommon).2

/-- The middle assertion of Lemma 4.1(ii) is proved from the earlier
extremal-neighborhood and forbidden-attachment results. -/
theorem two_free_in_clique (hm : Minimal k s F) (S : State F k s)
    (hb : 2 ≤ S.φ.b) (hstructure : S.AccessibleNeighborhoodCliques)
    (hattach : F.CliqueAttachment k) (u : F.Vertex) (hu : u ∈ S.φ.A)
    (Q : Finset F.Vertex) (hQN : Q ⊆ neighbors F S.φ.B u)
    (hcard : Q.card = S.φ.b) (hQ : Clique F Q) :
    2 ≤ (Q.filter (fun q => neighbors F S.φ.B q ⊆ Q)).card := by
  classical
  let free := Q.filter (fun q => neighbors F S.φ.B q ⊆ Q)
  have hQB : Q ⊆ S.φ.B := hQN.trans (Finset.filter_subset _ _)
  change 2 ≤ free.card
  by_contra hn
  have hfreecard : free.card ≤ 1 := by omega
  have hex : ∃ z ∈ Q, ∀ q ∈ free, q = z := by
    by_cases hne : free.Nonempty
    · obtain ⟨z,hz⟩ := hne
      exact ⟨z,(Finset.mem_filter.mp hz).1,
        fun q hq => Finset.card_le_one.mp hfreecard q hq z hz⟩
    · have hpos : 0 < Q.card := by omega
      obtain ⟨z,hz⟩ := Finset.card_pos.mp hpos
      exact ⟨z,hz,fun q hq => (hne ⟨q,hq⟩).elim⟩
  obtain ⟨z,hz,honly⟩ := hex
  let P := Q.erase z
  have hPcard : P.card = S.φ.b - 1 := by
    rw [Finset.card_erase_of_mem hz,hcard]
  have hPfull : ∀ q ∈ P, (neighbors F S.φ.B q).card = S.φ.b := by
    intro q hq
    by_contra hnot
    have hqfree : q ∈ free := Finset.mem_filter.mpr
      ⟨(Finset.mem_erase.mp hq).2,
        clique_nonfull_free hm S hQB hQ hcard (Finset.mem_erase.mp hq).2 hnot⟩
    exact (Finset.mem_erase.mp hq).1 (honly q hqfree)
  have hPpos : 0 < P.card := by omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hPpos
  have hpQ := (Finset.mem_erase.mp hp).2
  have hpB := hQB hpQ
  let A₀ := neighbors F S.φ.A p
  have hAcard : A₀.card = S.φ.a := S.φ.saturated_accessible_card hm p hpB (hPfull p hp)
  have hAclique : Clique F A₀ := (hstructure p hpB hAcard).1
  have huA₀ : u ∈ A₀ := Finset.mem_filter.mpr ⟨hu,(Finset.mem_filter.mp (hQN hpQ)).2.symm⟩
  have hNA (q : F.Vertex) (hq : q ∈ P) : neighbors F S.φ.A q = A₀ := by
    by_cases he : q = p
    · subst q; rfl
    · have hqQ := (Finset.mem_erase.mp hq).2
      have hqB := hQB hqQ
      have hqA := S.φ.saturated_accessible_card hm q hqB (hPfull q hq)
      have huq : u ∈ neighbors F S.φ.A q := Finset.mem_filter.mpr
        ⟨hu,(Finset.mem_filter.mp (hQN hqQ)).2.symm⟩
      exact ((hstructure p hpB hAcard).2 q hqB he hqA
        ⟨u,Finset.mem_inter.mpr ⟨huA₀,huq⟩⟩).1.symm
  have hcross : ∀ q ∈ P, ∀ v ∈ A₀, F.graph.Adj q v := by
    intro q hq v hv
    have hvq : v ∈ neighbors F S.φ.A q := (hNA q hq).symm ▸ hv
    exact (Finset.mem_filter.mp hvq).2
  let K := A₀ ∪ P
  have hKclique : Clique F K := by
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact hAclique x hx y hy hxy
    · exact (hcross y hy x hx).symm
    · exact hcross x hx y hy
    · exact hQ x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 hxy
  have hdis : Disjoint A₀ P := by
    apply Finset.disjoint_left.mpr
    intro x hx hp'
    exact Finset.disjoint_left.mp S.φ.A_disjoint_B
      (Finset.mem_filter.mp hx).1 (hQB (Finset.mem_erase.mp hp').2)
  have hKcard : K.card + 1 = k := by
    change (A₀ ∪ P).card + 1 = k
    rw [Finset.card_union_of_disjoint hdis,hAcard,hPcard]
    have hab := S.φ.a_add_b
    omega
  have hzK : z ∉ K := by
    intro hz'
    rcases Finset.mem_union.mp hz' with hzA | hzP
    · exact Finset.disjoint_left.mp S.φ.A_disjoint_B (Finset.mem_filter.mp hzA).1 (hQB hz)
    · exact (Finset.mem_erase.mp hzP).1 rfl
  have hup : u ≠ p := by
    intro he
    subst u
    exact Finset.disjoint_left.mp S.φ.A_disjoint_B hu hpB
  have htwo : ({u,p} : Finset F.Vertex) ⊆ neighbors F K z := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with he | he
    · subst v
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ huA₀,
        (Finset.mem_filter.mp (hQN hz)).2.symm⟩
    · subst v
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hp,
        hQ z hz p hpQ (Finset.mem_erase.mp hp).1.symm⟩
  have hlower : 2 ≤ (neighbors F K z).card := by
    simpa [hup] using Finset.card_le_card htwo
  have hupper := hattach K hKclique hKcard z hzK
  omega

theorem full_residual_neighbors_bound (hm : Minimal k s F) (S : State F k s)
    (hb : 2 ≤ S.φ.b) (hstructure : S.AccessibleNeighborhoodCliques)
    (hattach : F.CliqueAttachment k) (u : F.Vertex) (hu : u ∈ S.φ.A) :
    ((neighbors F S.φ.B u).filter (fun q => (neighbors F S.φ.B q).card = S.φ.b)).card ≤
      S.φ.b - 1 := by
  classical
  let R := (neighbors F S.φ.B u).filter (fun q => (neighbors F S.φ.B q).card = S.φ.b)
  change R.card ≤ S.φ.b - 1
  by_contra hn
  have hR : S.φ.b ≤ R.card := by omega
  obtain ⟨Q,hQR,hcard⟩ := Finset.exists_subset_card_eq hR
  have hQN : Q ⊆ neighbors F S.φ.B u := hQR.trans (Finset.filter_subset _ _)
  have hQ : Clique F Q := fun x hx y hy =>
    full_residual_neighbors_clique hm S hstructure u hu x (hQR hx) y (hQR hy)
  have hfree := two_free_in_clique hm S hb hstructure hattach u hu Q hQN hcard hQ
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 <
    (Q.filter (fun q => neighbors F S.φ.B q ⊆ Q)).card by omega)
  have hqFull := (Finset.mem_filter.mp (hQR (Finset.mem_filter.mp hq).1)).2
  exact clique_free_not_full hcard (Finset.mem_filter.mp hq).1
    (Finset.mem_filter.mp hq).2 hqFull

theorem unique_residual_clique (hm : Minimal k s F) (S : State F k s)
    (hb : 2 ≤ S.φ.b) (hstructure : S.AccessibleNeighborhoodCliques)
    (hattach : F.CliqueAttachment k) (u : F.Vertex) (hu : u ∈ S.φ.A)
    (X : Finset F.Vertex) (hXN : X ⊆ neighbors F S.φ.B u) (hX : X.card = S.φ.b + 1)
    (Q : Finset F.Vertex) (hQX : Q ⊆ X) (hQc : Q.card = S.φ.b) (hQ : Clique F Q)
    (R : Finset F.Vertex) (hRX : R ⊆ X) (hRc : R.card = S.φ.b) (hR : Clique F R) : Q = R := by
  classical
  by_contra hne
  have hRnot : ¬ R ⊆ Q := by
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨r,hr,hrQ⟩ := Finset.not_subset.mp hRnot
  have hproper : Q ⊂ Q ∪ R := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_union_left,fun he => hrQ (he.symm ▸ Finset.mem_union_right Q hr)⟩
  have hUnionLower := Finset.card_lt_card hproper
  have hUnionUpper := Finset.card_le_card (Finset.union_subset hQX hRX)
  have hUnion : (Q ∪ R).card = S.φ.b + 1 := by omega
  have hInter : (Q ∩ R).card + 1 = S.φ.b := by
    have h := Finset.card_union_add_card_inter Q R
    omega
  have hXB : X ⊆ S.φ.B := hXN.trans (Finset.filter_subset _ _)
  have hfull : ∀ x ∈ Q ∩ R, (neighbors F S.φ.B x).card = S.φ.b := by
    intro x hx
    obtain ⟨hxQ,hxR⟩ := Finset.mem_inter.mp hx
    have hxUnion : x ∈ Q ∪ R := Finset.mem_union_left _ hxQ
    have hsub : (Q ∪ R).erase x ⊆ neighbors F S.φ.B x := by
      intro y hy
      obtain ⟨hyx,hy⟩ := Finset.mem_erase.mp hy
      rcases Finset.mem_union.mp hy with hy | hy
      · exact Finset.mem_filter.mpr ⟨hXB (hQX hy),hQ x hxQ y hy hyx.symm⟩
      · exact Finset.mem_filter.mpr ⟨hXB (hRX hy),hR x hxR y hy hyx.symm⟩
    have hlower := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hxUnion,hUnion] at hlower
    have hupper := S.φ.residual_degree hm x (hXB (hQX hxQ))
    omega
  let free := Q.filter (fun q => neighbors F S.φ.B q ⊆ Q)
  have hfree : 2 ≤ free.card := two_free_in_clique hm S hb hstructure hattach u hu Q
    (hQX.trans hXN) hQc hQ
  have hdis : Disjoint free (Q ∩ R) := by
    apply Finset.disjoint_left.mpr
    intro x hxf hxi
    exact clique_free_not_full hQc (Finset.mem_filter.mp hxf).1
      (Finset.mem_filter.mp hxf).2 (hfull x hxi)
  have hsub : free ∪ (Q ∩ R) ⊆ Q :=
    Finset.union_subset (Finset.filter_subset _ _) Finset.inter_subset_left
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,hQc] at hcount
  omega

theorem residual_cliques_of_structure (hm : Minimal k s F) (S : State F k s)
    (hb : 2 ≤ S.φ.b) (hstructure : S.AccessibleNeighborhoodCliques)
    (hattach : F.CliqueAttachment k) : S.ResidualNeighborhoodCliques := by
  intro u hu
  exact ⟨full_residual_neighbors_bound hm S hb hstructure hattach u hu,
    unique_residual_clique hm S hb hstructure hattach u hu⟩

end State

end
end ChenLihWu.Certificate
