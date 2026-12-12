module

public import Certificate.CountListColor

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

variable {F : FiniteGraph} {α : Type} [DecidableEq α]

namespace EndPiece

variable {X : Finset F.Vertex} (E : EndPiece F X)

theorem neighbors_interior {x : F.Vertex} (hx : x ∈ E.block.erase E.root) :
    neighbors F X x = neighbors F E.block x := by
  ext v
  simp only [neighbors,Finset.mem_filter]
  refine ⟨fun ⟨hv,h⟩ => ⟨?_,h⟩,fun ⟨hv,h⟩ => ⟨E.sub hv,h⟩⟩
  by_contra hn
  exact E.closedInterior x hx v (Finset.mem_sdiff.mpr ⟨hv,hn⟩) h

theorem erase_root_nonempty (E : EndPiece F X) : E.block.Nonempty :=
  E.interior_nonempty.mono (Finset.erase_subset _ _)

end EndPiece

theorem connected_has_neighbor {X : Finset F.Vertex} (hX : ConnectedOn F X)
    (hcard : 2 ≤ X.card) {x : F.Vertex} (hx : x ∈ X) :
    (neighbors F X x).Nonempty := by
  have hproper : ({x} : Finset F.Vertex) ≠ X := fun he => by
    rw [← he,Finset.card_singleton] at hcard
    omega
  obtain ⟨a,ha,b,hb,h⟩ := hX.crossing (Finset.singleton_subset_iff.mpr hx)
    ⟨x,Finset.mem_singleton_self _⟩ hproper
  exact ⟨b,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1,(Finset.mem_singleton.mp ha) ▸ h⟩⟩

private theorem noCut_degree_two {X : Finset F.Vertex} (hX : ConnectedOn F X)
    (hnc : NoCutOn F X) (hc : 3 ≤ X.card) {x : F.Vertex} (hx : x ∈ X) :
    2 ≤ (neighbors F X x).card := by
  by_contra! h
  have hpos := Finset.card_pos.mpr (connected_has_neighbor hX (by omega) hx)
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (show (neighbors F X x).card = 1 by omega)
  have hyN : y ∈ neighbors F X x := hy.symm ▸ Finset.mem_singleton_self _
  obtain ⟨hyX,hxy⟩ := Finset.mem_filter.mp hyN
  have hxY : x ∈ X.erase y := Finset.mem_erase.mpr ⟨hxy.ne,hx⟩
  obtain ⟨z,hz⟩ := connected_has_neighbor (hnc y hyX) (by rw [Finset.card_erase_of_mem hyX]; omega) hxY
  have hzN : z ∈ neighbors F X x := Finset.filter_subset_filter _ (Finset.erase_subset _ _) hz
  exact (Finset.mem_erase.mp (Finset.mem_filter.mp hz).1).1 (Finset.mem_singleton.mp (hy ▸ hzN))

theorem clique_of_full_degrees {X : Finset F.Vertex}
    (h : ∀ x ∈ X, X.card - 1 ≤ (neighbors F X x).card) : Clique F X := by
  intro x hx y hy hne
  have hs : neighbors F X x ⊆ X.erase x := fun w hw =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.ne.symm,(Finset.mem_filter.mp hw).1⟩
  have hc : (X.erase x).card ≤ (neighbors F X x).card := by
    rw [Finset.card_erase_of_mem hx]
    exact h x hx
  have he := Finset.eq_of_subset_of_card_le hs hc
  exact (Finset.mem_filter.mp (he.symm ▸ Finset.mem_erase.mpr ⟨hne.symm,hy⟩)).2

private theorem precoloring_gives_slack [Nonempty α] {X : Finset F.Vertex}
    {L : F.Vertex → Finset α} (hL : ∀ x ∈ X, (neighbors F X x).card ≤ (L x).card)
    {a b : F.Vertex} (ha : a ∈ X) (hb : b ∈ X) (hab : F.graph.Adj a b)
    {c : α} (hc : c ∈ L a) (hn : c ∉ L b) (hconn : ConnectedOn F (X.erase a)) :
    ∃ f, ProperFromLists F X L f := by
  classical
  let f : F.Vertex → α := fun _ => c
  have hf : ProperFromLists F {a} L f := by
    refine ⟨?_, ?_⟩
    · simpa [f] using hc
    · simp
  have hb' : b ∈ X \ {a} := Finset.mem_sdiff.mpr ⟨hb, by simpa using hab.ne.symm⟩
  apply hf.extend_of_slack (Finset.singleton_subset_iff.mpr ha)
    (by rwa [Finset.sdiff_singleton_eq_erase]) hb' hL
  -- The neighbor a is removed, but its color was already unavailable at b.
  have hN : neighbors F {a} b = {a} := by simp [neighbors, hab.symm]
  simp [hN, f, hn]

set_option maxHeartbeats 1000000 in
/-- In a component with no coloring from its degree lists, each end
piece is a clique or has degree two throughout and at least four vertices.
This uses equality of lists on non-cut vertices and the regular case of Brooks. -/
theorem EndPiece.shape_of_uncolorable [Nonempty α] {X : Finset F.Vertex}
    (E : EndPiece F X) (hX : ConnectedOn F X) (L : F.Vertex → Finset α)
    (hL : ∀ x ∈ X, (neighbors F X x).card ≤ (L x).card)
    (hn : ¬ ∃ f, ProperFromLists F X L f) :
    Clique F E.block ∨ 4 ≤ E.block.card ∧ ∀ x ∈ E.block, (neighbors F E.block x).card = 2 := by
  classical
  let B := E.block
  let r := E.root
  let I := B.erase r
  have hI := E.noCut r E.root_mem
  obtain ⟨v,hv⟩ := E.interior_nonempty
  have hCard (x : F.Vertex) (hx : x ∈ X) : (neighbors F X x).card = (L x).card :=
    ProperFromLists.degree_eq_of_uncolorable hX hL hn hx
  have hsub (x : F.Vertex) (hx : x ∈ I) (y : F.Vertex) (hy : y ∈ B) (ha : F.graph.Adj x y) :
      L x ⊆ L y := by
    intro c hc
    by_contra h
    exact hn (precoloring_gives_slack hL (E.sub (Finset.mem_of_mem_erase hx)) (E.sub hy) ha hc h
      (E.erase_connected hX hx))
  let M := L v
  let d := M.card
  have hdL (x : F.Vertex) (hx : x ∈ I) : L x = M := by
    have hr := hI v hv x hx
    change L x = L v
    induction hr with
    | refl => rfl
    | @tail a b _ hab ih =>
      obtain ⟨ha,hb,he⟩ := hab
      exact (Finset.Subset.antisymm (hsub b hb a (Finset.mem_of_mem_erase ha) he.symm)
        (hsub a ha b (Finset.mem_of_mem_erase hb) he)).trans (ih ha)
  have hdeg (x : F.Vertex) (hx : x ∈ I) : (neighbors F B x).card = d := by
    rw [← E.neighbors_interior hx,hCard x (E.sub (Finset.mem_of_mem_erase hx)),hdL x hx]
  have hB2 : 2 ≤ B.card := by
    have h : 0 < (B.erase r).card := Finset.card_pos.mpr ⟨v,hv⟩
    have hrB : r ∈ B := E.root_mem
    rw [Finset.card_erase_of_mem hrB] at h
    omega
  have hdpos : 0 < d := by
    have h := Finset.card_pos.mpr (connected_has_neighbor E.connected hB2 (Finset.mem_of_mem_erase hv))
    rwa [hdeg v hv] at h
  let O := X \ B
  obtain ⟨f,hf⟩ := ProperFromLists.outside_seed X B hX E.erase_root_nonempty E.sub L
    (fun x hx => hL x (Finset.mem_sdiff.mp hx).1)
  let N := ProperFromLists.reduced F O L f
  have hU : O ∪ B = X := Finset.sdiff_union_of_subset E.sub
  have hN (x : F.Vertex) (hx : x ∈ B) : (neighbors F B x).card ≤ (N x).card := by
    have bound := ProperFromLists.degree_le_reduced (F := F) (X := X) (Y := O)
      Finset.sdiff_subset L f x (hL x (E.sub hx))
    have part : X \ O = B := Finset.sdiff_sdiff_eq_self E.sub
    exact part ▸ bound
  have hM (x : F.Vertex) (hx : x ∈ I) : N x = M := by
    have hO : neighbors F O x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hw,ha⟩ := Finset.mem_filter.mp hw
      exact E.closedInterior x hx w hw ha
    simp [N,ProperFromLists.reduced,hO,hdL x hx]
  have finish {g : F.Vertex → α} (hg : ProperFromLists F B N g) : False :=
    hn (hU ▸ hf.join_reduced hg Finset.disjoint_sdiff.symm)
  have hrootPos : 0 < (N r).card :=
    (Finset.card_pos.mpr (connected_has_neighbor E.connected hB2 E.root_mem)).trans_le (hN r E.root_mem)
  have hRN : N r ⊆ M := by
    intro c hc
    by_contra hnM
    obtain ⟨y,hy⟩ := connected_has_neighbor E.connected hB2 E.root_mem
    obtain ⟨hyB,hry⟩ := Finset.mem_filter.mp hy
    have hyI : y ∈ I := Finset.mem_erase.mpr ⟨hry.ne.symm,hyB⟩
    have hslot : (neighbors F I y).card < M.card := by
      have h := Finset.card_erase_lt_of_mem
        (Finset.mem_filter.mpr ⟨E.root_mem, hry.symm⟩ : r ∈ neighbors F B y)
      change (neighbors F I y).card < d
      rw [← hdeg y hyI]
      simpa only [I, neighbors, Finset.filter_erase] using h
    obtain ⟨g,hg⟩ := ProperFromLists.of_slack (L := fun _ => M) hI hyI
      (fun x hx => (count_neighbors_mono (Finset.erase_subset r B) x).trans
        (hdeg x hx).le) hslot
    have hgN : ProperFromLists F I N g :=
      hg.raiseLists (fun x hx => (hM x hx).symm.subset)
    obtain ⟨g', hg'⟩ := hgN.insert_with_color (Finset.notMem_erase r B) hc
      (fun x hx _ he => hnM (he ▸ hg.1 x hx))
    exact finish (Finset.insert_erase E.root_mem ▸ hg')
  have hbound (x : F.Vertex) (hx : x ∈ B) : (neighbors F B x).card ≤ d := by
    by_cases he : x = r
    · subst x
      exact (hN r E.root_mem).trans (Finset.card_le_card hRN)
    · exact (hdeg x (Finset.mem_erase.mpr ⟨he,hx⟩)).le
  have hno : ¬ ∃ g, ProperFromLists F B (fun _ => M) g := by
    rintro ⟨g,hg⟩
    obtain ⟨c,hc⟩ := Finset.card_pos.mp hrootPos
    let e := Equiv.swap (g r) c
    have hgr := hg.1 r E.root_mem
    have he (a : α) (ha : a ∈ M) : e a ∈ M := by
      by_cases h : a = g r
      · subst a
        simpa [e] using hRN hc
      · by_cases h' : a = c
        · subst a
          simpa [e] using hgr
        · simpa [e,Equiv.swap_apply_of_ne_of_ne h h'] using ha
    apply finish (g := fun x => e (g x))
    refine ⟨?_,fun x hx y hy ha heq => hg.2 x hx y hy ha (e.injective heq)⟩
    intro x hx
    by_cases h : x = r
    · subst x
      simpa [e] using hc
    · rw [hM x (Finset.mem_erase.mpr ⟨h,hx⟩)]
      exact he _ (hg.1 x hx)
  have hreg : ∀ x ∈ B, (neighbors F B x).card = d :=
    fun _ hx => ProperFromLists.degree_eq_of_uncolorable (L := fun _ => M) E.connected hbound hno hx
  by_cases hd3 : 3 ≤ d
  · left
    by_contra hcl
    exact hno (regular_from_uniform_list E.connected E.noCut hcl hd3 hreg M le_rfl)
  · by_cases hB3 : 3 ≤ B.card
    · have hTwo : 2 ≤ (neighbors F B r).card := noCut_degree_two E.connected E.noCut hB3 E.root_mem
      have hd2 : d = 2 := by have := hreg r E.root_mem; omega
      by_cases hB4 : 4 ≤ B.card
      · exact Or.inr ⟨hB4,fun x hx => (hreg x hx).trans hd2⟩
      · left
        change Clique F B
        exact clique_of_full_degrees (fun x hx => by have := hreg x hx; omega)
    · left
      change Clique F B
      exact clique_of_full_degrees (fun x hx => by have := hreg x hx; omega)

end
end ChenLihWu.Certificate
