module

public import Certificate.CountRows

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CountContext

variable {F : FiniteGraph} {k s : ℕ} {S : State F k s} (P : CountContext S)

abbrev Row (S : State F k s) (c : Fin k) := Representatives F S.φ.b S.φ.B (S.φ.cls c)

def Allowed (P : CountContext S) {c : Fin k} (D : Row S c) : Prop :=
  ∀ x ∈ D.proposals, c ≠ P.marked ∧ P.repeats ≠ 0 ∧ x ∉ P.forbidden c

def weighted (P : CountContext S) (D : ∀ c, Row S c) : ℚ :=
  ∑ c ∈ P.labels, P.weight c * (D c).wp

/-- Combine the rows on two disjoint, nonadjacent sets, adding their weights. -/
theorem combine_rows {X Y : Finset F.Vertex} (A B : ∀ c, Row S c)
    (hA : ∀ c, (A c).support ⊆ X) (hB : ∀ c, (B c).support ⊆ Y)
    (hdis : Disjoint X Y) (hmiss : Misses F X Y)
    (allowedA : ∀ c, P.Allowed (A c)) (allowedB : ∀ c, P.Allowed (B c)) :
    ∃ D : ∀ c, Row S c, (∀ c, (D c).support ⊆ X ∪ Y) ∧
      (∀ c, (D c).contactsUsed = (A c).contactsUsed ∪ (B c).contactsUsed) ∧
      (∀ c, P.Allowed (D c)) ∧ P.weighted D = P.weighted A + P.weighted B := by
  have combine (c : Fin k) := (A c).combine (B c) (by have := P.residual_ge; omega)
    (hdis.mono (hA c) (hB c)) (hmiss.mono ((A c).contactsUsed_subset_support.trans (hA c))
      ((B c).contactsUsed_subset_support.trans (hB c)))
  choose D support contacts proposals weight using combine
  refine ⟨D, ?_, contacts, ?_, ?_⟩
  · intro c
    rw [support]
    exact Finset.union_subset_union (hA c) (hB c)
  · intro c x hx
    rw [proposals] at hx
    exact (Finset.mem_union.mp hx).elim (allowedA c x) (allowedB c x)
  · simp only [weighted, weight, mul_add, Finset.sum_add_distrib]

/-- Reservations made independently of the eventual pairing of the class
labels. The unreserved vertices are available for the degree-list coloring. -/
structure Reservation (P : CountContext S) (H : Finset F.Vertex) where
  covered : Finset F.Vertex
  covered_sub : covered ⊆ H
  covered_nonempty : covered.Nonempty
  charged : Finset F.Vertex
  charged_sub : charged ⊆ H
  atClass : ∀ c, Row S c
  support : ∀ c, (atClass c).support ⊆ covered
  misses : ∀ c, Misses F (atClass c).contactsUsed (H \ covered)
  allowed : ∀ c, P.Allowed (atClass c)
  estimate : 2 * (covered.card : ℚ) - P.rate * P.budget charged ≤ P.weighted atClass

/-- Local pieces are taken inside a whole residual component. -/
structure ComponentWithin (S : State F k s) (H : Finset F.Vertex) : Prop where
  sub : H ⊆ S.φ.B
  closed : ∀ x ∈ H, ∀ y ∈ S.φ.B, F.graph.Adj x y → y ∈ H
  connected : ConnectedOn F H
  nonempty : H.Nonempty

theorem ComponentWithin.neighbors_eq {H : Finset F.Vertex} (hH : ComponentWithin S H) {x : F.Vertex}
    (hx : x ∈ H) : neighbors F H x = neighbors F S.φ.B x := by
  ext v
  exact ⟨fun h => Finset.mem_filter.mpr ⟨hH.sub (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩,
    fun h => Finset.mem_filter.mpr ⟨hH.closed x hx v (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2,
      (Finset.mem_filter.mp h).2⟩⟩

theorem ComponentWithin.clique_bound (hm : Minimal k s F) {H : Finset F.Vertex}
    (hH : ComponentWithin S H) {Q : Finset F.Vertex} (hQ : Q ⊆ H) (hcl : Clique F Q) :
    Q.card ≤ S.φ.b := by
  classical
  obtain ⟨g,_⟩ := S.equitable_of_subset_residual hm (Finset.Subset.refl _)
  let q (v : ↥Q) : Fin S.φ.b := g ⟨v.val,hH.sub (hQ v.property)⟩
  have hi : Function.Injective q := by
    intro a b h
    by_contra he
    have hne : a.val ≠ b.val := fun e => he (Subtype.ext e)
    exact g.valid (show (F.induced S.φ.B).graph.Adj ⟨a.val,hH.sub (hQ a.property)⟩
      ⟨b.val,hH.sub (hQ b.property)⟩ from hcl _ a.property _ b.property hne) h
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective q hi

def groupRow (G : Finset F.Vertex) (hG : G ⊆ S.φ.B) (c : Fin k) : Row S c :=
  Representatives.of_vertices (soloChoice S G c) (P.proposalChoice G c)
    (fun _ hx => hG (soloChoice_eligible hx).1)
    (fun _ hx => hG (P.proposalChoice_fields hx).1)
    (fun _ hx => (soloChoice_eligible hx).2)
    (fun x hx y hy h => h.ne (Finset.card_le_one.mp (soloChoice_card_le (S := S) G c) x hx y hy))
    (Finset.disjoint_left.mpr fun x hx hs => (P.proposalChoice_fields hx).2.2.2.1
      ⟨x,Finset.mem_filter.mpr (soloChoice_eligible hs)⟩)
    (fun _ hx => (P.proposalChoice_fields hx).2.1)
    (fun _ hx y hy _ => (P.proposalChoice_fields hx).2.2.2.1
      ⟨y,Finset.mem_filter.mpr (soloChoice_eligible hy)⟩)

theorem groupRow_support (G : Finset F.Vertex) (hG : G ⊆ S.φ.B) (c : Fin k) :
    (P.groupRow G hG c).support ⊆ G := by
  change (soloChoice S G c ∪ P.proposalChoice G c) ∪ (∅ : Finset (Finset F.Vertex)).biUnion id ⊆ G
  simp only [Finset.biUnion_empty,Finset.union_empty]
  exact Finset.union_subset (fun _ hx => (soloChoice_eligible hx).1)
    (fun _ hx => (P.proposalChoice_fields hx).1)

theorem groupRow_contactsUsed (G : Finset F.Vertex) (hG : G ⊆ S.φ.B) (c : Fin k) :
    (P.groupRow G hG c).contactsUsed = (P.groupRow G hG c).support := by
  rfl

theorem groupRow_allowed (G : Finset F.Vertex) (hG : G ⊆ S.φ.B) (c : Fin k) :
    P.Allowed (P.groupRow G hG c) :=
  fun _ hx => let ⟨_,_,hZ,_,hm,ht⟩ := P.proposalChoice_fields hx; ⟨hm,ht,hZ⟩

theorem groupRow_weighted (G : Finset F.Vertex) (hG : G ⊆ S.φ.B) :
    P.weighted (P.groupRow G hG) = ∑ c ∈ P.labels, P.groupWeight G c := by
  apply Finset.sum_congr rfl
  intro c hc
  simp [groupRow,Representatives.of_vertices,Representatives.empty,Representatives.wp,groupWeight]

private theorem full_block_boundary (hm : Minimal k s F) {H : Finset F.Vertex}
    (hH : ComponentWithin S H) (E : EndPiece F H) (hQ : E.block.card = S.φ.b)
    (hcl : Clique F E.block) :
    (∑ y ∈ E.block, (neighbors F (S.φ.B \ E.block) y).card) ≤ 1 := by
  have hzero (x : F.Vertex) (hx : x ∈ E.block.erase E.root) :
      (neighbors F (S.φ.B \ E.block) x).card = 0 := by
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hv,ha⟩ := Finset.mem_filter.mp hv
    obtain ⟨hvB,hn⟩ := Finset.mem_sdiff.mp hv
    have hvH := hH.closed x (E.sub (Finset.mem_of_mem_erase hx)) v hvB ha
    exact E.closedInterior x hx v (Finset.mem_sdiff.mpr ⟨hvH,hn⟩) ha
  have hroot : (neighbors F (S.φ.B \ E.block) E.root).card ≤ 1 := by
    have hxB := hH.sub (E.sub E.root_mem)
    have hsplit := count_neighbors_sdiff (E.sub.trans hH.sub) E.root
    have hdeg := S.φ.residual_degree hm E.root hxB
    have hsub : E.block.erase E.root ⊆ neighbors F E.block E.root :=
      fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hv,
        hcl _ E.root_mem _ (Finset.mem_of_mem_erase hv) (Finset.mem_erase.mp hv).1.symm⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem E.root_mem,hQ] at hcard
    omega
  have he := Finset.sum_erase_add (f := fun x => (neighbors F (S.φ.B \ E.block) x).card)
    E.block E.root_mem
  rw [Finset.sum_eq_zero hzero,zero_add] at he
  exact he.symm ▸ hroot

set_option maxHeartbeats 1000000 in
theorem reservation_of_clique (hm : Minimal k s F) {H : Finset F.Vertex}
    (hH : ComponentWithin S H) (E : EndPiece F H) (hb : 3 ≤ S.φ.b) (hcl : Clique F E.block) :
    ∃ R : Reservation P H, R.charged ⊆ E.block.erase E.root ∧
      (E.block.card = S.φ.b → R.charged = ∅) := by
  classical
  let B := E.block
  let I := B.erase E.root
  have hB : B.card ≤ S.φ.b := hH.clique_bound hm E.sub hcl
  have hI : I.card = B.card - 1 := Finset.card_erase_of_mem E.root_mem
  have hi : I ⊆ B := Finset.erase_subset _ _
  have hMiss : Misses F I (H \ B) := E.closedInterior
  by_cases he : B.card = S.φ.b
  · have hclique : B ⊆ S.φ.B := E.sub.trans hH.sub
    let D (c : Fin k) : Row S c := Representatives.of_block B I hclique he hcl
      (by rw [ite_eq_right (by omega : S.φ.b ≠ 2)]; exact full_block_boundary hm hH E he hcl) hi (by omega)
    have hD (c : Fin k) : (D c).support = B := by simp [D,Representatives.support,Representatives.of_block]
    have hC (c : Fin k) : (D c).contactsUsed = I := by simp [D,Representatives.contactsUsed,Representatives.of_block]
    have hW : P.weighted D = 2 * (B.card : ℚ) := by
      have he' : (B.card : ℚ) = S.φ.b := by exact_mod_cast he
      simpa [weighted,D,Representatives.wp,Representatives.of_block,he'] using P.sum_weight
    exact ⟨⟨B,E.sub,E.erase_root_nonempty,∅,Finset.empty_subset _,D,fun c => (hD c).symm ▸ Finset.Subset.refl B,
      fun c => (hC c).symm ▸ hMiss,fun _ _ hx => (Finset.notMem_empty _ hx).elim,
      by simp [budget,hW]⟩,Finset.empty_subset _,fun _ => rfl⟩
  · have hsize : I.card ≤ S.φ.b - 2 := by omega
    have hd (x : F.Vertex) (hx : x ∈ I) : (neighbors F S.φ.B x).card = B.card-1 := by
      rw [← hH.neighbors_eq (E.sub (hi hx)),E.neighbors_interior hx]
      have heq : neighbors F B x = B.erase x := by
        ext v
        refine ⟨fun hv => Finset.mem_erase.mpr
          ⟨(Finset.mem_filter.mp hv).2.ne.symm,(Finset.mem_filter.mp hv).1⟩,?_⟩
        intro hv
        obtain ⟨hne,hvB⟩ := Finset.mem_erase.mp hv
        exact Finset.mem_filter.mpr ⟨hvB,hcl x (hi hx) v hvB hne.symm⟩
      rw [heq,Finset.card_erase_of_mem (hi hx)]
    let D := P.groupRow I (hi.trans (E.sub.trans hH.sub))
    have hD (c : Fin k) : (D c).support ⊆ I := P.groupRow_support _ _ c
    refine ⟨⟨B,E.sub,E.erase_root_nonempty,I,hi.trans E.sub,D,fun c => (hD c).trans hi,?_ ,fun c => P.groupRow_allowed _ _ c,?_⟩,
      Finset.Subset.refl _,fun h => (he h).elim⟩
    · intro c
      rw [P.groupRow_contactsUsed]
      exact hMiss.mono (hD c) (Finset.Subset.refl _)
    · rw [P.groupRow_weighted]
      have h := P.group_lower_bound hm I E.interior_nonempty (hi.trans (E.sub.trans hH.sub)) hsize (B.card-1) hd
      have hp : 0 < B.card := Finset.card_pos.mpr E.erase_root_nonempty
      have hC : ((B.card - 1 : ℕ) : ℚ) + (I.card : ℚ) + 2 = 2 * B.card := by
        exact_mod_cast (show B.card-1+I.card+2 = 2*B.card by omega)
      linarith

theorem degree_two_triangle_free {B : Finset F.Vertex}
    (hB : ConnectedOn F B) (hc : 4 ≤ B.card)
    (hd : ∀ x ∈ B, (neighbors F B x).card = 2) {r a b : F.Vertex}
    (hr : r ∈ B) (ha : a ∈ B) (hb : b ∈ B)
    (h₁ : F.graph.Adj r a) (h₂ : F.graph.Adj r b) :
    ¬ F.graph.Adj a b := by
  classical
  intro h
  let T : Finset F.Vertex := {r,a,b}
  have hT : T ⊆ B := Finset.insert_subset_iff.mpr
    ⟨hr,Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩⟩
  obtain ⟨hcl, hTc⟩ : F.graph.IsNClique 3 T :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨h₁, h₂, h⟩
  have hclosed (x : F.Vertex) (hx : x ∈ T) (y : F.Vertex) (hy : y ∈ B) (hxy : F.graph.Adj x y) :
      y ∈ T := by
    have hsub : T.erase x ⊆ neighbors F B x := fun v hv => Finset.mem_filter.mpr
      ⟨hT (Finset.mem_of_mem_erase hv),hcl hx (Finset.mem_of_mem_erase hv) (Finset.mem_erase.mp hv).1.symm⟩
    have he := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hx,hTc,hd x (hT hx)])
    have hn : y ∈ neighbors F B x := Finset.mem_filter.mpr ⟨hy,hxy⟩
    exact Finset.mem_of_mem_erase (he.symm ▸ hn)
  have he := hB.closed_subset_eq hT ⟨r,Finset.mem_insert_self _ _⟩ hclosed
  rw [← he,hTc] at hc
  omega

set_option maxHeartbeats 1500000 in
theorem reservation_of_cycle (hm : Minimal k s F) {H : Finset F.Vertex}
    (hH : ComponentWithin S H) (E : EndPiece F H) (hb : 3 ≤ S.φ.b) (hc : 4 ≤ E.block.card)
    (hd : ∀ x ∈ E.block, (neighbors F E.block x).card = 2) :
    ∃ R : Reservation P H, R.charged = neighbors F E.block E.root := by
  classical
  obtain ⟨a, b, hab, hNeighbors⟩ := Finset.card_eq_two.mp (hd _ E.root_mem)
  have ha : a ∈ neighbors F E.block E.root := hNeighbors ▸ Finset.mem_insert_self _ _
  have hbb : b ∈ neighbors F E.block E.root := hNeighbors ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨haB,hra⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbB,hrb⟩ := Finset.mem_filter.mp hbb
  have haI : a ∈ E.block.erase E.root := Finset.mem_erase.mpr ⟨hra.ne.symm,haB⟩
  have hbI : b ∈ E.block.erase E.root := Finset.mem_erase.mpr ⟨hrb.ne.symm,hbB⟩
  have hnab := degree_two_triangle_free E.connected hc hd E.root_mem haB hbB hra hrb
  let G : Finset F.Vertex := {a,b}
  let N₁ := neighbors F H a
  let N₂ := neighbors F H b
  let Q := G ∪ (N₁ ∪ N₂)
  have hAs : ({a} : Finset F.Vertex) ⊆ S.φ.B := Finset.singleton_subset_iff.mpr (hH.sub (E.sub haB))
  have hBs : ({b} : Finset F.Vertex) ⊆ S.φ.B := Finset.singleton_subset_iff.mpr (hH.sub (E.sub hbB))
  have hAH : a ∈ H := E.sub haB
  have hBH : b ∈ H := E.sub hbB
  have hGs : G ⊆ H := Finset.insert_subset_iff.mpr ⟨hAH,Finset.singleton_subset_iff.mpr hBH⟩
  have hQs : Q ⊆ H := Finset.union_subset hGs (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hpart : (N₁ ∪ N₂).card + (N₁ ∩ N₂).card = 4 := by
    have h1 : N₁.card = 2 := (congrArg Finset.card (E.neighbors_interior haI)).trans (hd a haB)
    have h2 : N₂.card = 2 := (congrArg Finset.card (E.neighbors_interior hbI)).trans (hd b hbB)
    rw [Finset.card_union_add_card_inter,h1,h2]
  have hNpos : 0 < (N₁ ∩ N₂).card := Finset.card_pos.mpr ⟨E.root,Finset.mem_inter.mpr
    ⟨Finset.mem_filter.mpr ⟨E.sub E.root_mem,hra.symm⟩,Finset.mem_filter.mpr ⟨E.sub E.root_mem,hrb.symm⟩⟩⟩
  have hQc : Q.card ≤ 5 := by
    have hs : Q.card ≤ G.card + (N₁ ∪ N₂).card := Finset.card_union_le _ _
    have hg : G.card = 2 := by simp [G,hab]
    omega
  obtain ⟨D, hs, _, allowed, weight⟩ := P.combine_rows _ _
    (P.groupRow_support {a} hAs) (P.groupRow_support {b} hBs)
    (by simpa using hab) (by simpa [Misses] using hnab)
    (P.groupRow_allowed {a} hAs) (P.groupRow_allowed {b} hBs)
  have support (c : Fin k) : (D c).support ⊆ G := by simpa [G] using hs c
  refine ⟨⟨Q,hQs,⟨a,Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩,G,hGs,D,
    fun c => (support c).trans Finset.subset_union_left, ?_, allowed, ?_⟩,hNeighbors.symm⟩
  · intro c v hv w hw h
    obtain ⟨hwH,hwQ⟩ := Finset.mem_sdiff.mp hw
    have hvG := support c ((D c).contactsUsed_subset_support hv)
    rcases Finset.mem_insert.mp hvG with rfl | hv
    · exact hwQ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwH,h⟩)))
    · rw [Finset.mem_singleton.mp hv] at h
      exact hwQ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwH,h⟩)))
  · have endpoint_weight (v : F.Vertex) (hv : v ∈ E.block.erase E.root) (hs : {v} ⊆ S.φ.B) :
        5 - P.rate * P.budget {v} ≤ P.weighted (P.groupRow {v} hs) := by
      have hvB := Finset.mem_of_mem_erase hv
      have degree : (neighbors F S.φ.B v).card = 2 := by
        rw [← hH.neighbors_eq (E.sub hvB), E.neighbors_interior hv, hd v hvB]
      rw [P.groupRow_weighted]
      convert P.group_lower_bound hm {v} (Finset.singleton_nonempty _) hs
        (by rw [Finset.card_singleton]; omega) 2 (by simpa using degree)
        using 1
      norm_num
    have hGbudget : P.budget G = P.budget {a} + P.budget {b} := by
      unfold budget
      simp [G,hab]
    rw [weight,hGbudget]
    have hQc' : (Q.card : ℚ) ≤ 5 := by exact_mod_cast hQc
    nlinarith [endpoint_weight a haI hAs, endpoint_weight b hbI hBs]

end CountContext

end
end ChenLihWu.Certificate
