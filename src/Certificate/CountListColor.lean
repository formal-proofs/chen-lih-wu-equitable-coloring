module

public import Certificate.CountConnectivity
public import Certificate.NeighborCounts

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open Relation
open scoped BigOperators

variable {F : FiniteGraph} {α : Type} [DecidableEq α]

/-- The coloring is relevant only on the indicated set. -/
def ProperFromLists (F : FiniteGraph) (X : Finset F.Vertex) (L : F.Vertex → Finset α)
    (f : F.Vertex → α) : Prop :=
  (∀ x ∈ X, f x ∈ L x) ∧ ∀ x ∈ X, ∀ y ∈ X, F.graph.Adj x y → f x ≠ f y

namespace ProperFromLists

variable {X Y : Finset F.Vertex} {L : F.Vertex → Finset α} {f : F.Vertex → α}

omit [DecidableEq α] in
theorem mono (h : ProperFromLists F X L f) (hYX : Y ⊆ X) : ProperFromLists F Y L f :=
  ⟨fun x hx => h.1 x (hYX hx),fun x hx y hy => h.2 x (hYX hx) y (hYX hy)⟩

omit [DecidableEq α] in
theorem raiseLists {M : F.Vertex → Finset α} (h : ProperFromLists F X L f)
    (hL : ∀ v ∈ X, L v ⊆ M v) : ProperFromLists F X M f :=
  ⟨fun v hv => hL v hv (h.1 v hv),h.2⟩

omit [DecidableEq α] in
/-- Extend a partial coloring by a prescribed color unused on the neighbors of the new vertex. -/
theorem insert_with_color {v : F.Vertex} (hf : ProperFromLists F X L f) (hnot : v ∉ X)
    {c : α} (hc : c ∈ L v) (hm : ∀ x ∈ X, F.graph.Adj v x → f x ≠ c) :
    ∃ g, ProperFromLists F (insert v X) L g := by
  classical
  let g := Function.update f v c
  have ho (x : F.Vertex) (hx : x ∈ X) : g x = f x := by
    have hne : x ≠ v := fun h => hnot (h ▸ hx)
    exact Function.update_of_ne hne ..
  have hv : g v = c := Function.update_self ..
  refine ⟨g,?_,?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hv.symm ▸ hc
    · exact (ho x hx).symm ▸ hf.1 x hx
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with ha | ha <;> rcases Finset.mem_insert.mp hb with hb | hb
    · exact (hab.ne (ha.trans hb.symm)).elim
    · subst a
      rw [hv,ho b hb]
      exact (hm b hb hab).symm
    · subst b
      rw [hv,ho a ha]
      exact hm a ha hab.symm
    · rw [ho a ha,ho b hb]
      exact hf.2 a ha b hb hab

theorem insert_color {v : F.Vertex} (hf : ProperFromLists F X L f) (hnot : v ∉ X)
    (hroom : (neighbors F X v).card < (L v).card) : ∃ g, ProperFromLists F (insert v X) L g := by
  obtain ⟨c, hc, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Finset.card_image_le.trans_lt hroom : ((neighbors F X v).image f).card < (L v).card)
  exact hf.insert_with_color hnot hc fun x hx ha he =>
    hn (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, ha⟩, he⟩)

/-- Color outside a fixed nonempty set, leaving a neighbor uncolored at
each step by growing the fixed set in the recursive call. -/
theorem outside_seed [Nonempty α] (X Y : Finset F.Vertex) (hX : ConnectedOn F X)
    (hY : Y.Nonempty) (hYX : Y ⊆ X) (L : F.Vertex → Finset α)
    (hL : ∀ x ∈ X \ Y, (neighbors F X x).card ≤ (L x).card) :
    ∃ f, ProperFromLists F (X \ Y) L f := by
  classical
  by_cases he : Y = X
  · exact ⟨fun _ => Classical.choice inferInstance,by
      rw [he,Finset.sdiff_self]; exact ⟨by simp,by simp⟩⟩
  obtain ⟨a,ha,v,hv,haAdj⟩ := hX.crossing hYX hY he
  obtain ⟨hvX,hvY⟩ := Finset.mem_sdiff.mp hv
  let Y' := insert v Y
  have hs : Y' ⊆ X := Finset.insert_subset_iff.mpr ⟨hvX,hYX⟩
  have hsub : X \ Y' ⊆ X \ Y := Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert _ _)
  obtain ⟨f,hf⟩ := outside_seed X Y' hX ⟨v,Finset.mem_insert_self _ _⟩ hs L (fun x hx => hL x (hsub hx))
  have hv' : v ∉ X \ Y' := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
  have heq : insert v (X \ Y') = X \ Y := Finset.sdiff_insert_insert_of_mem_of_notMem hvX hvY
  rw [← heq]
  apply hf.insert_color hv'
  have hstrict : neighbors F (X \ Y') v ⊂ neighbors F X v := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset_filter _ Finset.sdiff_subset,?_⟩
    intro h
    have haN : a ∈ neighbors F X v := Finset.mem_filter.mpr ⟨hYX ha,haAdj.symm⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (h.symm ▸ haN)).1).2 (Finset.mem_insert_of_mem ha)
  exact (Finset.card_lt_card hstrict).trans_le (hL v hv)
termination_by (X \ Y).card
decreasing_by
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub,fun he => (Finset.mem_sdiff.mp (he.symm ▸ hv)).2 (Finset.mem_insert_self _ _)⟩)

theorem of_slack [Nonempty α] (hX : ConnectedOn F X) {a : F.Vertex} (ha : a ∈ X)
    (hL : ∀ v ∈ X, (neighbors F X v).card ≤ (L v).card)
    (hslack : (neighbors F X a).card < (L a).card) :
    ∃ f, ProperFromLists F X L f := by
  have hs : ({a} : Finset F.Vertex) ⊆ X := Finset.singleton_subset_iff.mpr ha
  obtain ⟨f,hf⟩ := outside_seed X {a} hX ⟨a,Finset.mem_singleton_self _⟩ hs L
    (fun v hv => hL v (Finset.mem_sdiff.mp hv).1)
  rw [← Finset.insert_sdiff_self_of_mem ha]
  exact hf.insert_color (fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self _))
    ((count_neighbors_mono (Y := X) Finset.sdiff_subset a).trans_lt hslack)

def reduced (F : FiniteGraph) (Y : Finset F.Vertex) (L : F.Vertex → Finset α)
    (f : F.Vertex → α) (x : F.Vertex) : Finset α :=
  L x \ (neighbors F Y x).image f

theorem reduced_card (Y : Finset F.Vertex) (L : F.Vertex → Finset α)
    (f : F.Vertex → α) (x : F.Vertex) :
    (L x).card ≤ (reduced F Y L f x).card + ((neighbors F Y x).image f).card :=
  Finset.card_le_card_sdiff_add_card

/-- Removing precolored vertices loses at most one available color per removed neighbor. -/
theorem degree_le_reduced (hY : Y ⊆ X) (L : F.Vertex → Finset α) (f : F.Vertex → α)
    (v : F.Vertex) (hL : (neighbors F X v).card ≤ (L v).card) :
    (neighbors F (X \ Y) v).card ≤ (reduced F Y L f v).card := by
  have split := count_neighbors_sdiff (F := F) hY v
  have loss := reduced_card (F := F) Y L f v
  have image_bound : ((neighbors F Y v).image f).card ≤ (neighbors F Y v).card := Finset.card_image_le
  omega

theorem join_reduced {g : F.Vertex → α}
    (hf : ProperFromLists F X L f) (hg : ProperFromLists F Y (reduced F X L f) g)
    (hd : Disjoint X Y) : ∃ h, ProperFromLists F (X ∪ Y) L h := by
  classical
  let h (x : F.Vertex) := if x ∈ X then f x else g x
  have hX (x : F.Vertex) (hx : x ∈ X) : h x = f x := ite_eq_left hx
  have hY (x : F.Vertex) (hx : x ∈ Y) : h x = g x :=
    ite_eq_right (fun hx' => Finset.disjoint_left.mp hd hx' hx)
  have hm (x : F.Vertex) (hx : x ∈ X) (y : F.Vertex) (hy : y ∈ Y) (ha : F.graph.Adj x y) :
      f x ≠ g y := fun he => (Finset.mem_sdiff.mp (hg.1 y hy)).2
    (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,ha.symm⟩,he⟩)
  refine ⟨h,?_,?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rw [hX x hx]
      exact hf.1 x hx
    · rw [hY x hx]
      exact (Finset.mem_sdiff.mp (hg.1 x hx)).1
  · intro x hx y hy ha
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · rw [hX x hx,hX y hy]
      exact hf.2 x hx y hy ha
    · rw [hX x hx,hY y hy]
      exact hm x hx y hy ha
    · rw [hY x hx,hX y hy]
      exact (hm y hy x hx ha.symm).symm
    · rw [hY x hx,hY y hy]
      exact hg.2 x hx y hy ha

/-- A precoloring extends when the remaining graph is connected and some vertex
loses fewer available colors than it loses neighbors. -/
theorem extend_of_slack [Nonempty α] (hf : ProperFromLists F Y L f) (hY : Y ⊆ X)
    (hconn : ConnectedOn F (X \ Y)) {v : F.Vertex} (hv : v ∈ X \ Y)
    (hL : ∀ x ∈ X, (neighbors F X x).card ≤ (L x).card)
    (hslack : (L v ∩ (neighbors F Y v).image f).card < (neighbors F Y v).card) :
    ∃ g, ProperFromLists F X L g := by
  have split := count_neighbors_sdiff (F := F) hY v
  have size : (reduced F Y L f v).card + (L v ∩ (neighbors F Y v).image f).card = (L v).card :=
    Finset.card_sdiff_add_card_inter ..
  have bound := hL v (Finset.mem_sdiff.mp hv).1
  obtain ⟨g, hg⟩ := of_slack hconn hv
    (fun x hx => degree_le_reduced hY L f x (hL x (Finset.mem_sdiff.mp hx).1)) (by omega)
  exact Finset.union_sdiff_of_subset hY ▸ hf.join_reduced hg Finset.disjoint_sdiff

/-- In an uncolorable connected graph with degree lists, every degree bound is tight. -/
theorem degree_eq_of_uncolorable [Nonempty α] (hX : ConnectedOn F X)
    (hL : ∀ x ∈ X, (neighbors F X x).card ≤ (L x).card)
    (hn : ¬ ∃ f, ProperFromLists F X L f) {x : F.Vertex} (hx : x ∈ X) :
    (neighbors F X x).card = (L x).card := by
  by_contra hne
  exact hn (of_slack hX hx hL ((hL x hx).lt_of_ne hne))

end ProperFromLists

/-- If every neighborhood is a clique, connectedness forces a clique. -/
private theorem clique_of_clique_neighborhoods {X : Finset F.Vertex} (hc : ConnectedOn F X)
    (hcl : ∀ a ∈ X, Clique F (neighbors F X a)) : Clique F X := by
  intro u hu v hv hne
  have ht (w : F.Vertex) (hp : ReachOn F X u w) : u = w ∨ F.graph.Adj u w := by
    induction hp with
    | refl => exact Or.inl rfl
    | @tail a b _ hab ih =>
      obtain ⟨ha,hb,he⟩ := hab
      rcases ih with h | h
      · exact Or.inr (h ▸ he)
      · by_cases hue : u = b
        · exact Or.inl hue
        · exact Or.inr (hcl a ha u (Finset.mem_filter.mpr ⟨hu,h.symm⟩) b
            (Finset.mem_filter.mpr ⟨hb,he⟩) hue)
  exact (ht v (hc u hu v hv)).resolve_left hne

set_option maxHeartbeats 800000 in
/-- The two nonadjacent starting vertices in the regular case of Brooks' proof. -/
private theorem starting_pair {X : Finset F.Vertex} (hX : ConnectedOn F X)
    (hnc : NoCutOn F X) (hn : ¬ Clique F X)
    (hdeg : ∀ x ∈ X, 3 ≤ (neighbors F X x).card) :
    ∃ a ∈ X, ∃ b ∈ X, ∃ r ∈ (X.erase a).erase b,
      a ≠ b ∧ F.graph.Adj r a ∧ F.graph.Adj r b ∧ ¬ F.graph.Adj a b ∧
      ConnectedOn F ((X.erase a).erase b) := by
  classical
  by_cases hnc' : ∀ x ∈ X, NoCutOn F (X.erase x)
  · have he : ∃ r ∈ X, ¬ Clique F (neighbors F X r) := by
      by_contra! hh
      exact hn (clique_of_clique_neighborhoods hX hh)
    obtain ⟨r,hr,h⟩ := he
    unfold Clique at h
    push Not at h
    obtain ⟨a,ha,b,hb,hab,hn⟩ := h
    obtain ⟨haX,hra⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbX,hrb⟩ := Finset.mem_filter.mp hb
    have hbr : b ∈ X.erase a := Finset.mem_erase.mpr ⟨hab.symm,hbX⟩
    exact ⟨a,haX,b,hbX,r,Finset.mem_erase.mpr ⟨hrb.ne,Finset.mem_erase.mpr ⟨hra.ne,hr⟩⟩,
      hab,hra,hrb,hn,hnc' a haX b hbr⟩
  · push Not at hnc'
    obtain ⟨r,hr,here⟩ := hnc'
    let H := X.erase r
    have hH := hnc r hr
    obtain ⟨A,B,hAB,hBA⟩ := EndPiece.two_end_pieces hH here
    have pick (E : EndPiece F H) : ∃ x ∈ E.block.erase E.root, F.graph.Adj r x := by
      have hR : E.root ≠ r := (Finset.mem_erase.mp (E.sub E.root_mem)).1
      have hs : E.block.erase E.root ⊆ X.erase E.root := fun x hx => Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hx).1,Finset.mem_of_mem_erase (E.sub (Finset.mem_of_mem_erase hx))⟩
      have hP : E.block.erase E.root ≠ X.erase E.root := fun he => by
        have hR' : r ∈ X.erase E.root := Finset.mem_erase.mpr ⟨hR.symm,hr⟩
        exact Finset.notMem_erase r X (E.sub (Finset.mem_of_mem_erase (he.symm ▸ hR')))
      obtain ⟨x,hx,y,hy,hxy⟩ := (hnc E.root (Finset.mem_of_mem_erase (E.sub E.root_mem))).crossing
        hs E.interior_nonempty hP
      have hyR : y ≠ r → y ∈ H \ E.block := fun hn => Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨hn,Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hy).1⟩,
          fun hyB => (Finset.mem_sdiff.mp hy).2 (Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1,hyB⟩)⟩
      have hy' : y = r := by by_contra hn; exact E.closedInterior x hx y (hyR hn) hxy
      exact ⟨x,hx,hy' ▸ hxy.symm⟩
    obtain ⟨a,ha,hra⟩ := pick A
    obtain ⟨b,hb,hrb⟩ := pick B
    have haH := A.sub (Finset.mem_of_mem_erase ha)
    have hbH := B.sub (Finset.mem_of_mem_erase hb)
    have haB : a ∉ B.block := fun h => Finset.disjoint_left.mp hAB ha h
    have hbA : b ∉ A.block := fun h => Finset.disjoint_left.mp hBA hb h
    have hab : a ≠ b := fun he => hbA (he ▸ Finset.mem_of_mem_erase ha)
    have hna := A.closedInterior a ha b (Finset.mem_sdiff.mpr ⟨hbH,hbA⟩)
    have hconn := (B.of_erase haB).erase_connected (A.erase_connected hH ha) hb
    have had : ∃ v ∈ (H.erase a).erase b, F.graph.Adj r v := by
      by_contra! hn
      have hsub : neighbors F X r ⊆ {a,b} := by
        intro v hv
        obtain ⟨hv,ha⟩ := Finset.mem_filter.mp hv
        by_cases ha' : v = a
        · exact Finset.mem_insert.mpr (Or.inl ha')
        by_cases hb' : v = b
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hb'))
        exact (hn v (Finset.mem_erase.mpr ⟨hb',Finset.mem_erase.mpr ⟨ha',
          Finset.mem_erase.mpr ⟨ha.ne.symm,hv⟩⟩⟩) ha).elim
      have hh := Finset.card_le_card hsub
      rw [show ({a,b} : Finset F.Vertex).card = 2 by simp [hab]] at hh
      have := hdeg r hr
      omega
    obtain ⟨v,hv,hrv⟩ := had
    have hr' : r ∈ (X.erase a).erase b :=
      Finset.mem_erase.mpr ⟨hrb.ne, Finset.mem_erase.mpr ⟨hra.ne, hr⟩⟩
    have he : insert r ((H.erase a).erase b) = (X.erase a).erase b := by
      rw [show H = X.erase r from rfl, Finset.erase_right_comm (a := r) (b := a),
        Finset.erase_right_comm (a := r) (b := b), Finset.insert_erase hr']
    exact ⟨a,Finset.mem_of_mem_erase haH,b,Finset.mem_of_mem_erase hbH,r,
      hr', hab,hra,hrb,hna,he ▸ hconn.insert_of_neighbor hv hrv⟩

set_option maxHeartbeats 800000 in
/-- Uniform lists of size at least the regular degree suffice in the
two-connected, noncomplete case of Brooks' theorem. -/
theorem regular_from_uniform_list {X : Finset F.Vertex} (hX : ConnectedOn F X)
    (hnc : NoCutOn F X) (hn : ¬ Clique F X) {d : ℕ} (hd : 3 ≤ d)
    (hdeg : ∀ x ∈ X, (neighbors F X x).card = d) (M : Finset α) (hM : d ≤ M.card) :
    ∃ f, ProperFromLists F X (fun _ => M) f := by
  classical
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < M.card by omega)
  let : Nonempty α := ⟨c⟩
  obtain ⟨a,ha,b,hb,r,hr,hab,hra,hrb,hnab,hconnected⟩ :=
    starting_pair hX hnc hn (fun x hx => (hdeg x hx).symm ▸ hd)
  let T : Finset F.Vertex := {a,b}
  have hTs : T ⊆ X := Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩
  have hR : X \ T = (X.erase a).erase b := by
    ext x
    simp only [T,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    tauto
  let f : F.Vertex → α := fun _ => c
  have hf : ProperFromLists F T (fun _ => M) f := by
    refine ⟨fun _ _ => hc,?_⟩
    intro u hu v hv h
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (h.ne rfl).elim
    · exact (hnab h).elim
    · exact (hnab h.symm).elim
    · exact (h.ne rfl).elim
  apply hf.extend_of_slack hTs (hR.symm ▸ hconnected) (hR.symm ▸ hr)
    (fun x hx => (hdeg x hx).le.trans hM)
  -- The root sees both precolored vertices, which forbid only their common color.
  have hN : neighbors F T r = T := Finset.filter_true_of_mem fun v hv => by
    rcases Finset.mem_insert.mp hv with h | h
    · exact h.symm ▸ hra
    · exact (Finset.mem_singleton.mp h).symm ▸ hrb
  rw [hN, Finset.image_const (s := T) (Finset.insert_nonempty ..) c]
  exact (Finset.card_le_card (Finset.inter_subset_right (s₁ := M))).trans_lt (by simp [T, hab])

end
end ChenLihWu.Certificate
