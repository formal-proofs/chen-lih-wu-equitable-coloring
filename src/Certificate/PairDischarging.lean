module

public import Certificate.PairSolo

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace AccessiblePair

variable {F : FiniteGraph} {k s : ℕ} {φ : Almost F k s} (P : AccessiblePair φ)

def weight (y : F.Vertex) : ℤ :=
  if (neighbors F (φ.cls P.full) y).card = 1 then
    if y ∈ φ.badVertices then 3 else 4
  else 2

def charge (x : F.Vertex) : ℤ := ∑ y ∈ neighbors F φ.B x, P.weight y

def Special (x : F.Vertex) : Prop :=
  (neighbors F φ.B x).card = φ.b+1 ∧ (φ.soloNeighbors P.full x).card = φ.b ∧
    (φ.soloNeighbors P.full x ∩ φ.badVertices).card ≤ 1

theorem charge_formula {x : F.Vertex} (hx : x ∈ φ.cls P.full) :
    P.charge x = 2*(neighbors F φ.B x).card + 2*(φ.soloNeighbors P.full x).card -
      (φ.soloNeighbors P.full x ∩ φ.badVertices).card := by
  classical
  let N := neighbors F φ.B x
  let S := φ.soloNeighbors P.full x
  let D := S ∩ φ.badVertices
  have hfilter : S = N.filter (fun y => (neighbors F (φ.cls P.full) y).card = 1) :=
    solo_neighbors_eq_filter hx
  have hS : S ⊆ N := hfilter ▸ Finset.filter_subset _ _
  have hD : D ⊆ N := fun _ h => hS (Finset.mem_inter.mp h).1
  have hiff (y : F.Vertex) (hy : y ∈ N) : (neighbors F (φ.cls P.full) y).card = 1 ↔ y ∈ S := by
    rw [hfilter, Finset.mem_filter, and_iff_right hy]
  have hterm (y : F.Vertex) (hy : y ∈ N) :
      P.weight y = 2 + (if y ∈ S then (2 : ℤ) else 0) - (if y ∈ D then 1 else 0) := by
    by_cases h : y ∈ S <;> by_cases hd : y ∈ φ.badVertices <;> simp [weight,hiff y hy,D,hd,h]
  have hS' : N.filter (fun y => y ∈ S) = S := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hS)
  have hD' : N.filter (fun y => y ∈ D) = D := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hD)
  change (∑ y ∈ N, P.weight y) = _
  rw [Finset.sum_congr rfl hterm,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.sum_filter,← Finset.sum_filter,hS',hD']
  simp [N,S,D,mul_comm]

theorem charge_sum_lower (hm : Minimal k s F) :
    4 * (φ.B.card : ℤ) - φ.badVertices.card ≤ ∑ x ∈ φ.cls P.full, P.charge x := by
  classical
  have hlower (y : F.Vertex) (hy : y ∈ φ.B) :
      4 - (if y ∈ φ.badVertices then (1 : ℤ) else 0) ≤
        ∑ _ ∈ neighbors F (φ.cls P.full) y, P.weight y := by
    obtain ⟨x,hx,ha⟩ := φ.residual_sees hm y hy P.full P.full_accessible
    have hp : 0 < (neighbors F (φ.cls P.full) y).card :=
      Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,ha⟩⟩
    by_cases h : (neighbors F (φ.cls P.full) y).card = 1
    · by_cases hb : y ∈ φ.badVertices <;> simp [h,weight,hb]
    · simp [h,weight]
      split <;> omega
  change _ ≤ ∑ x ∈ φ.cls P.full, ∑ y ∈ neighbors F φ.B x, P.weight y
  rw [weighted_edge_count]
  apply le_trans _ (Finset.sum_le_sum hlower)
  rw [Finset.sum_sub_distrib,← Finset.sum_filter]
  have he : φ.B.filter (fun a => a ∈ φ.badVertices) = φ.badVertices :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
  simp [he, mul_comm]

theorem charge_large_special (hm : Minimal k s F) (hk : 4 ≤ k)
    (hmax : ∀ ψ : Almost F k s, ψ.a ≤ 2) (hb : 2 ≤ φ.b)
    (hproper : (F.induced φ.B).graph.Colorable φ.b)
    {x : F.Vertex} (hx : x ∈ φ.cls P.full) (hc : 4*(φ.b : ℤ) < P.charge x) :
    P.Special x := by
  have hf := P.charge_formula hx
  have hS := P.solos_le hm hk hmax hb hproper hx
  have hab := φ.a_add_b
  have ha := P.a_eq
  have hdB := (count_neighbors_mono (Finset.subset_univ φ.B) x).trans (hm.admissible.degree_bound x)
  have hn : (φ.soloNeighbors P.full x).Nonempty := by
    apply Finset.card_pos.mp
    by_contra!
    omega
  have hd := P.degreeB_le_of_solo hm hmax hx hn
  exact ⟨by omega,by omega,by omega⟩

theorem special_charge_le {x : F.Vertex} (hx : x ∈ φ.cls P.full) (hs : P.Special x) :
    P.charge x ≤ 4*(φ.b : ℤ)+2 := by
  obtain ⟨hd,hS,hbad⟩ := hs
  rw [P.charge_formula hx,hd,hS]
  omega

theorem special_neighbor (hm : Minimal k s F) (hmax : ∀ ψ : Almost F k s, ψ.a ≤ 2)
    (hb : 2 ≤ φ.b) {x : F.Vertex} (hx : x ∈ φ.cls P.full) (hs : P.Special x) :
    ∃ w ∈ φ.cls φ.small, neighbors F φ.A x = {w} := by
  have hn := Finset.card_pos.mp (show 0 < (φ.soloNeighbors P.full x).card by have := hs.2.1; omega)
  obtain ⟨y,hy⟩ := hn
  obtain ⟨z,hz,ha⟩ := P.solo_owner_sees_small hm hmax hx hy
  have hN : z ∈ neighbors F φ.A x :=
    Finset.mem_filter.mpr ⟨φ.cls_sub_A _ φ.small_accessible hz,ha⟩
  have hP := φ.neighbor_partition x
  have hab := φ.a_add_b
  have hda := hm.admissible.degree_bound x
  have he := hs.1
  have haa := P.a_eq
  exact ⟨z,hz,(Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hN) (by
    rw [Finset.card_singleton]
    omega)).symm⟩

theorem special_soloclique (hm : Minimal k s F) (hmax : ∀ ψ : Almost F k s, ψ.a ≤ 2)
    {x : F.Vertex} (hx : x ∈ φ.cls P.full)
    (hbad : (φ.soloNeighbors P.full x ∩ φ.badVertices).card ≤ 1) :
    Clique F (insert x (φ.soloNeighbors P.full x)) := by
  intro y hy z hz hne
  apply P.solo_clique hm hmax hx y hy z hz hne
  by_contra! h
  have hB : x ∉ φ.badVertices := fun h => (P.mem_B_iff x).mp (Finset.mem_filter.mp h).1 |>.2 hx
  have hsub : ({y,z} : Finset F.Vertex) ⊆ φ.soloNeighbors P.full x ∩ φ.badVertices := by
    apply Finset.insert_subset _ (Finset.singleton_subset_iff.mpr _)
    · exact Finset.mem_inter.mpr ⟨(Finset.mem_insert.mp hy).resolve_left (fun he => hB (he ▸ h.1)),h.1⟩
    · exact Finset.mem_inter.mpr ⟨(Finset.mem_insert.mp hz).resolve_left (fun he => hB (he ▸ h.2)),h.2⟩
  have := (Finset.card_le_card hsub).trans hbad
  simp [hne] at this

theorem contact_misses_solos (hm : Minimal k s F) (hk : 4 ≤ k)
    (hmax : ∀ ψ : Almost F k s, ψ.a ≤ 2) {x w : F.Vertex} (hx : x ∈ φ.cls P.full)
    (hw : w ∈ φ.cls φ.small) (hwa : F.graph.Adj w x)
    (hSc : (φ.soloNeighbors P.full x).card = φ.b)
    (hbad : (φ.soloNeighbors P.full x ∩ φ.badVertices).card ≤ 1)
    {y : F.Vertex} (hy : y ∈ φ.soloNeighbors P.full x) : ¬ F.graph.Adj w y := by
  let Q := insert x (φ.soloNeighbors P.full x)
  have hQ := P.special_soloclique hm hmax hx hbad
  have hxB : x ∉ φ.B := fun h => ((P.mem_B_iff x).mp h).2 hx
  have hwB : w ∉ φ.B := fun h => ((P.mem_B_iff w).mp h).1 hw
  have hxQ : x ∈ Q := Finset.mem_insert_self _ _
  have hwQ : w ∉ Q := fun h => (Finset.mem_insert.mp h).elim
    (fun he => (Finset.disjoint_left.mp P.disjoint_classes hw (he.symm ▸ hx)))
    (fun h => hwB (solo_neighbor_iff.mp h).1)
  have hc : Q.card+1 = k := by
    rw [Finset.card_insert_of_notMem (fun h => hxB (solo_neighbor_iff.mp h).1),hSc]
    have := φ.a_add_b
    have := P.a_eq
    omega
  intro ha
  have hsub : ({x,y} : Finset F.Vertex) ⊆ neighbors F Q w := Finset.insert_subset
    (Finset.mem_filter.mpr ⟨hxQ,hwa⟩)
    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hy,ha⟩))
  have h := (Finset.card_le_card hsub).trans (hm.clique_attachment hk Q hQ hc w hwQ)
  have hxy : x ≠ y := fun he => hxB (he.symm ▸ (solo_neighbor_iff.mp hy).1)
  simp [hxy] at h

end AccessiblePair
end
end ChenLihWu.Certificate
