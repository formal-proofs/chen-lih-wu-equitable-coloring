module

public import Certificate.CliqueAttachmentDense
public import Certificate.ResidualCliques

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

variable {F : FiniteGraph} {k s : ℕ}

/-- The deleted block consists of the clique and its outside vertex. The
two clique neighbors have the larger color lists needed for Hall's condition. -/
private theorem hall_of_attachment_lists {X : Finset F.Vertex} (hk : 4 ≤ k) (hX : X.card = k)
    (L : X → Finset (Fin k)) (x y z : X) (hyz : y ≠ z) (hx : 2 ≤ (L x).card)
    (hlist : ∀ v, v ≠ x → k ≤ (L v).card + 2)
    (hy : k ≤ (L y).card + 1) (hz : k ≤ (L z).card + 1)
    (hfull : (Finset.univ : Finset X).biUnion L = Finset.univ) :
    ∀ U : Finset X, U.card ≤ (U.biUnion L).card := by
  classical
  intro U
  have hX' : (Finset.univ : Finset X).card = k := by rw [Finset.card_univ,Fintype.card_coe,hX]
  by_cases hU : U = Finset.univ
  · rw [hU,hfull,hX',Finset.card_univ,Fintype.card_fin]
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ U,hU⟩)
  rw [hX'] at hlt
  have hle (u : X) (hu : u ∈ U) : (L u).card ≤ (U.biUnion L).card :=
    Finset.card_le_card (Finset.subset_biUnion_of_mem L hu)
  by_cases h : U.card ≤ 2
  · by_cases hn : U.Nonempty
    · obtain ⟨u,hu⟩ := hn
      have hb : 2 ≤ (L u).card := by
        by_cases he : u = x
        · exact he.symm ▸ hx
        · have := hlist u he
          omega
      exact h.trans (hb.trans (hle u hu))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  · by_cases hb : U.card ≤ k-2
    · obtain ⟨u,hu,hne⟩ : ∃ u ∈ U, u ≠ x := by
        by_contra! hh
        have hsub : U ⊆ {x} := fun v hv => Finset.mem_singleton.mpr (hh v hv)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hcard
        omega
      have := hlist u hne
      have := hle u hu
      omega
    · have hm : y ∈ U ∨ z ∈ U := by
        by_contra! hn
        have hd : Disjoint U ({y,z} : Finset X) := Finset.disjoint_left.mpr fun v hv hw => by
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact hn.1 hv
          · exact hn.2 (Finset.mem_singleton.mp hw ▸ hv)
        have hh := Finset.card_le_card (Finset.subset_univ (U ∪ {y,z}))
        rw [Finset.card_union_of_disjoint hd,hX'] at hh
        have hj : ({y,z} : Finset X).card = 2 := by simp [hyz]
        omega
      rcases hm with hm | hm
      · have := hle y hm
        omega
      · have := hle z hm
        omega

set_option maxHeartbeats 1600000 in
theorem Minimal.clique_attachment (hm : Minimal k s F) (hk : 4 ≤ k) : F.CliqueAttachment k := by
  classical
  intro Q hQ hc x hx
  by_contra! h
  obtain ⟨y,hy,z,hz,hyz⟩ := Finset.one_lt_card.mp h
  obtain ⟨hyQ,hxy⟩ := Finset.mem_filter.mp hy
  obtain ⟨hzQ,hxz⟩ := Finset.mem_filter.mp hz
  let X := insert x Q
  let Y := Finset.univ \ X
  have hX : X.card = k := by rw [Finset.card_insert_of_notMem hx,hc]
  have hxX : x ∈ X := Finset.mem_insert_self _ _
  have hsub : Q ⊆ X := Finset.subset_insert _ _
  have hXY : Disjoint X Y := Finset.disjoint_sdiff
  have ⟨hY,hs⟩ := hm.complement_card hX
  let x' : X := ⟨x,hxX⟩
  let y' : X := ⟨y,hsub hyQ⟩
  let z' : X := ⟨z,hsub hzQ⟩
  have hbdx : (neighbors F Y x).card + 2 ≤ k := by
    have hS : ({y,z} : Finset F.Vertex) ⊆ X := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hh
      · exact hsub hyQ
      · exact Finset.mem_singleton.mp hh ▸ hsub hzQ
    have hAdj (u : F.Vertex) (hu : u ∈ ({y,z} : Finset F.Vertex)) : F.graph.Adj x u := by
      rcases Finset.mem_insert.mp hu with rfl | hh
      · exact hxy
      · exact (Finset.mem_singleton.mp hh).symm ▸ hxz
    simpa [hyz] using hm.degree_budget_of_neighbors x (hXY.mono_left hS) hAdj
  have hbdQ (v : F.Vertex) (hv : v ∈ Q) : (neighbors F Y v).card ≤ 2 := by
    have hd : Disjoint (Q.erase v) Y := hXY.mono_left ((Finset.erase_subset _ _).trans hsub)
    have h := hm.degree_budget_of_neighbors v hd
      (fun u hu => hQ v hv u (Finset.mem_of_mem_erase hu) (Finset.mem_erase.mp hu).1.symm)
    rw [Finset.card_erase_of_mem hv] at h
    omega
  have hbdQ' (v : F.Vertex) (hv : v ∈ Q) (hAdj : F.graph.Adj x v) :
      (neighbors F Y v).card ≤ 1 := by
    let U := insert x (Q.erase v)
    have hUX : U ⊆ X := Finset.insert_subset_insert _ (Finset.erase_subset _ _)
    have hUc : U.card = Q.card := by
      rw [Finset.card_insert_of_notMem (fun h => hx (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hv]
      have := Finset.card_pos.mpr ⟨v,hv⟩
      omega
    have hb := hm.degree_budget_of_neighbors v (hXY.mono_left hUX) (fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hAdj.symm
      · exact hQ v hv u (Finset.mem_of_mem_erase hu) (Finset.mem_erase.mp hu).1.symm)
    omega
  have hHall (g : (F.induced Y).graph.Coloring (Fin k))
      (hfull : (Finset.univ : Finset X).biUnion (fun u => availableColors g u.val) = Finset.univ) :
      ∀ U : Finset X, U.card ≤ (U.biUnion (fun v => availableColors g v.val)).card := by
    refine hall_of_attachment_lists hk hX _ x' y' z' (fun h => hyz (congrArg Subtype.val h))
      ?_ ?_ ?_ ?_ hfull
    · have := availableColors_card g x
      change 2 ≤ (availableColors g x).card
      omega
    · intro v hv
      have hvQ : v.val ∈ Q := (Finset.mem_insert.mp v.property).resolve_left
        (fun h => hv (Subtype.ext h))
      have hb := hbdQ v.val hvQ
      have ha := availableColors_card g v.val
      omega
    · have hb := hbdQ' y hyQ hxy
      have ha := availableColors_card g y
      change k ≤ (availableColors g y).card + 1
      omega
    · have hb := hbdQ' z hzQ hxz
      have ha := availableColors_card g z
      change k ≤ (availableColors g z).card + 1
      omega
  by_cases hy0 : (neighbors F Y y).card = 0
  · obtain ⟨g,hg⟩ := hm.color_induced hY (by omega : s-1 < s)
    exact hm.bad (hm.extend_rainbow hX g hg (hHall g (available_union_of_empty_neighbors g y' hy0)))
  have hys : (neighbors F Y y).card = 1 := by
    have := hbdQ' y hyQ hxy
    omega
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hys
  have hwN : w ∈ neighbors F Y y := hw.symm ▸ Finset.mem_singleton_self _
  let w' : Y := ⟨w,(Finset.mem_filter.mp hwN).1⟩
  have hwX : w ∉ X := (Finset.mem_sdiff.mp w'.property).2
  have hwy : F.graph.Adj w y := (Finset.mem_filter.mp hwN).2.symm
  have hfix (v : F.Vertex) (hv : v ∈ Q) (hn : ¬ F.graph.Adj v w)
      (D : Finset F.Vertex) (hD : D ⊆ X) (hAdj : ∀ u ∈ D, F.graph.Adj w u)
      (hcap : (neighbors F Y v).card ≤ D.card) : False := by
    let A := AddedStar.fromNeighbors v w' hn
    have hHub : (neighbors F Y A.hub).card + A.leaves.card ≤ k := by
      have hb := hm.degree_budget_of_neighbors w (hXY.mono_left hD) hAdj
      change (neighbors F Y w).card + (neighbors F Y v).card ≤ k
      omega
    obtain ⟨g,hg⟩ := A.color_of_exclusions hm hY (by omega : s-1 < s)
      (AddedStar.fromNeighbors_degree_bound hm hXY (hsub hv) w' hn hHub)
      (A.no_complete hm hk) (A.no_odd_biclique hm hk (hbdQ v hv))
    let f := A.restrict g
    exact hm.bad (hm.extend_rainbow hX f (fun c => (A.restrict_fiber g c).trans (hg c))
      (hHall f (available_union_of_port f y' ⟨v,hsub hv⟩ w' hw (A.hub_available g (Finset.Subset.refl _)))))
  by_cases hn : F.graph.Adj z w
  · obtain ⟨v,hv,hmiss⟩ : ∃ v ∈ Q, ¬ F.graph.Adj v w := by
      by_contra! h
      have hwQ : w ∉ Q := fun h => hwX (hsub h)
      have hc' : (insert w Q).card = k := by rw [Finset.card_insert_of_notMem hwQ,hc]
      exact hm.no_clique_of_palette_size hk (insert w Q) hc'
        (clique_insert_of_adjacent hQ (fun v hv => (h v hv).symm))
    apply hfix v hv hmiss {y,z}
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hsub hyQ
      · exact Finset.mem_singleton.mp hu ▸ hsub hzQ
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hwy
      · exact (Finset.mem_singleton.mp hu).symm ▸ hn.symm
    · simpa [hyz] using hbdQ v hv
  · apply hfix z hzQ hn {y} (Finset.singleton_subset_iff.mpr y'.property)
    · intro u hu
      exact (Finset.mem_singleton.mp hu).symm ▸ hwy
    · simpa using hbdQ' z hzQ hxz

end
end ChenLihWu.Certificate
