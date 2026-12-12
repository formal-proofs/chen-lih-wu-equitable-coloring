module

public import Certificate.ExceptionPieces

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open SimpleGraph

variable {F : FiniteGraph} {d : ℕ}

def TriangleFreeBiclique (F : FiniteGraph) (d : ℕ) (Q : Finset F.Vertex) : Prop :=
  ∃ K : BicliqueOn F d Q, ∀ x ∈ K.left, ∀ y ∈ K.right, TriangleFreeEdge F x y

theorem TriangleFreeBiclique.card {Q : Finset F.Vertex} (h : TriangleFreeBiclique F d Q) :
    Q.card = 2*d := by
  obtain ⟨K,_⟩ := h
  have hc := Finset.card_union_of_disjoint K.disjoint
  rw [K.cover,K.left_card,K.right_card] at hc
  omega

theorem TriangleFreeBiclique.orient {Q : Finset F.Vertex} (h : TriangleFreeBiclique F d Q)
    {v : F.Vertex} (hv : v ∈ Q) :
    ∃ K : BicliqueOn F d Q, v ∈ K.left ∧
      ∀ x ∈ K.left, ∀ y ∈ K.right, TriangleFreeEdge F x y := by
  obtain ⟨K,hK⟩ := h
  have hv' : v ∈ K.left ∪ K.right := K.cover.symm ▸ hv
  rcases Finset.mem_union.mp hv' with hv' | hv'
  · exact ⟨K,hv',hK⟩
  · exact ⟨K.swap,hv',fun x hx y hy => (hK y hy x hx).symm⟩

namespace NeighborhoodSplit

variable {v : F.Vertex} (N : NeighborhoodSplit F d d v)

theorem right_eq_second (hd : 3 ≤ d) {Q : Finset F.Vertex} (K : BicliqueOn F d Q)
    (hv : v ∈ K.left) (hT : ∀ x ∈ K.left, ∀ y ∈ K.right, TriangleFreeEdge F x y) :
    K.right = N.second :=
  Finset.eq_of_subset_of_card_le
    (fun w hw => N.triangleFree_subset_second (by omega) (hT v hv w hw))
    (by rw [K.right_card,N.second_card])

theorem no_biclique_of_second_clique (hd : 3 ≤ d) {Q : Finset F.Vertex}
    (hcl : Clique F N.second) (hQ : TriangleFreeBiclique F d Q) (hv : v ∈ Q) : False := by
  obtain ⟨K,hv,hK⟩ := hQ.orient hv
  have hcard : 0 < K.right.card := by rw [K.right_card]; omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp hcard
  have hw' : w ∈ N.second := N.right_eq_second hd K hv hK ▸ hw
  exact TriangleFreeEdge.not_mem_clique (hK v hv w hw) (by rw [N.second_card]; omega) hcl
    (fun _ => N.second_adj) hw'

end NeighborhoodSplit

/-- The clique and bipartite pieces of a component with equal neighborhood
sizes. Each vertex is incident to two pieces and adjacent vertices share one. -/
structure CliqueBicliquePieces (F : FiniteGraph) (d : ℕ) (C : Finset F.Vertex) where
  pieces : Finset (Finset F.Vertex)
  sub : ∀ Q ∈ pieces, Q ⊆ C
  sizes : ∀ Q ∈ pieces, Q.card = d+1 ∨ Q.card = 2*d
  two : ∀ v ∈ C, ∃ Q ∈ pieces, ∃ R ∈ pieces, Q ≠ R ∧
    ∀ U ∈ pieces, v ∈ U ↔ U = Q ∨ U = R
  intersect : ∀ Q ∈ pieces, ∀ R ∈ pieces, Q ≠ R →
    ∀ x ∈ Q, x ∈ R → ∀ y ∈ Q, y ∈ R → x = y
  share : ∀ x ∈ C, ∀ y ∈ C, F.graph.Adj x y → ∃ Q ∈ pieces, x ∈ Q ∧ y ∈ Q
  low : ∀ Q ∈ pieces, ∀ R ∈ pieces, Q ≠ R → (Q ∩ R).Nonempty → Q.card = d+1 ∨ R.card = d+1

namespace CliqueBicliquePieces

theorem exists_of_splits {C : Finset F.Vertex} (hd : 3 ≤ d)
    (hC : ∀ v ∈ C, ∀ w, F.graph.Adj v w → w ∈ C)
    (hN : ∀ v ∈ C, Nonempty (NeighborhoodSplit F d d v)) :
    Nonempty (CliqueBicliquePieces F d C) := by
  classical
  let S := C.powerset.filter (fun Q =>
    (Q.card = d+1 ∧ MaximalCliqueOn F Q) ∨ TriangleFreeBiclique F d Q)
  have hS {Q : Finset F.Vertex} : Q ∈ S ↔ Q ⊆ C ∧
      ((Q.card = d+1 ∧ MaximalCliqueOn F Q) ∨ TriangleFreeBiclique F d Q) := by simp [S]
  have hfirst {v : F.Vertex} (hv : v ∈ C) (N : NeighborhoodSplit F d d v) :
      insert v N.first ∈ S := hS.mpr
    ⟨fun w hw => (Finset.mem_insert.mp hw).elim (fun h => h.symm ▸ hv)
      (fun h => hC v hv w (N.first_adj h)),
      Or.inl ⟨N.card_first_insert,N.first_maximal (by omega)⟩⟩
  have hsecond {v : F.Vertex} (hv : v ∈ C) (N : NeighborhoodSplit F d d v) (hcl : Clique F N.second) :
      insert v N.second ∈ S := hS.mpr
    ⟨fun w hw => (Finset.mem_insert.mp hw).elim (fun h => h.symm ▸ hv)
      (fun h => hC v hv w (N.second_adj h)),
      Or.inl ⟨N.card_second_insert,N.second_maximal (by omega) hcl⟩⟩
  have hbi {v : F.Vertex} (hv : v ∈ C) {Q : Finset F.Vertex} (K : BicliqueOn F d Q)
      (hT : ∀ x ∈ K.left, ∀ y ∈ K.right, TriangleFreeEdge F x y) (hx : v ∈ K.left) : Q ∈ S := by
    refine hS.mpr ⟨?_,Or.inr ⟨K,hT⟩⟩
    intro w hw
    have hw' : w ∈ K.left ∪ K.right := K.cover.symm ▸ hw
    rcases Finset.mem_union.mp hw' with h | h
    · obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < K.right.card by rw [K.right_card]; omega)
      exact hC u (hC v hv u (K.cross v hx u hu)) w (K.cross w h u hu).symm
    · exact hC v hv w (K.cross v hx w h)
  have huniq {Q R : Finset F.Vertex} (hQ : Q ∈ S) (hR : R ∈ S)
      (hQ' : TriangleFreeBiclique F d Q) (hR' : TriangleFreeBiclique F d R)
      {v : F.Vertex} (hvQ : v ∈ Q) (hvR : v ∈ R) : Q = R := by
    obtain ⟨N⟩ := hN v ((hS.mp hQ).1 hvQ)
    obtain ⟨K,hvK,hK⟩ := hQ'.orient hvQ
    obtain ⟨J,hvJ,hJ⟩ := hR'.orient hvR
    have hright := (N.right_eq_second hd K hvK hK).trans (N.right_eq_second hd J hvJ hJ).symm
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < K.right.card by rw [K.right_card]; omega)
    obtain ⟨W⟩ := hN w ((hS.mp hQ).1 (K.right_sub hw))
    have hleft := (W.right_eq_second hd K.swap hw (fun x hx y hy => (hK y hy x hx).symm)).trans
      (W.right_eq_second hd J.swap (show w ∈ J.right from hright ▸ hw) (fun x hx y hy => (hJ y hy x hx).symm)).symm
    change K.left = J.left at hleft
    exact K.cover.symm.trans ((congrArg₂ (· ∪ ·) hleft hright).trans J.cover)
  have hmix {Q R : Finset F.Vertex} (hQ : Q.card = d+1) (hcl : Clique F Q)
      (hR : TriangleFreeBiclique F d R) {x y : F.Vertex} (hxQ : x ∈ Q) (hyQ : y ∈ Q)
      (hxR : x ∈ R) (hyR : y ∈ R) : x = y := by
    by_contra hne
    have hxy := hcl x hxQ y hyQ hne
    obtain ⟨K,hxK,hK⟩ := hR.orient hxR
    have hys : y ∈ K.left ∪ K.right := K.cover.symm ▸ hyR
    have hyK := (Finset.mem_union.mp hys).resolve_left (fun h => K.left_independent x hxK y h hxy)
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < ((Q.erase x).erase y).card by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne,hyQ⟩),Finset.card_erase_of_mem hxQ,hQ]
      omega)
    obtain ⟨hzy,hz⟩ := Finset.mem_erase.mp hz
    obtain ⟨hzx,hzQ⟩ := Finset.mem_erase.mp hz
    exact (hK x hxK y hyK).2 z (hcl x hxQ z hzQ hzx.symm) (hcl y hyQ z hzQ hzy.symm)
  refine ⟨⟨S,fun _ h => (hS.mp h).1,fun Q h => (hS.mp h).2.imp And.left TriangleFreeBiclique.card,
    ?_,?_,?_,?_⟩⟩
  · intro v hv
    obtain ⟨N⟩ := hN v hv
    refine ⟨insert v N.first,hfirst hv N,?_⟩
    rcases N.other with hcl | ⟨R,K,hvK,hEq,hK,_⟩
    · refine ⟨insert v N.second,hsecond hv N hcl,?_,?_⟩
      · intro h
        obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < N.first.card by rw [N.first_card]; omega)
        have hw' : w ∈ insert v N.second := h ▸ Finset.mem_insert_of_mem hw
        exact Finset.disjoint_left.mp N.disjoint hw
          ((Finset.mem_insert.mp hw').resolve_left (fun h => N.not_mem_first (h ▸ hw)))
      · intro Q hQ
        constructor
        · intro hvQ
          rcases (hS.mp hQ).2 with ⟨hc,hm⟩ | hbi
          · exact (N.large_clique_cases hm hvQ (by omega)).imp id And.left
          · exact (N.no_biclique_of_second_clique hd hcl hbi hvQ).elim
        · rintro (rfl | rfl) <;> exact Finset.mem_insert_self _ _
    · have hR := hbi hv K hK hvK
      refine ⟨R,hR,?_,?_⟩
      · intro h
        have hc := (show TriangleFreeBiclique F d R from ⟨K,hK⟩).card
        have hc' := N.card_first_insert
        rw [h] at hc'
        omega
      · intro Q hQ
        constructor
        · intro hvQ
          rcases (hS.mp hQ).2 with ⟨hc,hm⟩ | hQbi
          · rcases N.large_clique_cases hm hvQ (by omega) with he | ⟨_,hcl⟩
            · exact Or.inl he
            · exact (N.no_biclique_of_second_clique hd hcl ⟨K,hK⟩ (K.left_sub hvK)).elim
          · exact Or.inr (huniq hQ hR hQbi ⟨K,hK⟩ hvQ (K.left_sub hvK))
        · rintro (rfl | rfl)
          · exact Finset.mem_insert_self _ _
          · exact K.left_sub hvK
  · intro Q hQ R hR hne x hxQ hxR y hyQ hyR
    rcases (hS.mp hQ).2 with ⟨hcQ,hmQ⟩ | hbQ <;>
      rcases (hS.mp hR).2 with ⟨hcR,hmR⟩ | hbR
    · obtain ⟨N⟩ := hN x ((hS.mp hQ).1 hxQ)
      by_contra hxy
      -- The second common vertex determines which side of the split contains both cliques.
      have side {D : Finset F.Vertex} (hm : MaximalCliqueOn F D) (hdD : D.card = d+1)
          (hx : x ∈ D) (hy : y ∈ D) :
          D = if y ∈ N.first then insert x N.first else insert x N.second := by
        rcases N.large_clique_cases hm hx (by omega) with rfl | ⟨rfl, _⟩
        · exact (ite_eq_left ((Finset.mem_insert.mp hy).resolve_left (Ne.symm hxy))).symm
        · have hy₂ := (Finset.mem_insert.mp hy).resolve_left (Ne.symm hxy)
          exact (ite_eq_right (Finset.disjoint_right.mp N.disjoint hy₂ : y ∉ N.first)).symm
      exact hne ((side hmQ hcQ hxQ hyQ).trans (side hmR hcR hxR hyR).symm)
    · exact hmix hcQ hmQ.1 hbR hxQ hyQ hxR hyR
    · exact hmix hcR hmR.1 hbQ hxR hyR hxQ hyQ
    · exact (hne (huniq hQ hR hbQ hbR hxQ hxR)).elim
  · intro v hv w hw had
    obtain ⟨N⟩ := hN v hv
    rcases Finset.mem_union.mp (N.mem_union_of_adj had) with h | h
    · exact ⟨_,hfirst hv N,Finset.mem_insert_self _ _,Finset.mem_insert_of_mem h⟩
    · rcases N.other with hc | ⟨Q,K,hvK,he,hK,_⟩
      · exact ⟨_,hsecond hv N hc,Finset.mem_insert_self _ _,Finset.mem_insert_of_mem h⟩
      · exact ⟨Q,hbi hv K hK hvK,K.left_sub hvK,K.right_sub (he ▸ h)⟩
  · intro Q hQ R hR hne h
    rcases (hS.mp hQ).2 with ⟨hc,_⟩ | hbQ
    · exact Or.inl hc
    rcases (hS.mp hR).2 with ⟨hc,_⟩ | hbR
    · exact Or.inr hc
    obtain ⟨v,hv⟩ := h
    obtain ⟨hvQ,hvR⟩ := Finset.mem_inter.mp hv
    exact (hne (huniq hQ hR hbQ hbR hvQ hvR)).elim

end CliqueBicliquePieces
end
end ChenLihWu.Certificate
