module

public import Certificate.DegreeBounds

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open SimpleGraph

private theorem saturated_biclique_iso {F : FiniteGraph} {k : ℕ} (hk : 0 < k)
    (hc : F.graph.Connected) (hd : ∀ v, (neighbors F Finset.univ v).card ≤ k)
    (f : Copy (completeBipartiteGraph (Fin k) (Fin k)) F.graph) :
    IsCompleteBipartiteGraph k F.graph := by
  classical
  let L : Finset F.Vertex := Finset.univ.image (fun i : Fin k => f (.inl i))
  let R : Finset F.Vertex := Finset.univ.image (fun i : Fin k => f (.inr i))
  have hL : L.card = k := by
    have hi : Function.Injective (fun i : Fin k => f (.inl i)) := f.injective.comp Sum.inl_injective
    change ((Finset.univ : Finset (Fin k)).image _).card = k
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]
  have hR : R.card = k := by
    have hi : Function.Injective (fun i : Fin k => f (.inr i)) := f.injective.comp Sum.inr_injective
    change ((Finset.univ : Finset (Fin k)).image _).card = k
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]
  have hdis : Disjoint L R := Finset.disjoint_left.mpr fun v hl hr => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hr
    have h : (Sum.inr j : Fin k ⊕ Fin k) = Sum.inl i := f.injective he
    cases h
  have hcross (u : F.Vertex) (hu : u ∈ L) (v : F.Vertex) (hv : v ∈ R) : F.graph.Adj u v := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact f.toHom.map_adj (by simp)
  have hLN (u : F.Vertex) (hu : u ∈ L) : neighbors F Finset.univ u = R :=
    (Finset.eq_of_subset_of_card_le (fun _ hv => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hcross u hu _ hv⟩) (by rw [hR]; exact hd u)).symm
  have hRN (v : F.Vertex) (hv : v ∈ R) : neighbors F Finset.univ v = L :=
    (Finset.eq_of_subset_of_card_le (fun _ hu => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(hcross _ hu v hv).symm⟩) (by rw [hL]; exact hd v)).symm
  have hstep (u : F.Vertex) (hu : u ∈ L ∪ R) (v : F.Vertex) (h : F.graph.Adj u v) : v ∈ L ∪ R := by
    have hv : v ∈ neighbors F Finset.univ u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    exact (Finset.mem_union.mp hu).elim (fun hl => Finset.mem_union_right _ (hLN u hl ▸ hv))
      (fun hr => Finset.mem_union_left _ (hRN u hr ▸ hv))
  let i : Fin k := ⟨0,hk⟩
  have hs : Function.Surjective f := by
    intro v
    have hpath := (reachable_iff_reflTransGen (G := F.graph) (f (.inl i)) v).mp (hc (f (.inl i)) v)
    have hi : f (.inl i) ∈ L ∪ R := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    have hv := (Directed.path_within F.graph.Adj hi hstep hpath).1
    rcases Finset.mem_union.mp hv with hl | hr
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hl
      exact ⟨.inl j,hj⟩
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hr
      exact ⟨.inr j,hj⟩
  have hLeft (i : Fin k) : f (.inl i) ∈ L := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hRight (i : Fin k) : f (.inr i) ∈ R := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  refine ⟨({ toEquiv := Equiv.ofBijective f ⟨f.injective,hs⟩,map_rel_iff' := ?_ } :
    completeBipartiteGraph (Fin k) (Fin k) ≃g F.graph).symm⟩
  intro u v
  change F.graph.Adj (f u) (f v) ↔ (completeBipartiteGraph (Fin k) (Fin k)).Adj u v
  refine ⟨fun ha => ?_,f.toHom.map_adj⟩
  have hn : f v ∈ neighbors F Finset.univ (f u) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
  rcases u with i | i <;> rcases v with j | j
  · exact (Finset.disjoint_left.mp hdis (hLeft j) (hLN _ (hLeft i) ▸ hn)).elim
  · simp
  · simp
  · exact (Finset.disjoint_left.mp hdis (hRN _ (hRight i) ▸ hn) (hRight j)).elim

/-- Each vertex of a balanced complete bipartite graph sees the opposite shore. -/
theorem completeBipartite_regular (p : ℕ) :
    (completeBipartiteGraph (Fin p) (Fin p)).IsRegularOfDegree p := by
  classical
  intro v
  rw [← card_neighborSet_eq_degree, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type]
  cases v <;> simp [mem_neighborSet]

/-- A connected graph contained in a disjoint union is contained in one summand. -/
theorem contained_in_one_summand {V X Y : Type} {G : SimpleGraph V}
    {A : SimpleGraph X} {B : SimpleGraph Y} (hG : G.Preconnected)
    (h : G ⊑ A ⊕g B) : G ⊑ A ∨ G ⊑ B := by
  obtain ⟨f⟩ := h
  have liftCopy {W : Type} {J : SimpleGraph W} (e : J ↪g A ⊕g B)
      (himage : ∀ v, ∃ w, e w = f v) : G ⊑ J := by
    choose g hg using himage
    refine ⟨⟨⟨g, fun {v w} hvw => e.map_adj_iff.mp ?_⟩, fun {v w} he => f.injective ?_⟩⟩
    · rw [hg, hg]
      exact f.toHom.map_adj hvw
    · exact (hg v).symm.trans ((congrArg e he).trans (hg w))
  by_cases hA : G ⊑ A
  · exact Or.inl hA
  right
  apply liftCopy Embedding.sumInr
  intro v
  cases hv : f v with
  | inr y => exact ⟨y, rfl⟩
  | inl x =>
    exfalso
    apply hA
    apply liftCopy Embedding.sumInl
    intro w
    cases hw : f w with
    | inl x' => exact ⟨x', rfl⟩
    | inr y =>
      exact (not_reachable_sum_inl_inr x y (hv ▸ hw ▸ (hG v w).map f.toHom)).elim

/-- A copy of an odd `K_(k,k)` is excluded by each admissibility constructor.
In a connected generator its shores exhaust all degrees and vertices. -/
theorem Admissible.no_odd_complete_bipartite_copy {F : FiniteGraph} {k : ℕ}
    (h : Admissible k F) (ho : Odd k) :
    ¬ completeBipartiteGraph (Fin k) (Fin k) ⊑ F.graph := by
  classical
  have hk : 0 < k := by obtain ⟨n,hn⟩ := ho; omega
  induction h with
  | connected F hc hd hK hB =>
    rintro ⟨f⟩
    exact hB ho (saturated_biclique_iso hk hc (Admissible.connected F hc hd hK hB).degree_bound f)
  | clique p hp =>
    rintro ⟨f⟩
    have hl := Fintype.card_le_of_injective (fun i : Fin k => f (.inl i))
      (f.injective.comp Sum.inl_injective)
    change Fintype.card (Fin k) ≤ Fintype.card (Fin p) at hl
    simp at hl
    omega
  | @sum F H _ _ ihF ihH =>
    intro hcopy
    let a : Fin k := ⟨0, hk⟩
    let K := completeBipartiteGraph (Fin k) (Fin k)
    have cross (i j : Fin k) : K.Reachable (.inl i) (.inr j) :=
      (show K.Adj (.inl i) (.inr j) from by simp [K]).reachable
    have reach : ∀ v, K.Reachable (.inl a) v
      | .inl i => (cross a a).trans (cross i a).symm
      | .inr j => cross a j
    exact (contained_in_one_summand (fun v w => (reach v).symm.trans (reach w)) hcopy).elim ihF ihH
  | @induced F _ X ih =>
    rintro ⟨f⟩
    exact ih ⟨(Copy.induce F.graph (X : Set F.Vertex)).comp f⟩

end
end ChenLihWu.Certificate
