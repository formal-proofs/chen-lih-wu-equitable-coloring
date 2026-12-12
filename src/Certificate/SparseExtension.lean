module

public import Certificate.MatchingHall

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

open scoped BigOperators

/-- Fewer than `m` forbidden pairs leave a bijection between two sets of
size `m`. This is the finite Hall argument of Lemma 1.7. -/
private theorem avoids_few_pairs {α β : Type} [Fintype α]
    (P : Finset β) (bad : α → Finset β) (hcard : Fintype.card α = P.card)
    (hbad : (∑ x, (bad x).card) < P.card) :
    ∃ e : α ≃ {i // i ∈ P}, ∀ x, (e x).val ∉ bad x := by
  classical
  have hHall (X : Finset α) : X.card ≤ (X.biUnion fun x => P \ bad x).card := by
    by_contra! h
    let M := X.biUnion fun x => P \ bad x
    have hM : M ⊆ P := fun _ hi => by
      obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_sdiff.mp hx).1
    have hmiss (x : α) (hx : x ∈ X) : P \ M ⊆ bad x := by
      intro i hi
      obtain ⟨hiP,hiM⟩ := Finset.mem_sdiff.mp hi
      by_contra hn
      exact hiM (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_sdiff.mpr ⟨hiP,hn⟩⟩)
    have hmul : X.card * (P.card - M.card) ≤ ∑ x, (bad x).card := by
      calc
        X.card * (P.card - M.card) = ∑ _x ∈ X, (P \ M).card := by rw [Finset.card_sdiff_of_subset hM]; simp
        _ ≤ ∑ x ∈ X, (bad x).card := Finset.sum_le_sum fun x hx => Finset.card_le_card (hmiss x hx)
        _ ≤ ∑ x, (bad x).card := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
    have hX : X.card ≤ P.card := hcard ▸ (Finset.card_le_univ X)
    have hlt : M.card < X.card := h
    have hLo : P.card ≤ X.card * (P.card - M.card) := by
      calc
        P.card ≤ X.card + (P.card - X.card) := by omega
        _ ≤ X.card + X.card * (P.card - X.card) := by
          have hXpos : 1 ≤ X.card := by omega
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hXpos) _
        _ = X.card * (P.card - X.card + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        _ ≤ X.card * (P.card - M.card) := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨f,hf,hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun x : α => P \ bad x)).mp hHall
  let g (x : α) : {i // i ∈ P} := ⟨f x,(Finset.mem_sdiff.mp (hmem x)).1⟩
  have hinj : Function.Injective g := fun _ _ h => hf (congrArg Subtype.val h)
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).2 ⟨hinj,by simpa using hcard⟩
  exact ⟨Equiv.ofBijective g hbij,fun x => (Finset.mem_sdiff.mp (hmem x)).2⟩

private theorem induced_color_count {F : FiniteGraph} {X : Finset F.Vertex} {b : ℕ}
    (f : F.Vertex → Fin b) (r : (F.induced X).graph.Coloring (Fin b))
    (hr : ∀ x, r x = f x.val) (i : Fin b) :
    colorClassSize r i = (X.filter fun v => f v = i).card := by
  classical
  rw [colorClassSize, ← Nat.card_eq_fintype_card, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun x => ⟨x.val.val,Finset.mem_filter.mpr ⟨x.val.property,(hr x.val).symm.trans x.property⟩⟩
      invFun := fun x => ⟨⟨x.val,(Finset.mem_filter.mp x.property).1⟩,
        (hr _).trans (Finset.mem_filter.mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Color one vertex and one almost-full clique with every color once.
The outside neighbors of the vertex and the outside edges of the clique
give the two separate bounds on forbidden colors. -/
theorem extend_equitable_over_clique {F : FiniteGraph} {b : ℕ}
    (R K : Finset F.Vertex) (v : F.Vertex)
    (hdis : Disjoint R (insert v K)) (hvK : v ∉ K)
    (hcard : K.card + 1 = b)
    (hv : (neighbors F R v).card < b)
    (hK : (∑ x ∈ K, (neighbors F R x).card) < K.card)
    (hR : (F.induced R).Equitable b) : (F.induced (R ∪ insert v K)).Equitable b := by
  classical
  obtain ⟨r,hr⟩ := hR
  have hb : 0 < b := by omega
  let f (x : F.Vertex) : Fin b := if hx : x ∈ R then r ⟨x,hx⟩ else ⟨0,hb⟩
  have hfr (x : {x // x ∈ R}) : r x = f x.val := by simp [f,x.property]
  let banned (x : F.Vertex) := (neighbors F R x).image f
  have hban (x : F.Vertex) : (banned x).card ≤ (neighbors F R x).card := Finset.card_image_le
  obtain ⟨i,hi⟩ : ∃ i : Fin b, i ∉ banned v := by
    by_contra! ha
    have hle := Finset.card_le_card (show Finset.univ ⊆ banned v from fun x _ => ha x)
    simp only [Finset.card_univ,Fintype.card_fin] at hle
    have hh := hban v
    omega
  let P := (Finset.univ : Finset (Fin b)).erase i
  have hP : P.card = K.card := by
    simp only [P,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨e,he⟩ := avoids_few_pairs P (fun x : {x // x ∈ K} => banned x.val)
    (by rw [Fintype.card_coe,hP])
    (by
      rw [hP,Finset.sum_coe_sort K (fun x => (banned x).card)]
      exact lt_of_le_of_lt (Finset.sum_le_sum fun x _ => hban x) hK)
  let g (x : F.Vertex) : Fin b := if hx : x ∈ K then (e ⟨x,hx⟩).val else i
  have hg (x : F.Vertex) (hx : x ∈ K) : g x = (e ⟨x,hx⟩).val := by simp [g,hx]
  have hginj : Set.InjOn g (↑(insert v K) : Set F.Vertex) := by
    intro x hx y hy h
    rcases Finset.mem_insert.mp hx with hxv | hxK
    · subst x
      rcases Finset.mem_insert.mp hy with hyv | hyK
      · exact hyv.symm
      · have hni := (Finset.mem_erase.mp (e ⟨y,hyK⟩).property).1
        exact (hni (by simpa [g,hvK,hyK] using h.symm)).elim
    · rcases Finset.mem_insert.mp hy with hyv | hyK
      · subst y
        have hni := (Finset.mem_erase.mp (e ⟨x,hxK⟩).property).1
        exact (hni (by simpa [g,hvK,hxK] using h)).elim
      · exact congrArg Subtype.val (e.injective (Subtype.ext ((hg x hxK).symm.trans (h.trans (hg y hyK)))))
  have hgsurj (j : Fin b) : ∃ x ∈ insert v K, g x = j := by
    by_cases hj : j = i
    · exact ⟨v,Finset.mem_insert_self _ _,by simp [g,hvK,hj]⟩
    · obtain ⟨x,hx⟩ := e.surjective ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩⟩
      exact ⟨x.val,Finset.mem_insert_of_mem x.property,
        (hg x.val x.property).trans (congrArg Subtype.val hx)⟩
  have hgm (x : F.Vertex) (hx : x ∈ insert v K) : g x ∉ banned x := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simpa [g,hvK] using hi
    · rw [hg x hx]
      exact he ⟨x,hx⟩
  let q (x : F.Vertex) := if x ∈ R then f x else g x
  let l : (F.induced (R ∪ insert v K)).graph.Coloring (Fin b) :=
    SimpleGraph.Coloring.mk (fun x => q x.val) (by
      intro x y ha h
      change F.graph.Adj x.val y.val at ha
      change q x.val = q y.val at h
      by_cases hx : x.val ∈ R <;> by_cases hy : y.val ∈ R
      · apply r.valid (v := ⟨x.val,hx⟩) (w := ⟨y.val,hy⟩) ha
        simpa [q,f,hx,hy] using h
      · apply hgm y.val ((Finset.mem_union.mp y.property).resolve_left hy)
        exact Finset.mem_image.mpr ⟨x.val,Finset.mem_filter.mpr ⟨hx,ha.symm⟩,by simpa [q,hx,hy] using h⟩
      · apply hgm x.val ((Finset.mem_union.mp x.property).resolve_left hx)
        exact Finset.mem_image.mpr ⟨y.val,Finset.mem_filter.mpr ⟨hy,ha⟩,by simpa [q,hx,hy] using h.symm⟩
      · apply ha.ne
        apply hginj ((Finset.mem_union.mp x.property).resolve_left hx)
          ((Finset.mem_union.mp y.property).resolve_left hy)
        simpa [q,hx,hy] using h)
  have hsize (j : Fin b) : colorClassSize l j = colorClassSize r j + 1 := by
    rw [induced_color_count q l (fun _ => rfl),induced_color_count f r hfr]
    rw [Finset.filter_union,Finset.card_union_of_disjoint
      (hdis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hf : R.filter (fun x => q x = j) = R.filter (fun x => f x = j) := by
      ext x
      simp only [Finset.mem_filter]
      exact and_congr_right fun hx => by simp [q,hx]
    obtain ⟨x,hx,hxj⟩ := hgsurj j
    have hg' : (insert v K).filter (fun x => q x = j) = {x} := by
      ext y
      rw [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨hy,hyj⟩
        have hyn : y ∉ R := fun hr => Finset.disjoint_left.mp hdis hr hy
        exact hginj hy hx ((by simpa [q,hyn] using hyj : g y = j).trans hxj.symm)
      · rintro rfl
        have hxn : y ∉ R := fun hr => Finset.disjoint_left.mp hdis hr hx
        exact ⟨hx,by simpa [q,hxn] using hxj⟩
    rw [hf,hg',Finset.card_singleton]
  refine ⟨l,fun j j' => ?_⟩
  have hh := hr j j'
  rw [hsize j,hsize j']
  omega

end
end ChenLihWu.Certificate
