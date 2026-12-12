module

public import Certificate.CountTwoColors
public import Certificate.ExchangeNeighborhood
public import Certificate.CliqueAttachment

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

variable {F : FiniteGraph} {k s : ℕ}

def Almost.SparseTwo (φ : Almost F k s) : Prop :=
  φ.b = 2 → ∀ x ∈ φ.B, ∀ y ∈ φ.B, (neighbors F φ.B x).card = 2 →
    (neighbors F φ.B y).card = 2 → ¬ F.graph.Adj x y

theorem State.SamePartition.sparseTwo {S T : State F k s} (h : S.SamePartition T)
    (hp : S.φ.SparseTwo) : T.φ.SparseTwo := by
  unfold Almost.SparseTwo at hp ⊢
  rw [h.b_eq,h.B_eq]
  exact hp

private theorem disjoint_large_cliques (hm : Minimal k s F) (hk : 5 ≤ k)
    {Q R : Finset F.Vertex} (hQ : Clique F Q) (hR : Clique F R)
    (hQc : Q.card + 1 = k) (hRc : R.card + 1 = k) (hne : Q ≠ R) :
    Disjoint Q R := by
  classical
  have hn : ¬ Q ⊆ R := fun h => hne (Finset.eq_of_subset_of_card_le h (by omega))
  obtain ⟨v,hv,hvR⟩ := Finset.not_subset.mp hn
  have hsub : Q ∩ R ⊆ neighbors F R v := by
    intro x hx
    obtain ⟨hxQ,hxR⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_filter.mpr ⟨hxR,hQ _ hv _ hxQ (fun he => hvR (he.symm ▸ hxR))⟩
  have hI := (Finset.card_le_card hsub).trans (hm.clique_attachment (by omega) R hR hRc v hvR)
  apply Finset.disjoint_left.mpr
  intro x hxQ hxR
  have hxI : x ∈ Q ∩ R := Finset.mem_inter.mpr ⟨hxQ,hxR⟩
  have hd : Disjoint (Q.erase x) (R.erase x) := by
    apply Finset.disjoint_left.mpr
    intro y hyQ hyR
    have hyI : y ∈ Q ∩ R := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hyQ,Finset.mem_of_mem_erase hyR⟩
    exact (Finset.mem_erase.mp hyQ).1 (Finset.card_le_one.mp hI y hyI x hxI)
  have h := hm.degree_budget_of_neighbors x hd
    (fun y hy => hQ x hxQ y (Finset.mem_of_mem_erase hy) (Finset.mem_erase.mp hy).1.symm)
  have hR' : neighbors F (R.erase x) x = R.erase x := by
    apply Finset.Subset.antisymm (Finset.filter_subset _ _)
    exact fun y hy => Finset.mem_filter.mpr ⟨hy,hR x hxR y (Finset.mem_of_mem_erase hy)
      (Finset.mem_erase.mp hy).1.symm⟩
  rw [hR',Finset.card_erase_of_mem hxQ,Finset.card_erase_of_mem hxR] at h
  omega

private def CoversAttachment (φ : Almost F k s) (I : Finset F.Vertex) : Prop :=
  ∀ Q : Finset F.Vertex, Clique F Q → Q.card + 1 = k → (Q ∩ φ.B).card = 1 →
    (Q ∩ I).Nonempty

private theorem covers_initial (φ : Almost F k s) (hb : φ.b = 2) :
    CoversAttachment φ (φ.cls φ.small) := by
  classical
  intro Q hQ hQc hQB
  let A := φ.accessible
  let R := Q \ φ.B
  have hRA (x : R) : x.val ∈ φ.A := by
    have h := (Finset.mem_sdiff.mp x.property).2
    simpa [Almost.B] using h
  have colorExists (x : R) : ∃ c ∈ A, φ.color x.val = some c :=
    (Finset.mem_filter.mp (hRA x)).2
  let f (x : R) : A := ⟨(colorExists x).choose,(colorExists x).choose_spec.1⟩
  have hfx (x : R) : φ.color x.val = some (f x).val := (colorExists x).choose_spec.2
  have hinj : Function.Injective f := by
    intro x y he
    by_contra hne
    have he' : x.val ≠ y.val := fun e => hne (Subtype.ext e)
    have ha := hQ _ (Finset.mem_sdiff.mp x.property).1 _ (Finset.mem_sdiff.mp y.property).1 he'
    exact φ.proper x.val y.val (f x).val ha (hfx x) ((congrArg Subtype.val he).symm ▸ hfx y)
  have hR : R.card + 1 = Q.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : Q ∩ φ.B ⊆ Q)
    rw [show Q \ (Q ∩ φ.B) = R by ext v; simp [R],hQB] at h
    exact h
  have hc : Fintype.card R = Fintype.card A := by
    rw [Fintype.card_coe,Fintype.card_coe]
    change R.card = φ.a
    have hsum := φ.a_add_b
    omega
  obtain ⟨x,hx⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,hc⟩).2
    ⟨φ.small,φ.small_accessible⟩
  have hcol := hfx x
  rw [hx] at hcol
  exact ⟨x.val,Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp x.property).1,
    by simpa [Almost.cls,fiber] using hcol⟩⟩

private theorem twoColorable_at_vacancy (φ : Almost F k s) (hb : φ.b = 2) :
    TwoColorableOn F (φ.B.erase φ.uncolored) := by
  classical
  let A := Finset.univ \ φ.accessible
  let B := φ.B.erase φ.uncolored
  have hA : Fintype.card A = Fintype.card (Fin 2) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    change (Finset.univ \ φ.accessible).card = 2
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    exact hb
  let e : A ≃ Fin 2 := Fintype.equivOfCardEq hA
  have hcol (v : F.Vertex) (hv : v ∈ B) : ∃ c ∈ A, φ.color v = some c := by
    have hv' := Finset.mem_erase.mp hv
    have hs : v ∉ φ.A := (Finset.mem_sdiff.mp hv'.2).2
    rcases hc : φ.color v with _ | c
    · exact (hv'.1 ((φ.uncolored_iff v).mp hc)).elim
    · exact ⟨c,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h =>
        hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,h,hc⟩)⟩,rfl⟩
  let f (v : F.Vertex) : Fin 2 :=
    if h : v ∈ B then e ⟨(hcol v h).choose,(hcol v h).choose_spec.1⟩ else 0
  refine ⟨f,fun _ _ => Finset.mem_univ _,?_⟩
  intro x hx y hy ha he
  change x ∈ B at hx
  change y ∈ B at hy
  have h' : e ⟨(hcol x hx).choose,(hcol x hx).choose_spec.1⟩ =
      e ⟨(hcol y hy).choose,(hcol y hy).choose_spec.1⟩ := by
    simpa only [f,dite_eq_left hx,dite_eq_left hy] using he
  have h : (hcol x hx).choose = (hcol y hy).choose :=
    congrArg Subtype.val (e.injective h')
  exact φ.proper x y (hcol x hx).choose ha (hcol x hx).choose_spec.2
    (by rw [h]; exact (hcol y hy).choose_spec.2)

/-- In a non-bipartite graph of maximum degree two, a vertex whose deletion
allows a two-coloring has two neighbors of different colors. Deleting either
neighbor instead also allows a two-coloring. -/
private theorem twoColorable_move {B : Finset F.Vertex} (hd : ∀ x ∈ B, (neighbors F B x).card ≤ 2)
    (hn : ¬ TwoColorableOn F B) {y : F.Vertex} (hy : y ∈ B) (hg : TwoColorableOn F (B.erase y)) :
    (neighbors F B y).card = 2 ∧
      ∀ x ∈ neighbors F B y, TwoColorableOn F (B.erase x) := by
  classical
  obtain ⟨f,hf⟩ := hg
  have hfull : (neighbors F B y).image f = Finset.univ := by
    by_contra hf'
    obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hf'⟩))
    let g := Function.update f y c
    apply hn
    refine ⟨g,fun _ _ => Finset.mem_univ _,?_⟩
    intro u hu v hv ha
    by_cases he : u = y
    · subst u
      rw [show g y = c from Function.update_self ..,
        show g v = f v from Function.update_of_ne ha.ne.symm ..]
      exact fun h => hc (Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,ha⟩,h.symm⟩)
    by_cases he' : v = y
    · subst v
      rw [show g y = c from Function.update_self ..,show g u = f u from Function.update_of_ne he ..]
      exact fun h => hc (Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,ha.symm⟩,h⟩)
    · rw [show g u = f u from Function.update_of_ne he ..,show g v = f v from Function.update_of_ne he' ..]
      exact hf.2 u (Finset.mem_erase.mpr ⟨he,hu⟩) v (Finset.mem_erase.mpr ⟨he',hv⟩) ha
  have hcount : (neighbors F B y).card = 2 := by
    apply Nat.le_antisymm (hd y hy)
    have h := Finset.card_image_le (s := neighbors F B y) (f := f)
    simpa only [hfull,Finset.card_univ,Fintype.card_fin] using h
  have hinj : Set.InjOn f (neighbors F B y : Set F.Vertex) := by
    apply Finset.card_image_iff.mp
    rw [hfull,Finset.card_univ,Fintype.card_fin,hcount]
  refine ⟨hcount,fun x hx => ?_⟩
  let g := Function.update f y (f x)
  refine ⟨g,fun _ _ => Finset.mem_univ _,?_⟩
  intro u hu v hv ha
  obtain ⟨hun,huB⟩ := Finset.mem_erase.mp hu
  obtain ⟨hvn,hvB⟩ := Finset.mem_erase.mp hv
  by_cases he : u = y
  · subst u
    rw [show g y = f x from Function.update_self ..,
      show g v = f v from Function.update_of_ne ha.ne.symm ..]
    exact fun h => hvn (hinj hx (Finset.mem_filter.mpr ⟨hvB,ha⟩) h).symm
  by_cases he' : v = y
  · subst v
    rw [show g y = f x from Function.update_self ..,show g u = f u from Function.update_of_ne he ..]
    exact fun h => hun (hinj (Finset.mem_filter.mpr ⟨huB,ha.symm⟩) hx h)
  · rw [show g u = f u from Function.update_of_ne he ..,show g v = f v from Function.update_of_ne he' ..]
    exact hf.2 u (Finset.mem_erase.mpr ⟨he,huB⟩) v (Finset.mem_erase.mpr ⟨he',hvB⟩) ha

set_option maxHeartbeats 1600000 in
/-- Choose an extremal almost coloring with the short-path and extension
properties when two colors are reserved for the residual side. -/
theorem Almost.choose_sparse_two (hm : Minimal k s F) (base : Almost F k s)
    (hext : base.Extremal) (hage : 3 ≤ base.a) (hb : base.b = 2) :
    ∃ φ : Almost F k s, φ.Extremal ∧ 3 ≤ φ.a ∧ φ.b = 2 ∧ φ.GoodPartition ∧ φ.SparseTwo := by
  classical
  let I := base.cls base.small
  have hI : Independent F I := base.cls_independent _
  let choices := (Finset.range (I.card+1)).filter (fun m =>
    ∃ φ : Almost F k s, φ.Extremal ∧ φ.a = base.a ∧ CoversAttachment φ I ∧ (φ.B ∩ I).card = m)
  have hmem (φ : Almost F k s) (hφ : φ.Extremal) (ha : φ.a = base.a)
      (hCover : CoversAttachment φ I) : (φ.B ∩ I).card ∈ choices :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right)),φ,hφ,ha,hCover,rfl⟩
  have hne : choices.Nonempty := ⟨_,hmem base hext rfl (covers_initial base hb)⟩
  obtain ⟨m,hmM,hmax⟩ := choices.exists_max_image id hne
  obtain ⟨φ,hφ,ha,hcover,hscore⟩ := (Finset.mem_filter.mp hmM).2
  have hbφ : φ.b = 2 := by
    have h := φ.a_add_b
    have h' := base.a_add_b
    omega
  have haφ : 3 ≤ φ.a := ha.symm ▸ hage
  have hk : 5 ≤ k := by have := φ.a_add_b; omega
  have hd (x : F.Vertex) (hx : x ∈ φ.B) : (neighbors F φ.B x).card ≤ 2 := by
    rw [← hbφ]
    exact φ.residual_degree hm x hx
  have absorbed (y : F.Vertex) (hy : y ∈ φ.B) (hyD : (neighbors F φ.B y).card = 2)
      (hgood : TwoColorableOn F (φ.B.erase y)) : y ∈ I := by
    by_contra hnot
    have hg : (F.induced (φ.B.erase y)).Equitable φ.b := by
      rw [hbφ]
      exact equitable_two_of_colorable hgood (fun v hv => (count_neighbors_mono
        (Finset.erase_subset _ _) v).trans (hd v (Finset.mem_of_mem_erase hv)))
    have hfull : (neighbors F φ.B y).card = φ.b := hyD.trans hbφ.symm
    have hdeg := φ.saturated_accessible_card hm y hy hfull
    obtain ⟨hcl,_⟩ := State.accessible_neighbor_component_of_good hm φ hφ haφ y hy hdeg hg
    let Q := insert y (neighbors F φ.A y)
    have hyA : y ∉ φ.A := (Finset.mem_sdiff.mp hy).2
    have hyN : y ∉ neighbors F φ.A y := fun hh => hyA (Finset.mem_filter.mp hh).1
    have hQ := clique_insert_of_adjacent hcl (fun z hz => (Finset.mem_filter.mp hz).2)
    have hQc : Q.card + 1 = k := by
      change (insert y (neighbors F φ.A y)).card + 1 = k
      rw [Finset.card_insert_of_notMem hyN,hdeg]
      have := φ.a_add_b
      omega
    have hQb : Q ∩ φ.B = {y} := by
      ext v
      simp only [Q,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      exact ⟨fun ⟨h,hb⟩ => h.resolve_right
        (fun hn => (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mp hn).1),fun h => ⟨Or.inl h,h.symm ▸ hy⟩⟩
    obtain ⟨x,hx⟩ := hcover Q hQ hQc (by rw [hQb]; simp)
    obtain ⟨hxQ,hxI⟩ := Finset.mem_inter.mp hx
    have hxN := (Finset.mem_insert.mp hxQ).resolve_left (fun h => hnot (h ▸ hxI))
    have hxO : x ∉ φ.B := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mp hxN).1
    obtain ⟨ψ,hψ,hlabels,hB,_⟩ := State.saturated_exchange_of_good hm φ hφ hy hg hfull hxN
    have hψa : ψ.a = base.a := (congrArg Finset.card hlabels).trans ha
    have hC : CoversAttachment ψ I := by
      intro R hR hRc hRb
      by_cases he : R = Q
      · exact he.symm ▸ ⟨x,Finset.mem_inter.mpr ⟨hxQ,hxI⟩⟩
      · have hd := disjoint_large_cliques hm hk hR hQ hRc hQc he
        have hsame : R ∩ ψ.B = R ∩ φ.B := by
          rw [hB]
          ext v
          have hny : v ∈ R → v ≠ y := fun h e => Finset.disjoint_left.mp hd (e ▸ h) (Finset.mem_insert_self _ _)
          have hnx : v ∈ R → v ≠ x := fun h e => Finset.disjoint_left.mp hd (e ▸ h) hxQ
          simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_erase]
          exact ⟨fun ⟨h,h'⟩ => ⟨h,(h'.resolve_left (hnx h)).2⟩,
            fun ⟨h,h'⟩ => ⟨h,Or.inr ⟨hny h,h'⟩⟩⟩
        exact hcover R hR hRc (hsame ▸ hRb)
    have hIncrease : ψ.B ∩ I = insert x (φ.B ∩ I) := by
      rw [hB]
      ext v
      by_cases he : v = x
      · subst v
        simp [hxI]
      by_cases hy' : v = y
      · subst v
        simp [he,hnot]
      · simp [he,hy']
    have hsc : (ψ.B ∩ I).card = m+1 := by
      rw [hIncrease,Finset.card_insert_of_notMem (fun h => hxO (Finset.mem_inter.mp h).1),hscore]
    have hh := hmax _ (hmem ψ hψ hψa hC)
    change (ψ.B ∩ I).card ≤ m at hh
    omega
  have hColor : TwoColorableOn F φ.B := by
    by_contra hn
    have hy := twoColorable_at_vacancy φ hbφ
    obtain ⟨hdeg,hmv⟩ := twoColorable_move hd hn φ.uncolored_mem_B hy
    have hu : φ.uncolored ∈ I := absorbed _ φ.uncolored_mem_B hdeg hy
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (neighbors F φ.B φ.uncolored).card by rw [hdeg]; decide)
    have hxB := (Finset.mem_filter.mp hx).1
    obtain ⟨hdeg',_⟩ := twoColorable_move hd hn hxB (hmv x hx)
    exact hI _ hu x (absorbed x hxB hdeg' (hmv x hx)) (Finset.mem_filter.mp hx).2
  have hSparse : φ.SparseTwo := by
    intro _ x hx y hy hdx hdy h
    obtain ⟨f,hf⟩ := hColor
    have hg (v : F.Vertex) : TwoColorableOn F (φ.B.erase v) := ⟨f,hf.mono (Finset.erase_subset _ _)⟩
    exact hI x (absorbed x hx hdx (hg x)) y (absorbed y hy hdy (hg y)) h
  have hGood : φ.GoodPartition := by
    intro U hU hout
    rw [hbφ]
    have hc := twoColorable_of_low_outside U φ.B hColor (fun v hv => by
      have h := hout v (Finset.mem_sdiff.mp hv).1 (Finset.mem_sdiff.mp hv).2
      rwa [hbφ] at h)
    exact equitable_two_of_colorable hc (fun v hv => (hU v hv).trans_eq hbφ)
  exact ⟨φ,hφ,haφ,hbφ,hGood,hSparse⟩

end
end ChenLihWu.Certificate
