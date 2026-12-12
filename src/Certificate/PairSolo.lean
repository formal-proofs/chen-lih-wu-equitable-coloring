module

public import Certificate.AccessiblePair

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

variable {F : FiniteGraph} {k s : ℕ} {φ : Almost F k s}

theorem Almost.solo_adj (φ : Almost F k s) {d : Fin k} {x y : F.Vertex}
    (hy : y ∈ φ.soloNeighbors d x) : F.graph.Adj x y :=
  (Finset.mem_filter.mp ((solo_neighbor_iff.mp hy).2.symm ▸ Finset.mem_singleton_self x)).2.symm

theorem Almost.solo_misses (φ : Almost F k s) {d : Fin k} {x y : F.Vertex}
    (hy : y ∈ φ.soloNeighbors d x) {z : F.Vertex} (hz : z ∈ (φ.cls d).erase x) :
    ¬ F.graph.Adj y z := fun ha => (Finset.mem_erase.mp hz).1 (Finset.mem_singleton.mp
      ((solo_neighbor_iff.mp hy).2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hz,ha⟩))

theorem Almost.good_of_not_bad (φ : Almost F k s) {y : F.Vertex} (hy : y ∈ φ.B)
    (hn : y ∉ φ.badVertices) : (F.induced (φ.B.erase y)).Equitable φ.b := by
  by_contra h
  exact hn (Finset.mem_filter.mpr ⟨hy,h⟩)

theorem Almost.bad_empty_two (φ : Almost F k s) (hm : Minimal k s F) (hb : φ.b = 2)
    (hproper : (F.induced φ.B).graph.Colorable φ.b) : φ.badVertices = ∅ := by
  classical
  obtain ⟨f⟩ := hb ▸ hproper
  let g (v : F.Vertex) : Fin 2 := if h : v ∈ φ.B then f ⟨v,h⟩ else 0
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  apply (Finset.mem_filter.mp hy).2
  rw [hb]
  apply equitable_two_of_colorable
  · exact ⟨g,fun _ _ => Finset.mem_univ _,fun v hv w hw ha => by
      have hv' := Finset.mem_of_mem_erase hv
      have hw' := Finset.mem_of_mem_erase hw
      simpa [g,hv',hw'] using
        f.valid (show (F.induced φ.B).graph.Adj ⟨v,hv'⟩ ⟨w,hw'⟩ from ha)⟩
  · intro v hv
    exact (count_neighbors_mono (Finset.erase_subset _ _) v).trans
      ((φ.residual_degree hm v (Finset.mem_of_mem_erase hv)).trans_eq hb)

theorem Almost.bad_card_le_four (φ : Almost F k s) (hm : Minimal k s F)
    (hb : 2 ≤ φ.b) (hproper : (F.induced φ.B).graph.Colorable φ.b) :
    φ.badVertices.card ≤ 4 := by
  by_cases h : φ.badVertices.Nonempty
  · have hb' : 3 ≤ φ.b := by
      by_contra!
      have he := φ.bad_empty_two hm (by omega) hproper
      simp [he] at h
    obtain ⟨D⟩ := φ.bad_residual_core hm hb' hproper h
    exact D.bad_card_le_four hm hb' hproper
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem complete_two_and_residual (hm : Minimal k s F) {b : ℕ}
    (hkb : 2 + b = k) {X Y J : Finset F.Vertex}
    (hX : Independent F X) (hY : Independent F Y)
    (hd : Disjoint X Y) (hdJ : Disjoint (X ∪ Y) J)
    (hc : X ∪ Y ∪ J = Finset.univ) (hx : X.card = s) (hy : Y.card = s)
    (hj : J.card = b*s) (hJ : (F.induced J).Equitable b) : False := by
  have hsize : (X ∪ Y).card = 2 * s := by
    rw [Finset.card_union_of_disjoint hd, hx, hy, two_mul]
  have hleft := FiniteGraph.equitable_two_of_shores rfl hd hX hY (by omega) (by omega)
  exact hm.bad (equitable_of_partition hc hdJ hkb hsize hj hleft hJ)

namespace AccessiblePair

variable (P : AccessiblePair φ)

theorem degreeB_le_of_solo (hm : Minimal k s F) (hmax : ∀ ψ : Almost F k s, ψ.a ≤ 2)
    {x : F.Vertex} (hx : x ∈ φ.cls P.full) (hs : (φ.soloNeighbors P.full x).Nonempty) :
    (neighbors F φ.B x).card ≤ φ.b+1 := by
  obtain ⟨y,hy⟩ := hs
  obtain ⟨z,hz,ha⟩ := P.solo_owner_sees_small hm hmax hx hy
  have hn : 0 < (neighbors F φ.A x).card :=
    Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨φ.cls_sub_A _ φ.small_accessible hz,ha⟩⟩
  have he := φ.neighbor_partition x
  have hd := hm.admissible.degree_bound x
  have hab := φ.a_add_b
  have ha := P.a_eq
  omega

theorem bad_solos_le_two (hm : Minimal k s F) (hmax : ∀ ψ : Almost F k s, ψ.a ≤ 2)
    (hb : 2 ≤ φ.b) (hproper : (F.induced φ.B).graph.Colorable φ.b)
    {x : F.Vertex} (hx : x ∈ φ.cls P.full) :
    (φ.soloNeighbors P.full x ∩ φ.badVertices).card ≤ 2 := by
  classical
  by_contra! hn
  obtain ⟨u,hu,v,hv,w,hw,huv,huw,hvw⟩ := Finset.two_lt_card.mp hn
  obtain ⟨hus,huB⟩ := Finset.mem_inter.mp hu
  obtain ⟨hvs,hvB⟩ := Finset.mem_inter.mp hv
  obtain ⟨hws,hwB⟩ := Finset.mem_inter.mp hw
  have hb' : 3 ≤ φ.b := by
    by_contra!
    have he := φ.bad_empty_two hm (by omega) hproper
    simp [he] at huB
  obtain ⟨D⟩ := φ.bad_residual_core hm hb' hproper ⟨u,huB⟩
  obtain ⟨t,ht,htm⟩ := P.arc.2
  have hxt : x ≠ t := by
    obtain ⟨z,hz,ha⟩ := P.solo_owner_sees_small hm hmax hx hus
    exact fun he => htm z hz (he ▸ ha)
  let X := φ.cls φ.small
  let Y := φ.cls P.full
  let J := insert x (φ.B \ {u,v})
  have hxA := φ.cls_sub_A _ P.full_accessible hx
  have htA := φ.cls_sub_A _ P.full_accessible ht
  have hxB : x ∉ φ.B := fun h => (Finset.mem_sdiff.mp h).2 hxA
  have huB' := (solo_neighbor_iff.mp hus).1
  have hvB' := (solo_neighbor_iff.mp hvs).1
  have hBA (z : F.Vertex) : z ∈ φ.B ↔ z ∉ X ∧ z ∉ Y := by
    simp [Almost.B,P.A_eq,X,Y]
  have hXY (z : F.Vertex) (hzX : z ∈ X) (hzY : z ∈ Y) : False := by
    have h₁ : φ.color z = some φ.small := by simpa [X,Almost.cls,fiber] using hzX
    have h₂ : φ.color z = some P.full := by simpa [Y,Almost.cls,fiber] using hzY
    exact P.distinct (Option.some.inj (h₂.symm.trans h₁))
  have hXc : X.card = s-1 := by simpa [X,Almost.cls] using φ.sizes φ.small
  have hYc : Y.card = s := by simpa [Y,Almost.cls,P.distinct] using φ.sizes P.full
  have hs : 2 ≤ s := by
    have hh : ({x,t} : Finset F.Vertex) ⊆ Y :=
      Finset.insert_subset hx (Finset.singleton_subset_iff.mpr ht)
    have hh' := Finset.card_le_card hh
    simpa [hxt,hYc] using hh'
  have hcol := D.replace_bad_pair hm hb' hproper hxB huB hvB hwB huv huw hvw
    (φ.solo_adj hus) (φ.solo_adj hvs) (φ.solo_adj hws) (P.degreeB_le_of_solo hm hmax hx ⟨u,hus⟩)
  have huv' : ¬ F.graph.Adj u v := by
    obtain ⟨f⟩ := hproper
    let g : (F.induced D.core).graph.Coloring (Fin φ.b) := f.comp
      ⟨fun z => ⟨z.val,(Finset.mem_sdiff.mp z.property).1⟩,fun ha => ha⟩
    exact fun ha => g.valid
      (show (F.induced D.core).graph.Adj ⟨u,D.bad_sub huB⟩ ⟨v,D.bad_sub hvB⟩ from ha)
      (D.core_mono hm hb' g _ _ huB hvB)
  let X' := insert t X
  let V := (Y.erase t).erase x
  let Y' := insert u (insert v V)
  have hX' : Independent F X' := independent_insert (φ.cls_independent _) htm
  have hY' : Independent F Y' := by
    have hsub : V ⊆ Y.erase x := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)⟩
    have hi : Independent F V := fun z hz z' hz' =>
      φ.cls_independent _ z (Finset.mem_of_mem_erase (hsub hz)) z' (Finset.mem_of_mem_erase (hsub hz'))
    apply independent_insert (independent_insert hi (fun z hz => φ.solo_misses hvs (hsub hz)))
    intro z hz
    exact (Finset.mem_insert.mp hz).elim (fun h => h.symm ▸ huv') (fun h => φ.solo_misses hus (hsub h))
  have hX'c : X'.card = s := by
    rw [Finset.card_insert_of_notMem (fun h => hXY t h ht),hXc]
    omega
  have hY'c : Y'.card = s := by
    have huY := ((hBA u).mp huB').2
    have hvY := ((hBA v).mp hvB').2
    rw [Finset.card_insert_of_notMem (by simp [V,huv,huY]),
      Finset.card_insert_of_notMem (by simp [V,hvY]),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxt,hx⟩),
      Finset.card_erase_of_mem ht,hYc]
    omega
  have hJc : J.card = φ.b*s := by
    have hp : ({u,v} : Finset F.Vertex) ⊆ φ.B :=
      Finset.insert_subset huB' (Finset.singleton_subset_iff.mpr hvB')
    have hl := Finset.card_le_card hp
    simp [huv,φ.B_card] at hl
    rw [Finset.card_insert_of_notMem (fun h => hxB (Finset.mem_sdiff.mp h).1),
      Finset.card_sdiff_of_subset hp,φ.B_card,
      Finset.card_insert_of_notMem (by simpa using huv),Finset.card_singleton]
    omega
  have hcover : X' ∪ Y' ∪ J = Finset.univ := by
    ext z
    have hz := hBA z
    have hout := hXY z
    simp only [X',Y',V,J,Finset.mem_union,Finset.mem_insert,Finset.mem_erase,Finset.mem_sdiff,
      Finset.mem_singleton,Finset.mem_univ,iff_true]
    grind
  have hdis : Disjoint X' Y' := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have hb := hBA z
    have ho := hXY z
    simp only [X',Y',V,Finset.mem_insert,Finset.mem_erase] at hz hz'
    grind
  have hdisJ : Disjoint (X' ∪ Y') J := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have hb := hBA z
    have ho := hXY z
    simp only [X',Y',V,J,Finset.mem_insert,Finset.mem_union,Finset.mem_erase,Finset.mem_sdiff,
      Finset.mem_singleton] at hz hz'
    grind
  exact complete_two_and_residual hm (by have := φ.a_add_b; have := P.a_eq; omega)
    hX' hY' hdis hdisJ hcover hX'c hY'c hJc hcol

theorem solo_clique (hm : Minimal k s F) (hmax : ∀ ψ : Almost F k s, ψ.a ≤ 2)
    {x : F.Vertex} (hx : x ∈ φ.cls P.full) :
    ∀ y ∈ insert x (φ.soloNeighbors P.full x), ∀ z ∈ insert x (φ.soloNeighbors P.full x),
      y ≠ z → y ∉ φ.badVertices ∨ z ∉ φ.badVertices → F.graph.Adj y z := by
  intro y hy z hz hne hbad
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact φ.solo_adj ((Finset.mem_insert.mp hz).resolve_left hne.symm)
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact (φ.solo_adj hy).symm
  exact hbad.elim
    (fun h => P.good_solo_adjacent hm hmax hx hy hz hne (φ.good_of_not_bad (solo_neighbor_iff.mp hy).1 h))
    (fun h => (P.good_solo_adjacent hm hmax hx hz hy hne.symm
      (φ.good_of_not_bad (solo_neighbor_iff.mp hz).1 h)).symm)

theorem solos_le (hm : Minimal k s F) (hk : 4 ≤ k)
    (hmax : ∀ ψ : Almost F k s, ψ.a ≤ 2) (hb : 2 ≤ φ.b) (hproper : (F.induced φ.B).graph.Colorable φ.b)
    {x : F.Vertex} (hx : x ∈ φ.cls P.full) :
    (φ.soloNeighbors P.full x).card ≤ φ.b := by
  classical
  by_contra! hn
  let S := φ.soloNeighbors P.full x
  apply almost_clique_excluded hm hk (Q := insert x S) (D := S ∩ φ.badVertices)
    (P.bad_solos_le_two hm hmax hb hproper hx)
  · have hn' : x ∉ S := fun h => (Finset.mem_sdiff.mp (solo_neighbor_iff.mp h).1).2
        (φ.cls_sub_A _ P.full_accessible hx)
    rw [Finset.card_insert_of_notMem hn']
    have hab := φ.a_add_b
    have ha := P.a_eq
    change φ.b < S.card at hn
    omega
  · intro y hy z hz hne hD
    apply P.solo_clique hm hmax hx y hy z hz hne
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Or.inl (fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2
        (φ.cls_sub_A _ P.full_accessible hx))
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Or.inr (fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2
        (φ.cls_sub_A _ P.full_accessible hx))
    exact hD.imp (fun hn h => hn (Finset.mem_inter.mpr ⟨hy,h⟩))
      (fun hn h => hn (Finset.mem_inter.mpr ⟨hz,h⟩))

end AccessiblePair
end
end ChenLihWu.Certificate
