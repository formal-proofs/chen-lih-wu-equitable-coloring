module

public import Certificate.PairDischarging
public import Certificate.PairClosedSide

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace AccessiblePair

variable {F : FiniteGraph} {k s : ℕ} {φ : Almost F k s} (P : AccessiblePair φ)

theorem flipped (hmax : ∀ ψ : Almost F k s, ψ.a ≤ 2)
    {u : F.Vertex} (hu : u ∈ φ.cls P.full)
    (hm : ∀ w ∈ φ.cls φ.small, ¬ F.graph.Adj u w) :
    ∃ (ψ : Almost F k s) (Q : AccessiblePair ψ),
      ψ.A = φ.A ∧ ψ.B = φ.B ∧ ψ.b = φ.b ∧ ψ.uncolored = φ.uncolored ∧
      ψ.cls ψ.small = (φ.cls P.full).erase u ∧ ψ.cls Q.full = insert u (φ.cls φ.small) := by
  let ψ := φ.move P.full u P.distinct hu hm
  have hacc := P.moved_accessible hmax hu hm
  have hs : ψ.small = P.full := rfl
  have hsne : φ.small ≠ ψ.small := P.distinct.symm
  let Q : AccessiblePair ψ := ⟨φ.small,hsne,hacc.trans (by rw [P.labels,hs,Finset.pair_comm])⟩
  have hA := φ.move_A P.full u P.distinct hu hm hacc
  have hB : ψ.B = φ.B := by rw [Almost.B,hA]; rfl
  have hb : ψ.b = φ.b := by simp [Almost.b,Almost.a,ψ,hacc]
  refine ⟨ψ,Q,hA,hB,hb,rfl,?_,?_⟩
  · change (φ.move P.full u P.distinct hu hm).cls P.full = _
    rw [φ.move_cls P.full u P.distinct hu hm,ite_eq_left rfl]
  · change (φ.move P.full u P.distinct hu hm).cls φ.small = _
    rw [φ.move_cls P.full u P.distinct hu hm,ite_eq_right P.distinct.symm,ite_eq_left rfl]

theorem choose_colored_solo {x : F.Vertex} (hb : 2 ≤ φ.b)
    (hx : (φ.soloNeighbors P.full x).card = φ.b) :
    ∃ y ∈ φ.soloNeighbors P.full x, y ∈ φ.B.erase φ.uncolored := by
  classical
  obtain ⟨y,hy,hn⟩ := Finset.exists_mem_ne
    (s := φ.soloNeighbors P.full x) (by omega : 1 < (φ.soloNeighbors P.full x).card) φ.uncolored
  exact ⟨y,hy,Finset.mem_erase.mpr ⟨hn,(solo_neighbor_iff.mp hy).1⟩⟩

theorem choose_good_solo (hb : 2 ≤ φ.b) {x : F.Vertex}
    (hS : (φ.soloNeighbors P.full x).card = φ.b)
    (hbad : (φ.soloNeighbors P.full x ∩ φ.badVertices).card ≤ 1) :
    ∃ y ∈ φ.soloNeighbors P.full x, (F.induced (φ.B.erase y)).Equitable φ.b := by
  classical
  by_contra! hn
  have hsub : φ.soloNeighbors P.full x ⊆ φ.soloNeighbors P.full x ∩ φ.badVertices :=
    fun y hy => Finset.mem_inter.mpr ⟨hy,Finset.mem_filter.mpr ⟨(solo_neighbor_iff.mp hy).1,hn y hy⟩⟩
  have h := (Finset.card_le_card hsub).trans hbad
  omega

/-- A sole neighbor disappears when its vertex is erased from an accessible class. -/
private theorem misses_erased_class {c : Fin k} (hc : c ∈ φ.accessible) {x w : F.Vertex}
    (hn : neighbors F φ.A x = {w}) {v : F.Vertex} (hv : v ∈ (φ.cls c).erase w) :
    ¬ F.graph.Adj x v := by
  intro ha
  have h : v ∈ neighbors F φ.A x :=
    Finset.mem_filter.mpr ⟨φ.cls_sub_A c hc (Finset.mem_of_mem_erase hv), ha⟩
  exact (Finset.mem_erase.mp hv).1 (Finset.mem_singleton.mp (hn ▸ h))

private theorem card_replace {α : Type*} [DecidableEq α] {S : Finset α} {w y : α}
    (hw : w ∈ S) (hy : y ∉ S) : (insert y (S.erase w)).card = S.card := by
  rw [Finset.card_insert_of_notMem (by simp [hy]), Finset.card_erase_add_one hw]

/-- Replacing one vertex of the nonempty small class with two outsiders fills it. -/
private theorem filled_small_card {w x z : F.Vertex} (hw : w ∈ φ.cls φ.small)
    (hx : x ∉ φ.cls φ.small) (hz : z ∉ φ.cls φ.small) (hxz : x ≠ z) :
    (insert x (insert z ((φ.cls φ.small).erase w))).card = s := by
  rw [Finset.card_insert_of_notMem (by simp [hxz, hx]), card_replace hw hz]
  have hc : (φ.cls φ.small).card = s - 1 := by simp [Almost.cls, φ.sizes]
  have hpos : 0 < (φ.cls φ.small).card := Finset.card_pos.mpr ⟨w, hw⟩
  omega

theorem special_neighbor_degree (hm : Minimal k s F) (hk : 4 ≤ k)
    (hmax : ∀ ψ : Almost F k s, ψ.a ≤ 2)
    (hb : 2 ≤ φ.b) {x w : F.Vertex} (hx : x ∈ φ.cls P.full) (hw : w ∈ φ.cls φ.small)
    (hs : P.Special x) (hn : neighbors F φ.A x = {w}) :
    2 ≤ (neighbors F φ.A w).card := by
  classical
  obtain ⟨u,hu,hum⟩ := P.arc.2
  let X := φ.cls φ.small
  let Y := φ.cls P.full
  let R := φ.B.erase φ.uncolored
  have hxw : F.graph.Adj x w := (Finset.mem_filter.mp (hn.symm ▸ Finset.mem_singleton_self w)).2
  have hxu : x ≠ u := fun he => hum w hw (he ▸ hxw)
  have hwx : x ∈ neighbors F φ.A w := Finset.mem_filter.mpr
    ⟨φ.cls_sub_A _ P.full_accessible hx,hxw.symm⟩
  by_contra! hsmall
  have hn' : neighbors F φ.A w = {x} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hwx) (by simpa using hsmall)).symm
  obtain ⟨y,hy,hyR⟩ := P.choose_colored_solo hb hs.2.1
  have hym := P.contact_misses_solos hm hk hmax hx hw hxw.symm hs.2.1 hs.2.2 hy
  let X' := insert x (X.erase w)
  let Y' := insert w (Y.erase x)
  have hX : Independent F X' := independent_insert
    ((φ.cls_independent _).mono (Finset.erase_subset _ _))
    (fun _ hv => misses_erased_class φ.small_accessible hn hv)
  have hY : Independent F Y' := independent_insert
    ((φ.cls_independent _).mono (Finset.erase_subset _ _))
    (fun _ hv => misses_erased_class P.full_accessible hn' hv)
  have hxX : x ∉ X := fun h => Finset.disjoint_left.mp P.disjoint_classes h hx
  have hwY : w ∉ Y := Finset.disjoint_left.mp P.disjoint_classes hw
  have hXc : X'.card = s - 1 := by
    rw [show X'.card = X.card from card_replace hw hxX]
    simp [X, Almost.cls, φ.sizes]
  have hYc : Y'.card = s := (card_replace hx hwY).trans P.full_card
  have hcov : X' ∪ Y' ∪ R = Finset.univ.erase φ.uncolored := by
    ext v
    have h := P.mem_B_iff v
    have hU := (P.mem_B_iff _).mp φ.uncolored_mem_B
    simp only [X', Y', R, Finset.mem_insert, Finset.mem_union, Finset.mem_erase,
      Finset.mem_univ, and_true]
    grind
  have hu' : u ∈ Y' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxu.symm,hu⟩)
  have hum' (v : F.Vertex) (hv : v ∈ X') : ¬ F.graph.Adj u v :=
    (Finset.mem_insert.mp hv).elim (fun he => he ▸ φ.cls_independent _ u hu x hx)
      (fun he => hum _ (Finset.mem_of_mem_erase he))
  have hym' (v : F.Vertex) (hv : v ∈ Y') : ¬ F.graph.Adj y v :=
    (Finset.mem_insert.mp hv).elim (fun he => he ▸ fun h => hym h.symm)
      (fun he => φ.solo_misses hy he)
  obtain ⟨ψ,hψ⟩ := P.repartition_increases hX hY hXc hYc hcov hu' hum' hyR (Or.inr hym')
  exact Nat.not_succ_le_self 2 (hψ.trans (hmax ψ))

include P in
/-- A good residual site can be the old vacancy in a two-class repair. -/
theorem increase_after_good_hole (hmax : ∀ ψ : Almost F k s, ψ.a ≤ 2)
    {y w v t : F.Vertex} (hy : y ∈ φ.B)
    (hgood : (F.induced (φ.B.erase y)).Equitable φ.b)
    {X Y : Finset F.Vertex} (hX : Independent F X) (hY : Independent F Y)
    (hcX : X.card = s-1) (hcY : Y.card = s)
    (hcover : X ∪ Y ∪ φ.B.erase y = Finset.univ.erase w)
    (hv : v ∈ Y) (hmv : ∀ u ∈ X, ¬ F.graph.Adj v u)
    (ht : t ∈ φ.B.erase y)
    (hmt : (∀ u ∈ X, ¬ F.graph.Adj t u) ∨ (∀ u ∈ Y, ¬ F.graph.Adj t u)) : False := by
  obtain ⟨θ,hu,ha,hA,hs,_⟩ := φ.recolor_residual_keeping_classes
    (fun ψ => (hmax ψ).trans_eq P.a_eq.symm) y hy hgood
  have hB : θ.B = φ.B := by rw [Almost.B,hA]; rfl
  let Q : AccessiblePair θ := ⟨P.full,fun h => P.distinct (h.trans hs),
    ha.trans (by rw [P.labels,hs])⟩
  obtain ⟨ψ,hψ⟩ := Q.repartition_increases hX hY hcX hcY
    (by rwa [hB,hu]) hv hmv (by rwa [hB,hu]) hmt
  exact Nat.not_succ_le_self 2 (hψ.trans (hmax ψ))

/-- The repair with one contributing neighbor. The good site of the opposite
class misses the contributing neighbor by the clique attachment bound. -/
theorem repair_one (hmax : ∀ ψ : Almost F k s, ψ.a ≤ 2) (hb : 2 ≤ φ.b) {x w y : F.Vertex}
    (hx : x ∈ φ.cls P.full) (hw : w ∈ φ.cls φ.small)
    (hs : P.Special x) (hn : neighbors F φ.A x = {w})
    (hy : y ∈ φ.B) (hgy : (F.induced (φ.B.erase y)).Equitable φ.b)
    (hym : ∀ v ∈ (φ.cls φ.small).erase w, ¬ F.graph.Adj y v)
    (hxy : ¬ F.graph.Adj x y) : False := by
  classical
  let X := φ.cls φ.small
  let Y := φ.cls P.full
  let X' := Y.erase x
  let Y' := insert x (insert y (X.erase w))
  have hyX : y ∉ X := ((P.mem_B_iff y).mp hy).1
  have hyY : y ∉ Y := ((P.mem_B_iff y).mp hy).2
  have hxX : x ∉ X := fun h => Finset.disjoint_left.mp P.disjoint_classes h hx
  have hwY : w ∉ Y := Finset.disjoint_left.mp P.disjoint_classes hw
  have hxym : x ≠ y := fun he => hyY (he ▸ hx)
  have hXm : Independent F X' := (φ.cls_independent _).mono (Finset.erase_subset _ _)
  have hYm : Independent F Y' := by
    apply independent_insert (independent_insert ((φ.cls_independent _).mono (Finset.erase_subset _ _)) hym)
    intro v hv
    exact (Finset.mem_insert.mp hv).elim (fun h => h ▸ hxy)
      (fun h => misses_erased_class φ.small_accessible hn h)
  have hXc : X'.card = s-1 := by
    change (Y.erase x).card = _
    rw [Finset.card_erase_of_mem hx,P.full_card]
  have hYc : Y'.card = s := filled_small_card hw hxX hyX hxym
  have hcov : X' ∪ Y' ∪ φ.B.erase y = Finset.univ.erase w := by
    ext v
    have h := P.mem_B_iff v
    have hh : v ∈ X → v ∉ Y := fun h => Finset.disjoint_left.mp P.disjoint_classes h
    simp only [X',Y',Finset.mem_insert,Finset.mem_union,Finset.mem_erase,Finset.mem_univ,and_true]
    grind
  have hpositive : 0 < (φ.soloNeighbors P.full x).card := hs.2.1.symm ▸ (by omega : 0 < φ.b)
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hpositive
  have hty : t ≠ y := fun h => hxy (h ▸ φ.solo_adj ht)
  exact P.increase_after_good_hole hmax hy hgy hXm hYm hXc hYc hcov
    (Finset.mem_insert_self _ _)
    (fun v hv => φ.cls_independent _ x hx v (Finset.mem_of_mem_erase hv))
    (Finset.mem_erase.mpr ⟨hty,(solo_neighbor_iff.mp ht).1⟩)
    (Or.inl (fun v hv => φ.solo_misses ht hv))

/-- Move two contributors into the small class after erasing their sole neighbor.
Inserting one outsider into the old full class gives it the required smaller size. -/
private theorem two_contributor_exchange {x z w y : F.Vertex}
    (hx : x ∈ φ.cls P.full) (hz : z ∈ φ.cls P.full) (hxz : x ≠ z)
    (hw : w ∈ φ.cls φ.small) (hy : y ∉ φ.cls P.full)
    (hnx : neighbors F φ.A x = {w}) (hnz : neighbors F φ.A z = {w}) :
    Independent F (insert x (insert z ((φ.cls φ.small).erase w))) ∧
    (insert x (insert z ((φ.cls φ.small).erase w))).card = s ∧
    (insert y (((φ.cls P.full).erase x).erase z)).card = s - 1 := by
  have hxX : x ∉ φ.cls φ.small := fun h => Finset.disjoint_left.mp P.disjoint_classes h hx
  have hzX : z ∉ φ.cls φ.small := fun h => Finset.disjoint_left.mp P.disjoint_classes h hz
  refine ⟨?_, ?_, ?_⟩
  · apply independent_insert (independent_insert ((φ.cls_independent _).mono (Finset.erase_subset _ _))
      (fun _ hv => misses_erased_class φ.small_accessible hnz hv))
    intro v hv
    rcases Finset.mem_insert.mp hv with hv | hv
    · exact hv ▸ φ.cls_independent _ x hx z hz
    · exact misses_erased_class φ.small_accessible hnx hv
  · exact filled_small_card hw hxX hzX hxz
  · rw [card_replace (Finset.mem_erase.mpr ⟨hxz.symm, hz⟩)
      (fun h => hy (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem hx, P.full_card]

/-- Moving two contributors removes their only accessible neighbor. -/
theorem repair_two (hm : Minimal k s F) (hk : 4 ≤ k) (hmax : ∀ ψ : Almost F k s, ψ.a ≤ 2)
    (hb : 2 ≤ φ.b) (hproper : (F.induced φ.B).graph.Colorable φ.b)
    {x z w : F.Vertex} (hx : x ∈ φ.cls P.full) (hz : z ∈ φ.cls P.full)
    (hw : w ∈ φ.cls φ.small) (hxz : x ≠ z)
    (hs : P.Special x) (hnx : neighbors F φ.A x = {w}) (hnz : neighbors F φ.A z = {w})
    (hdw : (neighbors F φ.A w).card = 2) : False := by
  classical
  let X := φ.cls φ.small
  let Y := φ.cls P.full
  let V := (Y.erase x).erase z
  let X' := insert w V
  let Y' := insert x (insert z (X.erase w))
  have hwY : w ∉ Y := Finset.disjoint_left.mp P.disjoint_classes hw
  have hxw := (Finset.mem_filter.mp (hnx.symm ▸ Finset.mem_singleton_self w)).2
  have hzw := (Finset.mem_filter.mp (hnz.symm ▸ Finset.mem_singleton_self w)).2
  have hN : neighbors F φ.A w = {x,z} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset
      (Finset.mem_filter.mpr ⟨φ.cls_sub_A _ P.full_accessible hx,hxw.symm⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
        ⟨φ.cls_sub_A _ P.full_accessible hz,hzw.symm⟩)))
    (by change (neighbors F φ.A w).card ≤ ({x,z} : Finset F.Vertex).card; simp [hdw,hxz])).symm
  have hV : V ⊆ Y := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hXi : Independent F X' := by
    apply independent_insert ((φ.cls_independent _).mono hV)
    intro v hv ha
    have hvN : v ∈ neighbors F φ.A w :=
      Finset.mem_filter.mpr ⟨φ.cls_sub_A _ P.full_accessible (hV hv), ha⟩
    rw [hN] at hvN
    have hvz := (Finset.mem_erase.mp hv).1
    have hvx := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1
    simp [hvx, hvz] at hvN
  obtain ⟨hYi, hYc, hXc⟩ := P.two_contributor_exchange hx hz hxz hw hwY hnx hnz
  have hcov : X' ∪ Y' ∪ φ.B.erase φ.uncolored = Finset.univ.erase φ.uncolored := by
    ext v
    have h := P.mem_B_iff v
    have hh : v ∈ X → v ∉ Y := fun h => Finset.disjoint_left.mp P.disjoint_classes h
    have hu := (P.mem_B_iff _).mp φ.uncolored_mem_B
    simp only [X',Y',V,Finset.mem_insert,Finset.mem_union,Finset.mem_erase,Finset.mem_univ,and_true]
    grind
  obtain ⟨v,hv,hvm⟩ := (P.small_arc hm hb hproper).2
  have hvw : v ≠ w := fun h => hvm x hx (h ▸ hxw.symm)
  have hv' : v ∈ Y' := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvw,hv⟩))
  have hvm' (u : F.Vertex) (hu : u ∈ X') : ¬ F.graph.Adj v u :=
    (Finset.mem_insert.mp hu).elim (fun h => h ▸ φ.cls_independent _ v hv w hw) (fun h => hvm _ (hV h))
  obtain ⟨y,hy,hyR⟩ := P.choose_colored_solo hb hs.2.1
  have hym (u : F.Vertex) (hu : u ∈ X') : ¬ F.graph.Adj y u :=
    (Finset.mem_insert.mp hu).elim (fun h => h ▸ fun ha =>
      P.contact_misses_solos hm hk hmax hx hw hxw.symm hs.2.1 hs.2.2 hy ha.symm)
      (fun h => φ.solo_misses hy (Finset.mem_of_mem_erase h))
  obtain ⟨ψ,hψ⟩ := P.repartition_increases hXi hYi hXc hYc hcov hv' hvm' hyR (Or.inl hym)
  exact Nat.not_succ_le_self 2 (hψ.trans (hmax ψ))

/-- If the recipient can be left as the vacancy, a good solo site takes its
place on the residual side of the exchange. -/
theorem repair_three (hm : Minimal k s F) (hmax : ∀ ψ : Almost F k s, ψ.a ≤ 2)
    (hb : 2 ≤ φ.b) {x z w : F.Vertex} (hx : x ∈ φ.cls P.full) (hz : z ∈ φ.cls P.full)
    (hw : w ∈ φ.cls φ.small) (hxz : x ≠ z)
    (hs : P.Special x) (hs' : P.Special z)
    (hnx : neighbors F φ.A x = {w}) (hnz : neighbors F φ.A z = {w}) : False := by
  classical
  let X := φ.cls φ.small
  let Y := φ.cls P.full
  let V := (Y.erase x).erase z
  obtain ⟨y,hy,hyG⟩ := P.choose_good_solo hb hs.2.1 hs.2.2
  have hyB := (solo_neighbor_iff.mp hy).1
  have hyX : y ∉ X := ((P.mem_B_iff y).mp hyB).1
  have hyY : y ∉ Y := ((P.mem_B_iff y).mp hyB).2
  let X' := insert y V
  let Y' := insert x (insert z (X.erase w))
  have hVx : V ⊆ Y.erase x := Finset.erase_subset _ _
  have hVz : V ⊆ Y.erase z := Finset.erase_subset_erase z (Finset.erase_subset x Y)
  have hXi : Independent F X' := independent_insert
    ((φ.cls_independent _).mono (hVx.trans (Finset.erase_subset x Y)))
    (fun _ hv => φ.solo_misses hy (hVx hv))
  obtain ⟨hYi, hYc, hXc⟩ := P.two_contributor_exchange hx hz hxz hw hyY hnx hnz
  have hcov : X' ∪ Y' ∪ φ.B.erase y = Finset.univ.erase w := by
    ext v
    have h := P.mem_B_iff v
    have hh : v ∈ X → v ∉ Y := fun h => Finset.disjoint_left.mp P.disjoint_classes h
    simp only [X',Y',V,Finset.mem_insert,Finset.mem_union,Finset.mem_erase,Finset.mem_univ,and_true]
    grind
  let S := φ.soloNeighbors P.full x
  let T := φ.soloNeighbors P.full z
  have hST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro u hu ht
    have he := (solo_neighbor_iff.mp hu).2.symm.trans (solo_neighbor_iff.mp ht).2
    exact hxz (Finset.mem_singleton.mp (he ▸ Finset.mem_singleton_self x))
  have hN : ∃ t ∈ T, ¬ F.graph.Adj y t := by
    by_contra! h
    have hsub : S.erase y ∪ T ⊆ neighbors F φ.B y := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨hne,hv⟩ := Finset.mem_erase.mp hv
        exact Finset.mem_filter.mpr ⟨(solo_neighbor_iff.mp hv).1,
          P.good_solo_adjacent hm hmax hx hy hv hne.symm hyG⟩
      · exact Finset.mem_filter.mpr ⟨(solo_neighbor_iff.mp hv).1,h v hv⟩
    have dl := (Finset.card_le_card hsub).trans (φ.residual_degree hm y hyB)
    rw [Finset.card_union_of_disjoint (hST.mono_left (Finset.erase_subset _ _)),
      Finset.card_erase_of_mem (show y ∈ S from hy)] at dl
    change S.card - 1 + T.card ≤ φ.b at dl
    have hS : S.card = φ.b := hs.2.1
    have hT : T.card = φ.b := hs'.2.1
    omega
  obtain ⟨t,ht,hty⟩ := hN
  have htR : t ∈ φ.B.erase y := Finset.mem_erase.mpr
    ⟨fun h => Finset.disjoint_left.mp hST hy (h ▸ ht),(solo_neighbor_iff.mp ht).1⟩
  have hzm (v : F.Vertex) (hv : v ∈ X') : ¬ F.graph.Adj z v :=
    (Finset.mem_insert.mp hv).elim
      (fun h => h ▸ fun ha => φ.solo_misses hy (Finset.mem_erase.mpr ⟨hxz.symm,hz⟩) ha.symm)
      (fun h => φ.cls_independent _ z hz v (Finset.mem_of_mem_erase (hVz h)))
  have htm (v : F.Vertex) (hv : v ∈ X') : ¬ F.graph.Adj t v :=
    (Finset.mem_insert.mp hv).elim (fun h => h ▸ fun ha => hty ha.symm)
      (fun h => φ.solo_misses ht (hVz h))
  exact P.increase_after_good_hole hmax hyB hyG hXi hYi hXc hYc hcov
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hzm htR (Or.inl htm)

end AccessiblePair
end
end ChenLihWu.Certificate
