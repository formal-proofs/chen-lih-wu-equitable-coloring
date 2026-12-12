module

public import Certificate.ExtremalStart
public import Certificate.CountTwoColors

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

variable {F : FiniteGraph} {s : ℕ}

private theorem class_triple (X Y Z : Finset F.Vertex)
    (hX : Independent F X) (hY : Independent F Y) (hZ : Independent F Z)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) :
    ∃ P : ClassPartition F 3, P.cls 0 = X ∧ P.cls 1 = Y ∧ P.cls 2 = Z ∧ P.used = X ∪ Y ∪ Z := by
  let C : Fin 3 → Finset F.Vertex := ![X,Y,Z]
  let P : ClassPartition F 3 := {
    cls := C
    independent := by
      intro i
      fin_cases i <;> assumption
    disjoint := by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first | exact (hij rfl).elim | exact hXY | exact hXZ | exact hYZ |
        exact hXY.symm | exact hXZ.symm | exact hYZ.symm }
  refine ⟨P,rfl,rfl,rfl,?_⟩
  ext v
  rw [P.mem_used]
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hi)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hi)
    · exact Finset.mem_union_right _ hi
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    · exact ⟨2,h⟩

private theorem equitable_of_triple {X Y Z : Finset F.Vertex}
    (hX : Independent F X) (hY : Independent F Y) (hZ : Independent F Z)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hcover : X ∪ Y ∪ Z = Finset.univ)
    (hXc : X.card = s) (hYc : Y.card = s) (hZc : Z.card = s) : F.Equitable 3 := by
  obtain ⟨P,h₀,h₁,h₂,hP⟩ := class_triple X Y Z hX hY hZ hXY hXZ hYZ
  exact P.equitable (s := s) (hP.trans hcover) (fun c => by fin_cases c <;> simp_all)

private theorem ClassPartition.to_almost_three (P : ClassPartition F 3) (y : F.Vertex)
    (hu : P.used = Finset.univ.erase y) (hX : (P.cls 0).card = s - 1)
    (hY : (P.cls 1).card = s) (hZ : (P.cls 2).card = s) :
    ∃ φ : Almost F 3 s, φ.small = 0 ∧ φ.cls = P.cls ∧ φ.uncolored = y := by
  exact P.toAlmost y 0 hu (fun c => by fin_cases c <;> assumption)

private theorem state_of_accessible_triple (hm : Minimal 3 s F)
    (X Y Z : Finset F.Vertex) (hy : ∃ y ∈ Y, ∀ x ∈ X, ¬ F.graph.Adj y x)
    (hX : Independent F X) (hY : Independent F Y) (hZ : Independent F Z)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hcover : X ∪ Y ∪ Z = Finset.univ)
    (hXc : X.card = s-1) (hYc : Y.card = s) (hZc : Z.card = s+1) :
    Nonempty (State F 3 s) := by
  classical
  obtain ⟨x,hx,hmx⟩ := hy
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
  obtain ⟨P,h₀,h₁,h₂,hPU⟩ := class_triple X Y (Z.erase z) hX hY
    (fun u hu v hv => hZ u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
    hXY (hXZ.mono_right (Finset.erase_subset _ _)) (hYZ.mono_right (Finset.erase_subset _ _))
  have hzXY : z ∉ X ∪ Y := by
    exact fun h => (Finset.mem_union.mp h).elim
      (fun h => Finset.disjoint_left.mp hXZ h hz) (fun h => Finset.disjoint_left.mp hYZ h hz)
  have hU : P.used = Finset.univ.erase z := by
    rw [hPU,← hcover,Finset.erase_union_distrib,Finset.erase_eq_of_notMem hzXY]
  have hZ' : (P.cls 2).card = s := by
    rw [h₂,Finset.card_erase_of_mem hz,hZc]
    omega
  obtain ⟨φ,hsmall,hcls,_⟩ := P.to_almost_three z hU
    (by rwa [h₀]) (by rwa [h₁]) hZ'
  have h0 : (0 : Fin 3) ∈ φ.accessible := hsmall ▸ φ.small_accessible
  have h1 : (1 : Fin 3) ∈ φ.accessible := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Relation.ReflTransGen.single ?_⟩
    rw [hsmall]
    exact ⟨by decide,x,by rwa [hcls,h₁],by rwa [hcls,h₀]⟩
  have hsub : ({0,1} : Finset (Fin 3)) ⊆ φ.accessible := Finset.insert_subset h0
    (Finset.singleton_subset_iff.mpr h1)
  have ha : 2 ≤ φ.a := by
    simpa [Almost.a] using Finset.card_le_card hsub
  have hab := φ.a_add_b
  have hb₀ := φ.residual_pos_of_minimal hm
  have hba : φ.a = 2 := by omega
  have hb : φ.b = 1 := by omega
  have hacc : φ.accessible = {0,1} := (Finset.eq_of_subset_of_card_le hsub (by
    change φ.a ≤ ({0,1} : Finset (Fin 3)).card
    simp [hba])).symm
  have hA : φ.A = X ∪ Y := by
    ext v
    simp only [Almost.A,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    have hil (i : Fin 3) : φ.color v = some i ↔ v ∈ P.cls i := by
      rw [← hcls]
      simp [Almost.cls,fiber]
    simp only [hacc,Finset.mem_insert,Finset.mem_singleton,hil]
    constructor
    · rintro ⟨i,hi,hiv⟩
      rcases hi with rfl | rfl <;> simp_all
    · rintro (hx | hy)
      · exact ⟨0,Or.inl rfl,h₀.symm ▸ hx⟩
      · exact ⟨1,Or.inr rfl,h₁.symm ▸ hy⟩
  have hB : φ.B = Z := by
    rw [Almost.B,hA,← hcover]
    ext v
    refine ⟨fun h => (Finset.mem_union.mp (Finset.mem_sdiff.mp h).1).resolve_left
      (Finset.mem_sdiff.mp h).2,fun h => Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h,?_⟩⟩
    intro hm
    exact Finset.disjoint_left.mp (Finset.disjoint_union_left.mpr ⟨hXZ,hYZ⟩) hm h
  have hmax (ψ : Almost F 3 s) : ψ.a ≤ φ.a := by
    have h := ψ.residual_pos_of_minimal hm
    have := ψ.a_add_b
    omega
  exact ⟨⟨φ,hmax,ha,(by omega),φ.good_partition_one_of_independent hb (hB.symm ▸ hZ),
    fun h => (by omega : False).elim⟩⟩

private theorem solo_pair_three (hm : Minimal 3 s F) {X B : Finset F.Vertex}
    (hXc : X.card = s - 1) (hBc : B.card = s+s+1)
    (hsee : ∀ y ∈ B, ∃ x ∈ X, F.graph.Adj y x) :
    ∃ x ∈ X, ∃ y ∈ B, ∃ z ∈ B, y ≠ z ∧
      neighbors F X y = {x} ∧ neighbors F X z = {x} := by
  classical
  let solo (x : F.Vertex) := B.filter (fun y => neighbors F X y = {x})
  have hcount := solo_neighbor_count hsee
  by_contra! hn
  have upper (x : F.Vertex) (hx : x ∈ X) : (neighbors F B x).card + (solo x).card ≤ (4 : ℕ) := by
    have hsolo : (solo x).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro y hy z hz
      obtain ⟨hyB, hyN⟩ := Finset.mem_filter.mp hy
      obtain ⟨hzB, hzN⟩ := Finset.mem_filter.mp hz
      by_contra hne
      exact hn x hx y hyB z hzB hne hyN hzN
    have hdeg := (count_neighbors_mono (Finset.subset_univ B) x).trans (hm.admissible.degree_bound x)
    omega
  have htotal := hcount.trans (Finset.sum_le_sum upper)
  have hbound : 2 * (s + s + 1) ≤ (s - 1) * 4 := by
    simpa [hBc, hXc] using htotal
  omega

set_option maxHeartbeats 1000000 in
private theorem three_state_of_nearly (hm : Minimal 3 s F)
    (X Y Z : Finset F.Vertex)
    (hX : Independent F X) (hY : Independent F Y) (hZ : Independent F Z)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hcover : X ∪ Y ∪ Z = Finset.univ)
    (hXc : X.card + 1 = s) (hYc : Y.card = s) (hZc : Z.card = s+1) :
    Nonempty (State F 3 s) := by
  classical
  by_cases hmy : ∃ y ∈ Y, ∀ x ∈ X, ¬ F.graph.Adj y x
  · exact state_of_accessible_triple hm X Y Z hmy hX hY hZ hXY hXZ hYZ hcover (by omega) hYc hZc
  by_cases hmz : ∃ z ∈ Z, ∀ x ∈ X, ¬ F.graph.Adj z x
  · obtain ⟨z,hz,hmz⟩ := hmz
    have hzX : z ∉ X := fun h => Finset.disjoint_left.mp hXZ h hz
    have hzY : z ∉ Y := fun h => Finset.disjoint_left.mp hYZ h hz
    exfalso
    apply hm.bad
    apply equitable_of_triple (s := s) (independent_insert hX hmz) hY
      (fun u hu v hv => hZ u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
    · exact Finset.disjoint_insert_left.mpr ⟨hzY,hXY⟩
    · exact Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase _ _,hXZ.mono_right (Finset.erase_subset _ _)⟩
    · exact hYZ.mono_right (Finset.erase_subset _ _)
    · rw [← hcover]
      ext v
      by_cases he : v = z <;> simp [he,hz]
    · rw [Finset.card_insert_of_notMem hzX]
      exact hXc
    · exact hYc
    · rw [Finset.card_erase_of_mem hz,hZc]
      omega
  let B := Y ∪ Z
  have hXB : Disjoint X B := Finset.disjoint_union_right.mpr ⟨hXY,hXZ⟩
  have hB : X ∪ B = Finset.univ := by rw [← Finset.union_assoc]; exact hcover
  have hBc : B.card = s+s+1 := by
    rw [Finset.card_union_of_disjoint hYZ,hYc,hZc]
    omega
  have hsee (v : F.Vertex) (hv : v ∈ B) : ∃ x ∈ X, F.graph.Adj v x := by
    by_contra! h
    rcases Finset.mem_union.mp hv with hv | hv
    · exact hmy ⟨v,hv,h⟩
    · exact hmz ⟨v,hv,h⟩
  obtain ⟨x,hx,y,hy,z,hz,hyz,hyN,hzN⟩ := solo_pair_three hm (by omega) hBc hsee
  have hyx : F.graph.Adj y x := (Finset.mem_filter.mp
    (hyN.symm ▸ Finset.mem_singleton_self x)).2
  have hzx : F.graph.Adj z x := (Finset.mem_filter.mp
    (hzN.symm ▸ Finset.mem_singleton_self x)).2
  have hn : ¬ F.graph.Adj y z := by
    intro hadj
    have triangle := (SimpleGraph.is3Clique_triple_iff (G := F.graph)).2
      ⟨hyx.symm, hzx.symm, hadj⟩
    exact hm.no_palette_clique _ triangle.card_eq triangle.isClique
  have hxB : x ∉ B := fun h => Finset.disjoint_left.mp hXB hx h
  have hyX : y ∉ X := fun h => Finset.disjoint_left.mp hXB h hy
  let X' := insert y (X.erase x)
  have hXi : Independent F X' := independent_insert
    (fun u hu v hv => hX u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
    (fun v hv ha => (Finset.mem_erase.mp hv).1
      (Finset.mem_singleton.mp (hyN ▸ Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hv,ha⟩)))
  have hX' : X'.card + 1 = s := by
    change (insert y (X.erase x)).card + 1 = s
    rw [Finset.card_insert_of_notMem (fun h => hyX (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hx]
    have := Finset.card_pos.mpr ⟨x,hx⟩
    omega
  have hX'z : ∀ v ∈ X', ¬ F.graph.Adj z v := by
    intro v hv ha
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hn ha.symm
    · exact (Finset.mem_erase.mp hv).1
        (Finset.mem_singleton.mp (hzN ▸ Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hv,ha⟩))
  have hdx (v : F.Vertex) (hv : v ∈ B) : (neighbors F B v).card ≤ 2 := by
    obtain ⟨u,hu,huv⟩ := hsee v hv
    have h := hm.degree_budget_of_neighbors v
      (hXB.mono_left (Finset.singleton_subset_iff.mpr hu))
      (fun z hz => (Finset.mem_singleton.mp hz).symm ▸ huv)
    have h' : (neighbors F B v).card < 3 := by simpa using h
    omega
  let J := B.erase y
  let g (v : F.Vertex) : Fin 2 := if v ∈ Y then 0 else 1
  have hcol : TwoColorableOn F J := by
    refine ⟨g,fun _ _ => Finset.mem_univ _,?_⟩
    intro u hu v hv ha he
    have huB := Finset.mem_union.mp (Finset.mem_of_mem_erase hu : u ∈ Y ∪ Z)
    have hvB := Finset.mem_union.mp (Finset.mem_of_mem_erase hv : v ∈ Y ∪ Z)
    rcases huB with huY | huZ <;> rcases hvB with hvY | hvZ
    · exact hY _ huY _ hvY ha
    · have hn : v ∉ Y := fun h => Finset.disjoint_left.mp hYZ h hvZ
      simp [g,huY,hn] at he
    · have hn : u ∉ Y := fun h => Finset.disjoint_left.mp hYZ h huZ
      simp [g,hvY,hn] at he
    · exact hZ _ huZ _ hvZ ha
  obtain ⟨f,hf⟩ := equitable_two_of_colorable hcol
    (fun v hv => (count_neighbors_mono (Finset.erase_subset _ _) v).trans
      (hdx v (Finset.mem_of_mem_erase hv)))
  have hzJ : z ∈ J := Finset.mem_erase.mpr ⟨hyz.symm,hz⟩
  let f' := (F.induced J).graph.recolorOfEquiv (Equiv.swap (f ⟨z,hzJ⟩) 0) f
  have hf' : IsEquitableColoring f' := by
    have he (c : Fin 2) : colorClassSize f' c =
        colorClassSize f ((Equiv.swap (f ⟨z,hzJ⟩) 0).symm c) := by
      simp only [colorClassSize,← Nat.card_eq_fintype_card]
      apply Nat.card_congr
      apply Equiv.subtypeEquivProp
      funext v
      apply propext
      change (Equiv.swap (f ⟨z,hzJ⟩) 0) (f v) = c ↔ f v = (Equiv.swap (f ⟨z,hzJ⟩) 0).symm c
      exact (Equiv.eq_symm_apply _).symm
    intro a b
    rw [he,he]
    exact hf _ _
  have hJ : Fintype.card J = 2 * s := by
    rw [Fintype.card_coe,Finset.card_erase_of_mem hy,hBc]
    omega
  obtain ⟨P,hPU,hPc,hPV⟩ := ClassPartition.of_induced f'
    (equal_classes_of_divisible f' hf' hJ)
  let U := P.cls 0
  let V := P.cls 1
  have hJV : U ∪ V = J := by
    rw [← hPU]
    ext v
    rw [Finset.mem_union,P.mem_used]
    constructor
    · exact fun h => h.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
    · rintro ⟨i,h⟩
      fin_cases i
      · exact Or.inl h
      · exact Or.inr h
  have hzU : z ∈ U := (hPV ⟨z,hzJ⟩ 0).mpr (Equiv.swap_apply_left _ _)
  have hUs : U.card = s := hPc 0
  have hVs : V.card = s := hPc 1
  have hUV : Disjoint U V := P.disjoint (by decide)
  have hUi : Independent F U := P.independent 0
  have hVi : Independent F V := P.independent 1
  have hJdis : Disjoint X' J := by
    apply Finset.disjoint_insert_left.mpr
    exact ⟨Finset.notMem_erase _ _,hXB.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)⟩
  have hxX' : x ∉ X' := by simp [X',hyx.ne.symm]
  have hxJ : x ∉ J := fun h => hxB (Finset.mem_of_mem_erase h)
  have hxU : x ∉ U := fun h => hxJ (hJV ▸ Finset.mem_union_left _ h)
  have hxV : x ∉ V := fun h => hxJ (hJV ▸ Finset.mem_union_right _ h)
  have hX'U : Disjoint X' U := hJdis.mono_right
    (fun v hv => hJV ▸ Finset.mem_union_left V hv)
  have hX'V : Disjoint X' V := hJdis.mono_right
    (fun v hv => hJV ▸ Finset.mem_union_right U hv)
  have hcover' : X' ∪ J ∪ {x} = Finset.univ := by
    rw [← hB]
    ext v
    by_cases hv : v = x
    · simp [hv,hx]
    by_cases hv' : v = y
    · simp [X',hv',hy]
    · simp [X',J,hv,hv']
  by_cases hmiss : ∀ v ∈ V, ¬ F.graph.Adj x v
  · apply state_of_accessible_triple hm X' U (insert x V) ⟨z,hzU,hX'z⟩ hXi hUi
      (independent_insert hVi hmiss) hX'U
      (Finset.disjoint_insert_right.mpr ⟨hxX',hX'V⟩)
      (Finset.disjoint_insert_right.mpr ⟨hxU,hUV⟩) _ (by omega) hUs
      (by rw [Finset.card_insert_of_notMem hxV,hVs])
    rw [← hcover',← hJV]
    ext v
    simp
  · push Not at hmiss
    obtain ⟨w,hw,hwx⟩ := hmiss
    have hmiss' (v : F.Vertex) (hv : v ∈ U.erase z) : ¬ F.graph.Adj x v := by
      intro hxv
      have hzy : z ≠ y := hyz.symm
      have hwy : w ≠ y := (Finset.mem_erase.mp
        (hJV ▸ Finset.mem_union_right U hw)).1
      have hvy : v ≠ y := (Finset.mem_erase.mp
        (hJV ▸ Finset.mem_union_left V (Finset.mem_of_mem_erase hv))).1
      have hwz : w ≠ z := fun h => Finset.disjoint_left.mp hUV hzU (h ▸ hw)
      have hvw : v ≠ w := fun h => Finset.disjoint_left.mp hUV (h ▸ Finset.mem_of_mem_erase hv) hw
      have hcard : ({y,z,w,v} : Finset F.Vertex).card = 4 := by
        simp [hyz,hwy.symm,hvy.symm,hwz.symm,(Finset.mem_erase.mp hv).1.symm,hvw.symm]
      have hsub : ({y,z,w,v} : Finset F.Vertex) ⊆ neighbors F Finset.univ x := by
        intro x' hx'
        have hh : F.graph.Adj x x' := by
          simp only [Finset.mem_insert,Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl | rfl | rfl
          · exact hyx.symm
          · exact hzx.symm
          · exact hwx
          · exact hxv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩
      have hh := (Finset.card_le_card hsub).trans (hm.admissible.degree_bound x)
      omega
    have hzX' : z ∉ X' := fun h => Finset.disjoint_left.mp hX'U h hzU
    have hni : Independent F (insert x (U.erase z)) :=
      independent_insert (fun u hu v hv =>
        hUi u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)) hmiss'
    have hnew : Disjoint (insert z X') (insert x (U.erase z)) := by
      apply Finset.disjoint_insert_left.mpr
      exact ⟨fun h => (Finset.mem_insert.mp h).elim hzx.ne (Finset.notMem_erase _ _),
        Finset.disjoint_insert_right.mpr ⟨hxX',hX'U.mono_right (Finset.erase_subset _ _)⟩⟩
    have hcover'' : insert z X' ∪ insert x (U.erase z) ∪ V = Finset.univ := by
      rw [← hcover',← hJV]
      ext v
      by_cases hv : v = z
      · simp [hv,hzU]
      · simp [hv]
    exfalso
    apply hm.bad
    apply equitable_of_triple (s := s) (independent_insert hXi hX'z) hni hVi hnew
      (Finset.disjoint_insert_left.mpr ⟨fun h => Finset.disjoint_left.mp hUV hzU h,hX'V⟩)
      (Finset.disjoint_insert_left.mpr ⟨hxV,hUV.mono_left (Finset.erase_subset _ _)⟩) hcover''
    · rwa [Finset.card_insert_of_notMem hzX']
    · rw [Finset.card_insert_of_notMem (fun h => hxU (Finset.mem_of_mem_erase h)),
        Finset.card_erase_add_one hzU]
      exact hUs
    · exact hVs

/-- The three-color base uses the one-residual-color contradiction after
producing a nearly equitable coloring with an accessible full class. -/
theorem Minimal.three_state (hm : Minimal 3 s F) : Nonempty (State F 3 s) := by
  classical
  obtain ⟨f,a,c,hac,hf⟩ := hm.nearly_equitable
  have hchoose : ∀ a c : Fin 3, ∃ b : Fin 3, b ≠ a ∧ b ≠ c := by decide
  have hb := hchoose a c
  obtain ⟨b,hba,hbc⟩ := hb
  let X := fiber f a
  let Y := fiber f b
  let Z := fiber f c
  have hc (i : Fin 3) := (FiniteGraph.colorClassSize_eq_fiber f i).symm
  have hXc : X.card + 1 = s := by simpa [X,hc,hac] using hf a
  have hYc : Y.card = s := by simpa [Y,hc,hba,hbc] using hf b
  have hZc : Z.card = s+1 := by simpa [Z,hc,hac.symm] using hf c
  have hmem (i : Fin 3) (v : F.Vertex) : v ∈ fiber f i ↔ f v = i := by simp [fiber]
  have hind (i : Fin 3) : Independent F (fiber f i) := by
    intro v hv w hw ha
    exact f.valid ha (((hmem i v).mp hv).trans ((hmem i w).mp hw).symm)
  have hdis (i j : Fin 3) (h : i ≠ j) : Disjoint (fiber f i) (fiber f j) :=
    Finset.disjoint_left.mpr (fun v hv hw => h
      (((hmem i v).mp hv).symm.trans ((hmem j v).mp hw)))
  have hcover : X ∪ Y ∪ Z = Finset.univ := by
    ext v
    simp only [Finset.mem_univ,iff_true,Finset.mem_union,X,Y,Z,fiber,Finset.mem_filter,true_and]
    have h : ∀ a b c i : Fin 3, a ≠ b → b ≠ c → a ≠ c → (i=a ∨ i=b) ∨ i=c := by decide
    exact h a b c (f v) hba.symm hbc hac
  exact three_state_of_nearly hm X Y Z (hind a) (hind b) (hind c)
    (hdis a b hba.symm) (hdis a c hac) (hdis b c hbc) hcover hXc hYc hZc

end
end ChenLihWu.Certificate
