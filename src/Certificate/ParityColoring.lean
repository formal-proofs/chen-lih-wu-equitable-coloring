module

public import Certificate.AccessBasics
public import Certificate.ColoringGlue

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

/-- A proper coloring of the vertices in its named classes. -/
structure ClassPartition (F : FiniteGraph) (k : ℕ) where
  cls : Fin k → Finset F.Vertex
  independent : ∀ c, Independent F (cls c)
  disjoint : ∀ {c d}, c ≠ d → Disjoint (cls c) (cls d)

namespace ClassPartition

variable {F : FiniteGraph} {k s : ℕ} (P : ClassPartition F k)

def used : Finset F.Vertex := Finset.univ.biUnion P.cls

theorem mem_used (v : F.Vertex) : v ∈ P.used ↔ ∃ c, v ∈ P.cls c := by simp [used]

theorem cls_sub_used (c : Fin k) : P.cls c ⊆ P.used := fun v hv => (P.mem_used v).mpr ⟨c,hv⟩

def ofColoring (f : F.graph.Coloring (Fin k)) : ClassPartition F k := {
  cls := fiber f
  independent := fun c v hv w hw ha => f.valid ha (by
    have h₁ : f v = c := by simpa [fiber] using hv
    have h₂ : f w = c := by simpa [fiber] using hw
    exact h₁.trans h₂.symm)
  disjoint := fun {i j} h => Finset.disjoint_left.mpr fun v hv hw => by
    have h₁ : f v = i := by simpa [fiber] using hv
    have h₂ : f v = j := by simpa [fiber] using hw
    exact h (h₁.symm.trans h₂) }

theorem ofColoring_used (f : F.graph.Coloring (Fin k)) : (ofColoring f).used = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro v
  exact (mem_used _ _).mpr ⟨f v,by simp [ofColoring,fiber]⟩

def erase (v : F.Vertex) : ClassPartition F k := {
  cls := fun c => (P.cls c).erase v
  independent := fun c x hx y hy => P.independent c x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
  disjoint := fun h => (P.disjoint h).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) }

theorem erase_used (v : F.Vertex) : (P.erase v).used = P.used.erase v := by
  ext w
  rw [mem_used,Finset.mem_erase,mem_used]
  simp only [erase,Finset.mem_erase]
  exact ⟨fun ⟨i,hv,hi⟩ => ⟨hv,i,hi⟩,fun ⟨hv,i,hi⟩ => ⟨i,hv,hi⟩⟩

theorem toAlmost (y : F.Vertex) (a : Fin k) (hu : P.used = Finset.univ.erase y)
    (hs : ∀ c, (P.cls c).card = if c = a then s-1 else s) :
    ∃ φ : Almost F k s, φ.small = a ∧ φ.cls = P.cls ∧ φ.uncolored = y := by
  classical
  have hused (v : F.Vertex) (hv : v ≠ y) : ∃ c, v ∈ P.cls c :=
    (P.mem_used v).mp (hu.symm ▸ Finset.mem_erase.mpr ⟨hv,Finset.mem_univ _⟩)
  let f (v : F.Vertex) : Option (Fin k) :=
    if hv : v ≠ y then some (hused v hv).choose else none
  have hcol (v : F.Vertex) (i : Fin k) : f v = some i ↔ v ∈ P.cls i := by
    by_cases hv : v ≠ y
    · simp only [f,dite_eq_left hv]
      constructor
      · exact fun he => Option.some.inj he ▸ (hused v hv).choose_spec
      · intro h
        congr 1
        by_contra hn
        exact Finset.disjoint_left.mp (P.disjoint hn) (hused v hv).choose_spec h
    · have hvy : v = y := not_not.mp hv
      simp only [f,dite_eq_right hv]
      constructor
      · intro h
        cases h
      · intro h
        exact ((Finset.mem_erase.mp (hu ▸ P.cls_sub_used i h)).1 hvy).elim
  have hf (i : Fin k) : fiber f (some i) = P.cls i := by
    ext v
    simpa [fiber] using hcol v i
  let φ : Almost F k s := {
    color := f
    uncolored := y
    small := a
    uncolored_iff := by intro v; by_cases hv : v = y <;> simp [f,hv]
    proper := fun v w c h hv hw => P.independent c v ((hcol v c).mp hv) w ((hcol w c).mp hw) h
    sizes := fun c => (congrArg Finset.card (hf c)).trans (hs c) }
  exact ⟨φ,rfl,funext hf,rfl⟩

theorem coloring (hcover : P.used = Finset.univ) :
    ∃ f : F.graph.Coloring (Fin k), ∀ v c, f v = c ↔ v ∈ P.cls c := by
  classical
  have hcol (v : F.Vertex) : ∃ c, v ∈ P.cls c := (P.mem_used v).mp (hcover.symm ▸ Finset.mem_univ _)
  let f (v : F.Vertex) := (hcol v).choose
  have hf (v : F.Vertex) : v ∈ P.cls (f v) := (hcol v).choose_spec
  let col : F.graph.Coloring (Fin k) := SimpleGraph.Coloring.mk f
    (fun {v w} h he => P.independent _ v (hf v) w (he.symm ▸ hf w) h)
  have hmem (v : F.Vertex) (c : Fin k) : f v = c ↔ v ∈ P.cls c :=
    ⟨fun h => h ▸ hf v,fun h => by
      by_contra he
      exact Finset.disjoint_left.mp (P.disjoint he) (hf v) h⟩
  exact ⟨col,hmem⟩

theorem induced_equitable {X : Finset F.Vertex} (hcover : P.used = X)
    (hs : ∀ c, (P.cls c).card = s) : (F.induced X).Equitable k := by
  obtain ⟨f, hcount⟩ := coloring_of_classes P.cls (fun c => hcover ▸ P.cls_sub_used c)
    (fun v hv => (P.mem_used v).mp (hcover.symm ▸ hv)) (fun h => P.disjoint h) P.independent
  have hsize (c : Fin k) : colorClassSize f c = s := by
    unfold colorClassSize
    rw [← Nat.card_eq_fintype_card]
    exact (hcount c).trans (hs c)
  exact ⟨f, fun c d => by rw [hsize, hsize]; omega⟩

theorem equitable (hcover : P.used = Finset.univ) (hs : ∀ c, (P.cls c).card = s) : F.Equitable k := by
  obtain ⟨col,hmem⟩ := P.coloring hcover
  have hcount (c : Fin k) : colorClassSize col c = s := by
    let E : {v // col v = c} ≃ ↥(P.cls c) := {
      toFun v := ⟨v.val,(hmem _ _).mp v.property⟩
      invFun v := ⟨v.val,(hmem _ _).mpr v.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    change Fintype.card {v // col v = c} = s
    rw [Fintype.card_congr E,Fintype.card_coe,hs]
  exact ⟨col,fun c d => by rw [hcount,hcount]; omega⟩

/-- Replace two classes by a new independent partition of their union. -/
def replacePair (a b : Fin k) (hab : a ≠ b) (L R : Finset F.Vertex)
    (hd : Disjoint L R) (hL : Independent F L) (hR : Independent F R)
    (hunion : L ∪ R = P.cls a ∪ P.cls b) : ClassPartition F k := by
  classical
  let f (c : Fin k) := if c = a then L else if c = b then R else P.cls c
  have hsubL : L ⊆ P.cls a ∪ P.cls b := hunion ▸ Finset.subset_union_left
  have hsubR : R ⊆ P.cls a ∪ P.cls b := hunion ▸ Finset.subset_union_right
  have hother (c : Fin k) (hca : c ≠ a) (hcb : c ≠ b) : Disjoint (P.cls a ∪ P.cls b) (P.cls c) :=
    Finset.disjoint_union_left.mpr ⟨P.disjoint hca.symm,P.disjoint hcb.symm⟩
  refine ⟨f,?_,?_⟩
  · intro c
    by_cases ha : c = a
    · simpa [f,ha] using hL
    by_cases hb : c = b
    · simpa [f,ha,hb,hab.symm] using hR
    · simpa [f,ha,hb] using P.independent c
  · intro c d hcd
    by_cases hca : c = a
    · have hda : d ≠ a := fun he => hcd (hca.trans he.symm)
      by_cases hdb : d = b
      · simpa [f,hca,hda,hdb,hab.symm] using hd
      · simpa [f,hca,hda,hdb] using (hother d hda hdb).mono_left hsubL
    by_cases hcb : c = b
    · have hdb : d ≠ b := fun he => hcd (hcb.trans he.symm)
      by_cases hda : d = a
      · simpa [f,hca,hcb,hda,hab.symm] using hd.symm
      · simpa [f,hca,hcb,hda,hdb,hab.symm] using (hother d hda hdb).mono_left hsubR
    by_cases hda : d = a
    · simpa [f,hca,hcb,hda] using ((hother c hca hcb).mono_left hsubL).symm
    by_cases hdb : d = b
    · simpa [f,hca,hcb,hda,hdb,hab.symm] using ((hother c hca hcb).mono_left hsubR).symm
    · simpa [f,hca,hcb,hda,hdb] using P.disjoint hcd

theorem replacePair_cls (a b hab L R hd hL hR hunion) (c : Fin k) :
    (P.replacePair a b hab L R hd hL hR hunion).cls c =
      if c = a then L else if c = b then R else P.cls c := rfl

theorem replacePair_used (a b hab L R hd hL hR hunion) :
    (P.replacePair a b hab L R hd hL hR hunion).used = P.used := by
  classical
  ext v
  rw [mem_used,mem_used]
  constructor
  · rintro ⟨c,hc⟩
    rw [replacePair_cls] at hc
    by_cases ha : c = a
    · have hv : v ∈ P.cls a ∪ P.cls b := hunion ▸ Finset.mem_union_left R (by simpa [ha] using hc)
      exact (Finset.mem_union.mp hv).elim (fun h => ⟨a,h⟩) (fun h => ⟨b,h⟩)
    by_cases hb : c = b
    · have hv : v ∈ P.cls a ∪ P.cls b := hunion ▸ Finset.mem_union_right L
        (by simpa [ha,hb,hab.symm] using hc)
      exact (Finset.mem_union.mp hv).elim (fun h => ⟨a,h⟩) (fun h => ⟨b,h⟩)
    · exact ⟨c,by simpa [ha,hb] using hc⟩
  · rintro ⟨c,hc⟩
    by_cases ha : c = a
    · have hv : v ∈ L ∪ R := hunion.symm ▸ Finset.mem_union_left (P.cls b) (ha ▸ hc)
      rcases Finset.mem_union.mp hv with h | h
      · exact ⟨a,by simpa [replacePair_cls] using h⟩
      · exact ⟨b,by simpa [replacePair_cls,hab.symm] using h⟩
    by_cases hb : c = b
    · have hv : v ∈ L ∪ R := hunion.symm ▸ Finset.mem_union_right (P.cls a) (hb ▸ hc)
      rcases Finset.mem_union.mp hv with h | h
      · exact ⟨a,by simpa [replacePair_cls] using h⟩
      · exact ⟨b,by simpa [replacePair_cls,hab.symm] using h⟩
    · exact ⟨c,by simpa [replacePair_cls,ha,hb] using hc⟩

/-- Swap the two shores of a component whose cross edges stay inside it. -/
theorem swap_sets {a b : Fin k} (hab : a ≠ b) {X Y : Finset F.Vertex}
    (hX : X ⊆ P.cls a) (hY : Y ⊆ P.cls b)
    (hmX : ∀ x ∈ X, ∀ y ∈ P.cls b \ Y, ¬ F.graph.Adj x y)
    (hmY : ∀ y ∈ Y, ∀ x ∈ P.cls a \ X, ¬ F.graph.Adj y x) :
    ∃ Q : ClassPartition F k, Q.used = P.used ∧
      Q.cls a = (P.cls a \ X) ∪ Y ∧ Q.cls b = (P.cls b \ Y) ∪ X ∧
      ∀ c, c ≠ a → c ≠ b → Q.cls c = P.cls c := by
  classical
  let L := (P.cls a \ X) ∪ Y
  let R := (P.cls b \ Y) ∪ X
  have hd := P.disjoint hab
  have hdis : Disjoint L R := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨
      hd.mono Finset.sdiff_subset Finset.sdiff_subset,
      Finset.disjoint_left.mpr (fun _ h h' => (Finset.mem_sdiff.mp h).2 h')⟩,
      Finset.disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr (fun _ h h' =>
        (Finset.mem_sdiff.mp h').2 h),(hd.mono hX hY).symm⟩⟩
  have hL : Independent F L := Independent.union
    (fun x hx y hy => P.independent a x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1)
    (fun x hx y hy => P.independent b x (hY hx) y (hY hy)) (fun x hx y hy ha => hmY y hy x hx ha.symm)
  have hR : Independent F R := Independent.union
    (fun x hx y hy => P.independent b x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1)
    (fun x hx y hy => P.independent a x (hX hx) y (hX hy)) (fun x hx y hy ha => hmX y hy x hx ha.symm)
  have he : L ∪ R = P.cls a ∪ P.cls b := by
    ext v
    have hXv : v ∈ X → v ∈ P.cls a := @hX v
    have hYv : v ∈ Y → v ∈ P.cls b := @hY v
    simp only [L,R,Finset.mem_union,Finset.mem_sdiff]
    tauto
  let Q := P.replacePair a b hab L R hdis hL hR he
  exact ⟨Q,P.replacePair_used a b hab L R hdis hL hR he,by simp [Q,replacePair_cls,L],
    by simp [Q,replacePair_cls,R,hab.symm],fun c hca hcb => by simp [Q,replacePair_cls,hca,hcb]⟩

/-- Moving one vertex exchanges its singleton with the empty set in the other class. -/
theorem move_vertex {a b : Fin k} {v : F.Vertex} (hab : a ≠ b) (hv : v ∈ P.cls a)
    (hm : ∀ z ∈ P.cls b, ¬ F.graph.Adj v z) :
    ∃ Q : ClassPartition F k, Q.used = P.used ∧
      Q.cls a = (P.cls a).erase v ∧ Q.cls b = insert v (P.cls b) ∧
      ∀ c, c ≠ a → c ≠ b → Q.cls c = P.cls c := by
  obtain ⟨Q, hQ, ha, hb, hrest⟩ := P.swap_sets (X := {v}) (Y := ∅) hab
    (Finset.singleton_subset_iff.mpr hv) (Finset.empty_subset _)
    (by simpa using hm) (by simp)
  exact ⟨Q, hQ, by simpa [Finset.sdiff_singleton_eq_erase] using ha, by simpa using hb, hrest⟩

theorem add_set (c : Fin k) (L : Finset F.Vertex) (hd : Disjoint L P.used) (hi : Independent F L)
    (hm : ∀ x ∈ L, ∀ y ∈ P.cls c, ¬ F.graph.Adj x y) :
    ∃ Q : ClassPartition F k, Q.used = P.used ∪ L ∧ Q.cls c = L ∪ P.cls c ∧
      ∀ d, d ≠ c → Q.cls d = P.cls d := by
  classical
  let f (d : Fin k) := if d = c then L ∪ P.cls d else P.cls d
  have hD (d : Fin k) : Disjoint L (P.cls d) := hd.mono_right (P.cls_sub_used d)
  let Q : ClassPartition F k := {
    cls := f
    independent := fun d => by
      by_cases he : d = c
      · subst d
        simpa [f] using Independent.union hi (P.independent c) hm
      · simpa [f,he] using P.independent d
    disjoint := fun {d e} hde => by
      by_cases he : d = c
      · subst d
        simpa [f,hde.symm] using Finset.disjoint_union_left.mpr ⟨hD e,P.disjoint hde⟩
      by_cases hf : e = c
      · subst e
        simpa [f,he] using Finset.disjoint_union_right.mpr ⟨(hD d).symm,P.disjoint hde⟩
      · simpa [f,he,hf] using P.disjoint hde }
  refine ⟨Q,?_,by simp [Q,f],fun d hd => by simp [Q,f,hd]⟩
  ext v
  rw [Q.mem_used,Finset.mem_union,P.mem_used]
  constructor
  · rintro ⟨d,hv⟩
    change v ∈ f d at hv
    by_cases he : d = c
    · simp only [f,ite_eq_left he,Finset.mem_union] at hv
      exact hv.elim Or.inr (fun h => Or.inl ⟨d,h⟩)
    · exact Or.inl ⟨d,by simpa [f,he] using hv⟩
  · rintro (⟨d,hv⟩ | hv)
    · refine ⟨d,?_⟩
      change v ∈ f d
      by_cases he : d = c
      · simp only [f,ite_eq_left he]
        exact Finset.mem_union_right _ hv
      · simpa [f,he] using hv
    · exact ⟨c,by change v ∈ f c; simp [f,hv]⟩

/-- Allocate one shore according to the required class sizes. -/
private theorem allocate (L : Finset F.Vertex) (n : Fin k → ℕ)
    (h : L.card = ∑ c, n c) :
    ∃ K : Fin k → Finset F.Vertex, (∀ c, K c ⊆ L) ∧ (∀ c, (K c).card = n c) ∧
      (∀ {c d}, c ≠ d → Disjoint (K c) (K d)) ∧ ∀ v ∈ L, ∃ c, v ∈ K c := by
  classical
  let E : ↥L ≃ (Σ c : Fin k, Fin (n c)) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,Fintype.card_sigma,h]
    simp)
  let f (c : Fin k) (j : Fin (n c)) := (E.symm ⟨c,j⟩).val
  let K (c : Fin k) : Finset F.Vertex := Finset.univ.image (f c)
  have he (c d : Fin k) (j : Fin (n c)) (l : Fin (n d)) (hf : f c j = f d l) :
      (⟨c,j⟩ : Σ c : Fin k, Fin (n c)) = ⟨d,l⟩ := E.symm.injective (Subtype.ext hf)
  refine ⟨K,?_,?_,?_,?_⟩
  · intro c v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact (E.symm ⟨c,j⟩).property
  · intro c
    have hi : Function.Injective (f c) := fun j l hf => by
      have h := he c c j l hf
      cases h
      rfl
    change (Finset.univ.image (f c)).card = _
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]
  · intro c d hcd
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hw
    exact hcd (congrArg Sigma.fst (he c d j l hl.symm))
  · intro v hv
    let u : ↥L := ⟨v,hv⟩
    rcases hh : E u with ⟨c,j⟩
    refine ⟨c,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,?_⟩⟩
    have he := E.symm_apply_apply u
    rw [hh] at he
    exact congrArg Subtype.val he

theorem fill_shore (L : Finset F.Vertex) (n : Fin k → ℕ) (hs : L.card = ∑ c, n c)
    (hd : Disjoint L P.used) (hi : Independent F L)
    (hm : ∀ c, n c ≠ 0 → ∀ x ∈ L, ∀ y ∈ P.cls c, ¬ F.graph.Adj x y) :
    ∃ Q : ClassPartition F k, Q.used = P.used ∪ L ∧
      (∀ c, (Q.cls c).card = (P.cls c).card + n c) ∧
      (∀ c, Q.cls c ⊆ P.cls c ∪ L) ∧ (∀ c, n c = 0 → Q.cls c = P.cls c) := by
  classical
  obtain ⟨K,hK,hKc,hKD,hcover⟩ := allocate L n hs
  have hD (c d : Fin k) : Disjoint (K c) (P.cls d) := hd.mono (hK c) (P.cls_sub_used d)
  let Q : ClassPartition F k := {
    cls := fun c => P.cls c ∪ K c
    independent := fun c => Independent.union (P.independent c)
      (fun x hx y hy => hi x (hK c hx) y (hK c hy)) (fun x hx y hy ha => by
        have hp := Finset.card_pos.mpr ⟨y,hy⟩
        rw [hKc] at hp
        exact hm c (by omega) y (hK c hy) x hx ha.symm)
    disjoint := fun {c d} hcd => Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨P.disjoint hcd,(hD d c).symm⟩,
        Finset.disjoint_union_right.mpr ⟨hD c d,hKD hcd⟩⟩ }
  refine ⟨Q,?_,?_,fun c => Finset.union_subset_union (Finset.Subset.refl _) (hK c),?_⟩
  · ext v
    rw [Q.mem_used,Finset.mem_union,P.mem_used]
    constructor
    · rintro ⟨c,hc⟩
      exact (Finset.mem_union.mp hc).elim (fun h => Or.inl ⟨c,h⟩) (fun h => Or.inr (hK c h))
    · rintro (⟨c,hc⟩ | hl)
      · exact ⟨c,Finset.mem_union_left _ hc⟩
      · obtain ⟨c,hc⟩ := hcover v hl
        exact ⟨c,Finset.mem_union_right _ hc⟩
  · intro c
    change (P.cls c ∪ K c).card = _
    rw [Finset.card_union_of_disjoint (hD c c).symm,hKc]
  · intro c hc
    have he : K c = ∅ := Finset.card_eq_zero.mp ((hKc c).trans hc)
    change P.cls c ∪ K c = _
    rw [he,Finset.union_empty]

/-- Extend a partial coloring by assigning two independent shores to disjoint sets of colors. -/
private theorem fill_shores (L R : Finset F.Vertex) (n m : Fin k → ℕ)
    (hL : L.card = ∑ c, n c) (hR : R.card = ∑ c, m c)
    (hfresh : Disjoint P.used (L ∪ R)) (hd : Disjoint L R)
    (hiL : Independent F L) (hiR : Independent F R)
    (hmL : ∀ c, n c ≠ 0 → ∀ x ∈ L, ∀ y ∈ P.cls c, ¬ F.graph.Adj x y)
    (hmR : ∀ c, m c ≠ 0 → ∀ x ∈ R, ∀ y ∈ P.cls c, ¬ F.graph.Adj x y)
    (hsplit : ∀ c, m c ≠ 0 → n c = 0) :
    ∃ Q : ClassPartition F k, Q.used = P.used ∪ (L ∪ R) ∧
      ∀ c, (Q.cls c).card = (P.cls c).card + n c + m c := by
  obtain ⟨hdL, hdR⟩ := Finset.disjoint_union_right.mp hfresh
  obtain ⟨Q, hQ, hQc, _, hQunchanged⟩ := P.fill_shore L n hL hdL.symm hiL hmL
  have hnew : Disjoint R Q.used := hQ ▸ Finset.disjoint_union_right.mpr ⟨hdR.symm, hd.symm⟩
  obtain ⟨V, hV, hVc, _, _⟩ := Q.fill_shore R m hR hnew hiR fun c hc x hx y hy =>
    hmR c hc x hx y ((hQunchanged c (hsplit c hc)) ▸ hy)
  exact ⟨V, by rw [hV, hQ, Finset.union_assoc], fun c => by rw [hVc, hQc]⟩

theorem add_from_shore (L R X : Finset F.Vertex) (c : Fin k)
    (hX : X ⊆ L) (hi : Independent F L) (hd : Disjoint L R)
    (hu : P.used = Finset.univ \ (L ∪ R))
    (hm : ∀ x ∈ X, ∀ z ∈ P.cls c, ¬ F.graph.Adj x z) :
    ∃ Q : ClassPartition F k, Q.used = Finset.univ \ ((L \ X) ∪ R) ∧
      Q.cls c = X ∪ P.cls c ∧ (Q.cls c).card = X.card + (P.cls c).card ∧
      ∀ d, d ≠ c → Q.cls d = P.cls d := by
  classical
  have hdX : Disjoint X P.used := Finset.disjoint_left.mpr fun v hv hp =>
    (Finset.mem_sdiff.mp (hu ▸ hp)).2 (Finset.mem_union_left _ (hX hv))
  obtain ⟨Q,hQ,hc,hother⟩ := P.add_set c X hdX (fun u hu v hv => hi u (hX hu) v (hX hv)) hm
  refine ⟨Q,?_,hc,?_,hother⟩
  · rw [hQ,hu]
    ext v
    by_cases hv : v ∈ X
    · have hvR : v ∉ R := fun h => Finset.disjoint_left.mp hd (hX hv) h
      simp [hv,hvR]
    · simp [hv]
  · rw [hc,Finset.card_union_of_disjoint (hdX.mono_right (P.cls_sub_used c))]

/-- Add a same-shore pair to each selected color, using every vertex of the two even shores. -/
theorem fill_pairs (L R : Finset F.Vertex) (I : Finset (Fin k))
    (hfresh : Disjoint P.used (L ∪ R)) (hd : Disjoint L R)
    (hiL : Independent F L) (hiR : Independent F R)
    (hL : Even L.card) (hR : Even R.card) (hcount : L.card + R.card = 2 * I.card)
    (hm : ∀ c ∈ I, ∀ x ∈ L ∪ R, ∀ y ∈ P.cls c, ¬ F.graph.Adj x y) :
    ∃ Q : ClassPartition F k, Q.used = P.used ∪ (L ∪ R) ∧
      ∀ c, (Q.cls c).card = (P.cls c).card + (if c ∈ I then 2 else 0) := by
  classical
  obtain ⟨l, hl⟩ := hL
  obtain ⟨r, hr⟩ := hR
  obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq (show l ≤ I.card by omega)
  let K := I \ J
  have hKc : K.card = r := by
    have h : K.card + J.card = I.card := Finset.card_sdiff_add_card_eq_card hJ
    omega
  let quota (S : Finset (Fin k)) (c : Fin k) := if c ∈ S then 2 else 0
  have total (S : Finset (Fin k)) : ∑ c, quota S c = S.card * 2 := by
    simp only [quota, ← Finset.sum_filter]
    simp
  have mem {S : Finset (Fin k)} {c : Fin k} (hc : quota S c ≠ 0) : c ∈ S := by
    by_contra h
    exact hc (ite_eq_right h)
  obtain ⟨Q, hQ, hc⟩ := P.fill_shores L R (quota J) (quota K)
    (by rw [total, hJc]; omega) (by rw [total, hKc]; omega) hfresh hd hiL hiR
    (fun c hn x hx => hm c (hJ (mem hn)) x (Finset.mem_union_left _ hx))
    (fun c hn x hx => hm c (Finset.mem_sdiff.mp (mem hn)).1 x (Finset.mem_union_right _ hx))
    (fun _ hn => ite_eq_right (Finset.mem_sdiff.mp (mem hn)).2)
  refine ⟨Q, hQ, fun c => ?_⟩
  by_cases hj : c ∈ J
  · simpa [quota, K, hj, hJ hj] using hc c
  · by_cases hi : c ∈ I <;> simpa [quota, K, hj, hi] using hc c

/-- Once both remaining shores have even size, their pairs complete the coloring. -/
theorem finish_pairs (L R : Finset F.Vertex) (I : Finset (Fin k))
    (hu : P.used = Finset.univ \ (L ∪ R)) (hd : Disjoint L R)
    (hiL : Independent F L) (hiR : Independent F R)
    (hL : Even L.card) (hR : Even R.card) (hcount : L.card + R.card = 2 * I.card)
    (hm : ∀ c ∈ I, ∀ x ∈ L ∪ R, ∀ y ∈ P.cls c, ¬ F.graph.Adj x y)
    (hs : ∀ c, (P.cls c).card + (if c ∈ I then 2 else 0) = s) : F.Equitable k := by
  obtain ⟨Q, hQ, hsize⟩ := P.fill_pairs L R I (hu ▸ Finset.disjoint_sdiff.symm) hd hiL hiR hL hR hcount hm
  exact Q.equitable (by rw [hQ, hu]; simp) fun c => (hsize c).trans (hs c)

/-- Lemma 5.1(A2), after the first biclique vertex has been colored. -/
theorem finish_small (p : ℕ) (hp : Odd p) (L R : Finset F.Vertex) (I : Finset (Fin k)) (j : Fin k)
    (hu : P.used = Finset.univ \ (L ∪ R)) (hd : Disjoint L R)
    (hiL : Independent F L) (hiR : Independent F R)
    (hL : L.card = p - 1) (hR : R.card = p) (hI : I.card = p - 1) (hj : j ∉ I)
    (hs : ∀ c, (P.cls c).card + (if c = j then 1 else if c ∈ I then 2 else 0) = s)
    (hm : ∀ c ∈ I, ∀ x ∈ L ∪ R, ∀ y ∈ P.cls c, ¬ F.graph.Adj x y)
    {z : F.Vertex} (hz : z ∈ R) (hzj : ∀ y ∈ P.cls j, ¬ F.graph.Adj z y) : F.Equitable k := by
  classical
  have hX : ({z} : Finset F.Vertex) ⊆ R := Finset.singleton_subset_iff.mpr hz
  have hU : P.used = Finset.univ \ (R ∪ L) := by rw [Finset.union_comm,← hu]
  obtain ⟨Q,hQ,_,hc,hother⟩ := P.add_from_shore R L {z} j hX hiR hd.symm hU
    (fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hzj)
  have hR' : (R \ {z}).card = p - 1 := by
    rw [Finset.card_sdiff_of_subset hX,Finset.card_singleton,hR]
  have heven : Even (p - 1) := by
    obtain ⟨n,hn⟩ := hp
    exact ⟨n,by omega⟩
  refine Q.finish_pairs (s := s) (R \ {z}) L I hQ (hd.symm.mono_left Finset.sdiff_subset)
    (fun u hu v hv => hiR u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1) hiL
    (hR'.symm ▸ heven) (hL.symm ▸ heven) (by omega) ?_ ?_
  · intro c hi x hx y hy
    have hcj : c ≠ j := fun h => hj (h ▸ hi)
    rw [hother c hcj] at hy
    exact hm c hi x ((Finset.mem_union.mp hx).elim
      (fun h => Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1) (Finset.mem_union_left _)) y hy
  · intro c
    by_cases he : c = j
    · subst c
      rw [hc,ite_eq_right hj,Finset.card_singleton]
      have hh : (P.cls j).card + 1 = s := by simpa using hs j
      omega
    · rw [hother c he]
      simpa [he] using hs c

/-- Lemma 5.1(A1), with a triple assigned to the class made short. -/
theorem finish_short (p : ℕ) (hp : Odd p) (hp₃ : 3 ≤ p)
    (L R : Finset F.Vertex) (I : Finset (Fin k)) (i j : Fin k) (hij : i ≠ j)
    (hu : P.used = Finset.univ \ (L ∪ R)) (hd : Disjoint L R)
    (hiL : Independent F L) (hiR : Independent F R)
    (hL : L.card = p) (hR : R.card = p) (hI : I.card = p - 2) (hi : i ∉ I) (hj : j ∉ I)
    (hs : ∀ c, (P.cls c).card + (if c = i then 3 else if c = j then 1 else if c ∈ I then 2 else 0) = s)
    (hm : ∀ c, (c = i ∨ c = j ∨ c ∈ I) → ∀ x ∈ L ∪ R, ∀ y ∈ P.cls c, ¬ F.graph.Adj x y) :
    F.Equitable k := by
  classical
  obtain ⟨X,hX,hXc⟩ := Finset.exists_subset_card_eq (show 3 ≤ L.card by omega)
  obtain ⟨Q,hQ,_,hiQ,hrest⟩ := P.add_from_shore L R X i hX hiL hd hu
    (fun x hx => hm i (Or.inl rfl) x (Finset.mem_union_left _ (hX hx)))
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  have hX' : ({z} : Finset F.Vertex) ⊆ R := Finset.singleton_subset_iff.mpr hz
  have hU : Q.used = Finset.univ \ (R ∪ (L \ X)) := by rw [Finset.union_comm,← hQ]
  obtain ⟨V,hV,_,hjV,hrest'⟩ := Q.add_from_shore R (L \ X) {z} j hX' hiR
    (hd.symm.mono_right Finset.sdiff_subset) hU (fun x hx y hy =>
      hm j (Or.inr (Or.inl rfl)) x (Finset.mem_union_right _ (hX' hx)) y (hrest j hij.symm ▸ hy))
  have hR' : (R \ {z}).card = p - 1 := by rw [Finset.card_sdiff_of_subset hX',Finset.card_singleton,hR]
  have hL' : (L \ X).card = p - 3 := by rw [Finset.card_sdiff_of_subset hX,hL,hXc]
  obtain ⟨n,hn⟩ := hp
  have heL : Even (p - 3) := ⟨n - 1,by omega⟩
  have heR : Even (p - 1) := ⟨n,by omega⟩
  refine V.finish_pairs (s := s) (R \ {z}) (L \ X) I hV (hd.symm.mono Finset.sdiff_subset Finset.sdiff_subset)
    (fun u hu v hv => hiR u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1)
    (fun u hu v hv => hiL u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1)
    (hR'.symm ▸ heR) (hL'.symm ▸ heL) (by omega) ?_ ?_
  · intro c hc x hx y hy
    have hci : c ≠ i := fun h => hi (h ▸ hc)
    have hcj : c ≠ j := fun h => hj (h ▸ hc)
    rw [hrest' c hcj,hrest c hci] at hy
    exact hm c (Or.inr (Or.inr hc)) x ((Finset.mem_union.mp hx).elim
      (fun h => Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1)
      (fun h => Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1)) y hy
  · intro c
    by_cases hci : c = i
    · subst c
      rw [hrest' _ hij,hiQ,hXc,ite_eq_right hi]
      have h : (P.cls i).card + 3 = s := by simpa using hs i
      omega
    by_cases hcj : c = j
    · subst c
      rw [hjV,hrest j hij.symm,Finset.card_singleton,ite_eq_right hj]
      have h : (P.cls j).card + 1 = s := by simpa [hij.symm] using hs j
      omega
    · rw [hrest' c hcj,hrest c hci]
      simpa [hci,hcj] using hs c

end ClassPartition

end
end ChenLihWu.Certificate
