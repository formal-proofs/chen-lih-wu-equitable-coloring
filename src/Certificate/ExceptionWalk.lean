module

public import Certificate.ResidualPartition

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open SimpleGraph

variable {F : FiniteGraph} {k s p : ℕ}

structure BicliqueOn (F : FiniteGraph) (p : ℕ) (Q : Finset F.Vertex) where
  left : Finset F.Vertex
  right : Finset F.Vertex
  cover : left ∪ right = Q
  disjoint : Disjoint left right
  left_card : left.card = p
  right_card : right.card = p
  left_independent : Independent F left
  right_independent : Independent F right
  cross : ∀ x ∈ left, ∀ y ∈ right, F.graph.Adj x y

namespace BicliqueOn

variable {Q : Finset F.Vertex}

def swap (K : BicliqueOn F p Q) : BicliqueOn F p Q :=
  ⟨K.right,K.left,(Finset.union_comm _ _).trans K.cover,K.disjoint.symm,K.right_card,
    K.left_card,K.right_independent,K.left_independent,fun x hx y hy => (K.cross y hy x hx).symm⟩

theorem left_sub (K : BicliqueOn F p Q) : K.left ⊆ Q := fun _ h => K.cover ▸ Finset.mem_union_left _ h

theorem right_sub (K : BicliqueOn F p Q) : K.right ⊆ Q := fun _ h => K.cover ▸ Finset.mem_union_right _ h

theorem neighbors_eq_right (K : BicliqueOn F p Q) {v : F.Vertex} (hv : v ∈ K.left) :
    neighbors F Q v = K.right := by
  ext w
  constructor
  · intro h
    obtain ⟨hw,ha⟩ := Finset.mem_filter.mp h
    rw [← K.cover] at hw
    exact (Finset.mem_union.mp hw).resolve_left (fun h => K.left_independent v hv w h ha)
  · exact fun h => Finset.mem_filter.mpr ⟨K.right_sub h,K.cross v hv w h⟩

theorem exists_left (K : BicliqueOn F p Q) {y : F.Vertex} (hy : y ∈ Q) :
    ∃ K' : BicliqueOn F p Q, y ∈ K'.left := by
  rw [← K.cover] at hy
  rcases Finset.mem_union.mp hy with h | h
  · exact ⟨K,h⟩
  · exact ⟨K.swap,h⟩

theorem connected_erase (K : BicliqueOn F p Q) (hp : 2 ≤ p) (y : F.Vertex) :
    ConnectedOn F (Q.erase y) := by
  classical
  have hL : 1 < K.left.card := by rw [K.left_card]; omega
  have hR : 1 < K.right.card := by rw [K.right_card]; omega
  obtain ⟨a,ha,hay⟩ := Finset.exists_mem_ne hL y
  obtain ⟨b,hb,hby⟩ := Finset.exists_mem_ne hR y
  have ha' := Finset.mem_erase.mpr ⟨hay,K.left_sub ha⟩
  have hb' := Finset.mem_erase.mpr ⟨hby,K.right_sub hb⟩
  apply ConnectedOn.of_root (a := a)
  intro v hv
  have hvQ := Finset.mem_of_mem_erase hv
  rw [← K.cover] at hvQ
  rcases Finset.mem_union.mp hvQ with hvL | hvR
  · exact (ReachOn.single ha' hb' (K.cross a ha b hb)).trans
      (ReachOn.single hb' hv (K.cross v hvL b hb).symm)
  · exact ReachOn.single ha' hv (K.cross a ha v hvR)

theorem of_iso {Q : Finset F.Vertex} (h : IsCompleteBipartiteGraph p (F.induced Q).graph) :
    Nonempty (BicliqueOn F p Q) := by
  classical
  obtain ⟨e⟩ := h
  let f : Fin p ⊕ Fin p ↪ F.Vertex :=
    ⟨fun j => (e.symm j).val,fun _ _ h => e.symm.injective (Subtype.ext h)⟩
  let l : Fin p ↪ F.Vertex := (⟨Sum.inl,Sum.inl_injective⟩ : Fin p ↪ Fin p ⊕ Fin p).trans f
  let r : Fin p ↪ F.Vertex := (⟨Sum.inr,Sum.inr_injective⟩ : Fin p ↪ Fin p ⊕ Fin p).trans f
  let L := Finset.univ.map l
  let R := Finset.univ.map r
  have hL : ∀ v ∈ L, ∃ i : Fin p, (e.symm (.inl i)).val = v := by
    intro v hv
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hv
    exact ⟨i,hi⟩
  have hR : ∀ v ∈ R, ∃ i : Fin p, (e.symm (.inr i)).val = v := by
    intro v hv
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hv
    exact ⟨i,hi⟩
  have hcover : L ∪ R = Q := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with h | h
      · obtain ⟨i,rfl⟩ := hL v h
        exact (e.symm (.inl i)).property
      · obtain ⟨i,rfl⟩ := hR v h
        exact (e.symm (.inr i)).property
    · intro hv
      let w : Q := ⟨v,hv⟩
      have hw : f (e w) = v := congrArg Subtype.val (e.symm_apply_apply w)
      rcases he : e w with i | i
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,by change f (Sum.inl i) = v; simpa only [he] using hw⟩)
      · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,by change f (Sum.inr i) = v; simpa only [he] using hw⟩)
  refine ⟨⟨L,R,hcover,?_,by simp [L],by simp [R],?_,?_,?_⟩⟩
  · apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨i,hi⟩ := hL v hv
    obtain ⟨j,hj⟩ := hR v hw
    have he : (Sum.inl i : Fin p ⊕ Fin p) = .inr j := f.injective (hi.trans hj.symm)
    cases he
  · intro v hv w hw
    obtain ⟨i,rfl⟩ := hL v hv
    obtain ⟨j,rfl⟩ := hL w hw
    intro ha
    have ha' := e.symm.map_rel_iff.mp
      (show (F.induced Q).graph.Adj (e.symm (.inl i)) (e.symm (.inl j)) from ha)
    simp at ha'
  · intro v hv w hw
    obtain ⟨i,rfl⟩ := hR v hv
    obtain ⟨j,rfl⟩ := hR w hw
    intro ha
    have ha' := e.symm.map_rel_iff.mp
      (show (F.induced Q).graph.Adj (e.symm (.inr i)) (e.symm (.inr j)) from ha)
    simp at ha'
  · intro v hv w hw
    obtain ⟨i,rfl⟩ := hL v hv
    obtain ⟨j,rfl⟩ := hR w hw
    exact e.symm.toHom.map_rel (by simp)

end BicliqueOn

namespace ResidualException

theorem shapes {Q : Finset F.Vertex} (h : ResidualException F p Q) :
    (Q.card = p+1 ∧ Clique F Q) ∨ Nonempty (BicliqueOn F p Q) := by
  exact h.imp clique_of_induced_complete (fun h => BicliqueOn.of_iso h.2)

theorem connected_erase {Q : Finset F.Vertex} (h : ResidualException F p Q)
    (hp : 2 ≤ p) (y : F.Vertex) : ConnectedOn F (Q.erase y) := by
  rcases h.shapes with ⟨_,hcl⟩ | hK
  · intro v hv w hw
    by_cases he : v = w
    · subst w
      exact ReachOn.refl
    · exact ReachOn.single hv hw (hcl v (Finset.mem_of_mem_erase hv) w (Finset.mem_of_mem_erase hw) he)
  · obtain ⟨K⟩ := hK
    exact K.connected_erase hp y

end ResidualException

/-- An extremal coloring with a minimum number of residual exceptions,
one of which admits the indicated vacancy. -/
structure ExceptionalPosition (F : FiniteGraph) (k s : ℕ) (y : F.Vertex) where
  φ : Almost F k s
  Q : Finset F.Vertex
  extremal : φ.Extremal
  accessible_ge : 3 ≤ φ.a
  residual_ge : 3 ≤ φ.b
  exceptional : Q ∈ exceptionsOn F φ.B φ.b
  site : y ∈ Q
  good : (F.induced (φ.B.erase y)).Equitable φ.b
  minimal : ∀ ψ : Almost F k s, ψ.Extremal →
    (exceptionsOn F φ.B φ.b).card ≤ (exceptionsOn F ψ.B ψ.b).card

namespace ExceptionalPosition

variable {y : F.Vertex} (P : ExceptionalPosition F k s y)

theorem component : ComponentOn F P.φ.B P.Q := (mem_exceptionsOn.mp P.exceptional).1

theorem shape : ResidualException F P.φ.b P.Q := (mem_exceptionsOn.mp P.exceptional).2

theorem seesA (hm : Minimal k s F) : (neighbors F P.φ.A y).card = P.φ.a := by
  have h := P.shape.regular y P.site
  have hs := count_neighbors_mono P.component.sub y
  have hl : P.φ.a ≤ (neighbors F P.φ.A y).card := P.φ.card_le_neighbors_A_of_sees y
    P.φ.accessible (Finset.Subset.refl _) (fun d hd =>
    P.φ.residual_sees hm y (P.component.sub P.site) d hd)
  have hd := P.φ.neighbor_partition y
  have hk := P.φ.a_add_b
  have hdeg := hm.admissible.degree_bound y
  omega

theorem neighborsB : neighbors F P.φ.B y = neighbors F P.Q y := by
  apply Finset.Subset.antisymm _ (Finset.filter_subset_filter _ P.component.sub)
  intro v hv
  obtain ⟨hv,ha⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨P.component.closed y P.site v hv ha,ha⟩

/-- View the same exceptional component from another vertex. -/
def atSite (hm : Minimal k s F) {z : F.Vertex} (hz : z ∈ P.Q) : ExceptionalPosition F k s z :=
  ⟨P.φ, P.Q, P.extremal, P.accessible_ge, P.residual_ge, P.exceptional, hz,
    exception_good_from_one hm P.residual_ge P.exceptional P.site P.good z hz, P.minimal⟩

theorem counts_eq {v : F.Vertex} (Z : ExceptionalPosition F k s v) :
    Z.φ.a = P.φ.a ∧ Z.φ.b = P.φ.b := by
  have ha := le_antisymm (P.extremal.1 Z.φ) (Z.extremal.1 P.φ)
  exact ⟨ha, by simp [Almost.b, ha]⟩

theorem moveA (hm : Minimal k s F) {x : F.Vertex} (hx : x ∈ neighbors F P.φ.A y) :
    ∃ Z : ExceptionalPosition F k s x,
      Z.φ.accessible = P.φ.accessible ∧ Z.φ.B = insert x (P.φ.B.erase y) := by
  have hy := P.component.sub P.site
  have hdeg : (neighbors F P.φ.B y).card = P.φ.b := by
    rw [P.neighborsB]
    exact P.shape.regular y P.site
  obtain ⟨ψ,he,hlabels,hB,hole⟩ := State.saturated_exchange_of_good hm P.φ
    P.extremal hy P.good hdeg hx
  have ha : ψ.a = P.φ.a := congrArg Finset.card hlabels
  have hb : ψ.b = P.φ.b := by rw [Almost.b,ha]; rfl
  have hpush := P.minimal ψ he
  rw [hB,hb] at hpush
  obtain ⟨R, hR, hxR, hcount⟩ := exception_push P.exceptional P.site (P.φ.residual_degree hm) hpush
  have hR' : R ∈ exceptionsOn F ψ.B ψ.b := by rwa [hB, hb]
  have hcount' : (exceptionsOn F ψ.B ψ.b).card = (exceptionsOn F P.φ.B P.φ.b).card := by
    simpa only [hB, hb] using hcount
  exact ⟨⟨ψ, R, he, ha.symm ▸ P.accessible_ge, hb.symm ▸ P.residual_ge, hR', hxR,
    hole ▸ ψ.equitable_at_vacancy, fun η hη => hcount'.le.trans (P.minimal η hη)⟩, hlabels, hB⟩

theorem walk (hm : Minimal k s F) {z : F.Vertex} (h : F.graph.Reachable y z) :
    ∃ Z : ExceptionalPosition F k s z, Z.φ.a = P.φ.a ∧ Z.φ.b = P.φ.b := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact ⟨P,rfl,rfl⟩
  | @cons _ x _ ha w ih =>
    obtain ⟨X⟩ : Nonempty (ExceptionalPosition F k s x) := by
      by_cases hx : x ∈ P.φ.A
      · obtain ⟨X, _⟩ := P.moveA hm (Finset.mem_filter.mpr ⟨hx, ha⟩)
        exact ⟨X⟩
      · have hxB : x ∈ P.φ.B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
        exact ⟨P.atSite hm (P.component.closed _ P.site _ hxB ha)⟩
    obtain ⟨Z, _⟩ := ih X
    exact ⟨Z, P.counts_eq Z⟩

theorem separates (hm : Minimal k s F) {x z : F.Vertex} (hx : x ∈ neighbors F P.φ.A y)
    (hz : z ∈ P.Q.erase y) : ¬ F.graph.Adj x z := by
  classical
  intro ha
  obtain ⟨Z,hlabels,hB⟩ := P.moveA hm hx
  have heb : Z.φ.b = P.φ.b := by rw [Almost.b,show Z.φ.a = P.φ.a from congrArg Finset.card hlabels]; rfl
  have hsubB : P.Q.erase y ⊆ Z.φ.B := by
    rw [hB]
    exact fun v hv => Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1,P.component.sub (Finset.mem_of_mem_erase hv)⟩)
  have hzZ := Z.component.closed x Z.site z (hsubB hz) ha
  have hsub : P.Q.erase y ⊆ Z.Q := by
    intro w hw
    have h := P.shape.connected_erase (by have := P.residual_ge; omega) y z hz w hw
    exact (h.stays hzZ (fun v hv w hw ha => Z.component.closed v hv w (hsubB hw) ha)).1
  let T := neighbors F P.φ.A y
  have hedge (v : F.Vertex) (hv : v ∈ neighbors F P.Q y) : F.graph.Adj v x := by
    obtain ⟨hvQ,hvy⟩ := Finset.mem_filter.mp hv
    have hv' : v ∈ P.Q.erase y := Finset.mem_erase.mpr ⟨hvy.ne.symm,hvQ⟩
    have hdeg := Z.shape.regular v (hsub hv')
    rw [heb] at hdeg
    have hbound := count_neighbors_mono Z.component.sub v
    rw [hdeg] at hbound
    have hyN : y ∈ neighbors F P.φ.B v :=
      Finset.mem_filter.mpr ⟨P.component.sub P.site,hvy.symm⟩
    by_contra h
    have hN : neighbors F Z.φ.B v = (neighbors F P.φ.B v).erase y := by
      ext w
      rw [hB]
      simp only [neighbors,Finset.mem_filter,Finset.mem_insert,Finset.mem_erase]
      grind
    rw [hN,Finset.card_erase_of_mem hyN] at hbound
    have hd := P.φ.residual_degree hm v (P.component.sub hvQ)
    have hp := P.residual_ge
    omega
  have shared {v w : F.Vertex} (hv : v ∈ P.Q) (hw : w ∈ P.Q) (hne : w ≠ v)
      (hxv : x ∈ neighbors F P.φ.A v) (hxw : x ∈ neighbors F P.φ.A w) :=
    State.shared_accessible_neighborhood hm P.φ P.extremal P.accessible_ge
      (P.component.sub hv) (P.component.sub hw) hne
      ((P.atSite hm hv).seesA hm) ((P.atSite hm hw).seesA hm)
      (P.atSite hm hv).good (P.atSite hm hw).good ⟨x, Finset.mem_inter.mpr ⟨hxv, hxw⟩⟩
  have contact {v : F.Vertex} (hv : v ∈ neighbors F P.Q y) : x ∈ neighbors F P.φ.A v :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hedge v hv⟩
  rcases P.shape.shapes with ⟨hQc,hQcl⟩ | hbi
  · have hTcl := (State.accessible_neighbor_component_of_good hm P.φ P.extremal P.accessible_ge
      y (P.component.sub P.site) (P.seesA hm) P.good).1
    have hdis : Disjoint T P.Q := Finset.disjoint_left.mpr fun v hv hw =>
      (Finset.mem_sdiff.mp (P.component.sub hw)).2 (Finset.mem_filter.mp hv).1
    have hjoin (v : F.Vertex) (hv : v ∈ T) (w : F.Vertex) (hw : w ∈ P.Q) : F.graph.Adj v w := by
      by_cases he : w = y
      · exact he ▸ (Finset.mem_filter.mp hv).2.symm
      · have hw' : w ∈ neighbors F P.Q y := Finset.mem_filter.mpr
          ⟨hw,hQcl y P.site w hw (Ne.symm he)⟩
        have same := (shared P.site hw he hx (contact hw')).1
        have h : v ∈ neighbors F P.φ.A w := same ▸ hv
        exact (Finset.mem_filter.mp h).2.symm
    have hU : Clique F (T ∪ P.Q) := by
      intro v hv w hw hne
      rcases Finset.mem_union.mp hv with hv | hv <;> rcases Finset.mem_union.mp hw with hw | hw
      · exact hTcl v hv w hw hne
      · exact hjoin v hv w hw
      · exact (hjoin w hw v hv).symm
      · exact hQcl v hv w hw hne
    have hc : (T ∪ P.Q).card = k+1 := by
      rw [Finset.card_union_of_disjoint hdis,hQc,show T.card = P.φ.a from P.seesA hm]
      have := P.φ.a_add_b
      omega
    obtain ⟨U,hUsub,hUc⟩ := Finset.exists_subset_card_eq (show k ≤ (T ∪ P.Q).card by omega)
    exact hm.no_palette_clique U hUc (fun v hv w hw => hU v (hUsub hv) w (hUsub hw))
  · obtain ⟨K⟩ := hbi
    obtain ⟨K,hyK⟩ := K.exists_left P.site
    have hcard : 1 < K.right.card := by rw [K.right_card]; have := P.residual_ge; omega
    obtain ⟨v,hv,w,hw,hne⟩ := Finset.one_lt_card.mp hcard
    have he := K.neighbors_eq_right hyK
    exact K.right_independent v hv w hw ((shared (K.right_sub hv) (K.right_sub hw) hne.symm
      (contact (he.symm ▸ hv)) (contact (he.symm ▸ hw))).2)

/-- The neighborhood of each position is the disjoint union of its accessible
clique and the neighbors in the residual component. -/
theorem local_shape (hm : Minimal k s F) :
    let U := neighbors F P.φ.A y
    let V := neighbors F P.Q y
    U.card = P.φ.a ∧ V.card = P.φ.b ∧ Disjoint U V ∧
      neighbors F Finset.univ y = U ∪ V ∧ Clique F U ∧
      (∀ u ∈ U, ∀ v ∈ V, ¬ F.graph.Adj u v) ∧
      (Clique F V ∨ ∃ K : BicliqueOn F P.φ.b P.Q, y ∈ K.left ∧ V = K.right) := by
  let U := neighbors F P.φ.A y
  let V := neighbors F P.Q y
  refine ⟨P.seesA hm,P.shape.regular y P.site,?_,?_,?_,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun v hu hv =>
      (Finset.mem_sdiff.mp (P.component.sub (Finset.mem_filter.mp hv).1)).2 (Finset.mem_filter.mp hu).1
  · ext v
    change v ∈ neighbors F Finset.univ y ↔ v ∈ U ∪ V
    rw [Finset.mem_union]
    change v ∈ neighbors F Finset.univ y ↔ v ∈ U ∨ v ∈ neighbors F P.Q y
    rw [← P.neighborsB]
    simp only [U,neighbors,Finset.mem_filter,Finset.mem_univ,true_and,Almost.B,Finset.mem_sdiff]
    tauto
  · exact (State.accessible_neighbor_component_of_good hm P.φ P.extremal P.accessible_ge
      y (P.component.sub P.site) (P.seesA hm) P.good).1
  · intro u hu v hv
    obtain ⟨hvQ,hvy⟩ := Finset.mem_filter.mp hv
    exact P.separates hm hu (Finset.mem_erase.mpr ⟨hvy.ne.symm,hvQ⟩)
  · rcases P.shape.shapes with ⟨_,hcl⟩ | hbi
    · exact Or.inl (fun u hu v hv => hcl u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1)
    · obtain ⟨K⟩ := hbi
      obtain ⟨K,hy⟩ := K.exists_left P.site
      exact Or.inr ⟨K,hy,K.neighbors_eq_right hy⟩

end ExceptionalPosition
end
end ChenLihWu.Certificate
