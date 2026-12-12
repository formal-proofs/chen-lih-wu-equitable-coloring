module

public import Certificate.SoloExchange
public import Certificate.BoundedColoring

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

namespace FiniteGraph

variable {F : FiniteGraph}

private theorem edges_erase_add_degree (X : Finset F.Vertex) (x : F.Vertex) (hx : x ∈ X) :
    (F.induced (X.erase x)).edges + (neighbors F X x).card = (F.induced X).edges := by
  classical
  let G : SimpleGraph {z // z ∈ X} := (F.induced X).graph
  let v : {z // z ∈ X} := ⟨x,hx⟩
  let e : (F.induced (X.erase x)).graph ≃g G.induce ({v}ᶜ : Set _) := {
    toEquiv := {
      toFun := fun w => ⟨⟨w.val,(Finset.mem_erase.mp w.property).2⟩,by
        simpa [v,Subtype.ext_iff] using (Finset.mem_erase.mp w.property).1⟩
      invFun := fun w => ⟨w.val.val,Finset.mem_erase.mpr ⟨by
        intro he
        have hn : w.val ∉ ({v} : Set _) := w.property
        exact hn (Set.mem_singleton_iff.mpr (Subtype.ext he)),w.val.property⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
    map_rel_iff' := Iff.rfl }
  change (F.induced (X.erase x)).graph.edgeFinset.card + (neighbors F X x).card =
    G.edgeFinset.card
  rw [e.card_edgeFinset_eq,G.card_edgeFinset_induce_compl_singleton,
    G.card_edgeFinset_deleteIncidenceSet,← induced_degree X v]
  exact Nat.sub_add_cancel (by
    rw [← G.card_incidenceFinset_eq_degree]
    exact Finset.card_le_card (G.incidenceFinset_subset v))

end FiniteGraph

namespace State

variable {F : FiniteGraph} {k s : ℕ}

/-- Positions of the vacancy reached by exchanging with its solo neighbor.
The accessible label set, augmented vertex set, and edge minimum are retained. -/
private structure ExchangePosition (base : Almost F k s) (X : Finset F.Vertex) where
  φ : Almost F k s
  labels : φ.accessible = base.accessible
  hole : φ.uncolored ∈ X
  side : φ.A = X.erase φ.uncolored
  edges : (F.induced φ.A).edges = (F.induced base.A).edges
  degree : (neighbors F X φ.uncolored).card = base.a

private theorem neighbors_erase_self (X : Finset F.Vertex) (x : F.Vertex) :
    neighbors F (X.erase x) x = neighbors F X x := by
  ext v
  simp only [neighbors,Finset.mem_filter,Finset.mem_erase]
  exact ⟨fun ⟨⟨_,hX⟩,ha⟩ => ⟨hX,ha⟩,fun ⟨hX,ha⟩ => ⟨⟨ha.ne.symm,hX⟩,ha⟩⟩

private theorem ExchangePosition.step {base : Almost F k s} {X : Finset F.Vertex}
    (P : ExchangePosition base X) (hm : Minimal k s F)
    (hext : base.Extremal) (v : F.Vertex) (hv : v ∈ neighbors F X P.φ.uncolored) :
    ∃ Q : ExchangePosition base X, Q.φ.uncolored = v ∧
      Q.φ.color P.φ.uncolored = P.φ.color v ∧
      ∀ w, w ≠ v → w ≠ P.φ.uncolored → Q.φ.color w = P.φ.color w := by
  have hpa : P.φ.a = base.a := congrArg Finset.card P.labels
  have hmax (ψ : Almost F k s) : ψ.a ≤ P.φ.a := by rw [hpa]; exact hext.1 ψ
  have hdeg : (neighbors F P.φ.A P.φ.uncolored).card = P.φ.a := by
    rw [P.side,neighbors_erase_self,P.degree,hpa]
  have hv' : v ∈ neighbors F P.φ.A P.φ.uncolored := by
    rw [P.side,neighbors_erase_self]
    exact hv
  obtain ⟨ψ,hy,hlabels,hside,hcolor,hoff⟩ := P.φ.exchange_solo hm hmax hdeg v hv'
  have hleft : ψ.A = X.erase v := by
    rw [hside,P.side,Finset.insert_erase P.hole]
  have hlabels' := hlabels.trans P.labels
  have hψa : ψ.a = base.a := congrArg Finset.card hlabels'
  have hmin := hext.2.1 ψ hψa
  have hupper := F.edges_erase_add_degree X P.φ.uncolored P.hole
  have hvX := (Finset.mem_filter.mp hv).1
  have hlower := F.edges_erase_add_degree X v hvX
  have hsee := ψ.residual_accessible_degree hm ψ.uncolored ψ.uncolored_mem_B
  rw [hy,hleft,neighbors_erase_self,hψa] at hsee
  rw [← P.side,P.edges,P.degree] at hupper
  rw [← hleft] at hlower
  refine ⟨⟨ψ,hlabels',hy.symm ▸ hvX,by rw [hy,hleft],by omega,?_⟩,hy,hcolor,hoff⟩
  rw [hy]
  omega

private theorem initial_position (base : Almost F k s)
    (hmax : ∀ ψ : Almost F k s, ψ.a ≤ base.a) (y : F.Vertex)
    (hy : y ∈ base.B) (hdeg : (neighbors F base.A y).card = base.a)
    (hgood : (F.induced (base.B.erase y)).Equitable base.b) :
    ∃ P : ExchangePosition base (insert y base.A), P.φ.uncolored = y := by
  obtain ⟨φ,hu,hlabels,hside,_,_⟩ := base.recolor_residual_keeping_classes hmax y hy hgood
  have hf : base.A = (insert y base.A).erase y := by
    rw [Finset.erase_insert (Finset.mem_sdiff.mp hy).2]
  refine ⟨⟨φ,hlabels,by rw [hu]; exact Finset.mem_insert_self _ _,by rw [hu]; exact hside.trans hf,
    by rw [hside],?_⟩,hu⟩
  rw [hu,← neighbors_erase_self (insert y base.A) y,← hf]
  exact hdeg

set_option maxHeartbeats 800000 in
/-- Exchanging a saturated good residual vertex preserves all three extremal
criteria, even when the new residual partition is still being selected. -/
theorem saturated_exchange_of_good (hm : Minimal k s F) (base : Almost F k s)
    (hext : base.Extremal) {y x : F.Vertex} (hy : y ∈ base.B)
    (hgood : (F.induced (base.B.erase y)).Equitable base.b)
    (hfull : (neighbors F base.B y).card = base.b)
    (hx : x ∈ neighbors F base.A y) :
    ∃ ψ : Almost F k s, ψ.Extremal ∧ ψ.accessible = base.accessible ∧
      ψ.B = insert x (base.B.erase y) ∧ ψ.uncolored = x := by
  classical
  have hdeg := base.saturated_accessible_card hm y hy hfull
  let X := insert y base.A
  obtain ⟨P,hP⟩ := initial_position base hext.1 y hy hdeg hgood
  have hxX : x ∈ neighbors F X P.φ.uncolored := by
    rw [hP]
    exact Finset.filter_subset_filter _ (Finset.subset_insert _ _) hx
  obtain ⟨Q,hQ,_,_⟩ := P.step hm hext x hxX
  have hxA := (Finset.mem_filter.mp hx).1
  have hxy := (Finset.mem_filter.mp hx).2
  have hxB : x ∉ base.B := fun h => (Finset.mem_sdiff.mp h).2 hxA
  have hB : Q.φ.B = insert x (base.B.erase y) := by
    rw [Almost.B,Q.side,hQ]
    ext v
    simp only [Almost.B,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_erase,Finset.mem_insert]
    by_cases hv : v = x
    · simp [hv]
    · simp [hv]
  have hqa : Q.φ.a = base.a := congrArg Finset.card Q.labels
  have hqb : Q.φ.b = base.b := by simp [Almost.b,hqa]
  have hbd : (neighbors F Q.φ.B x).card ≤ base.b := by
    rw [← hqb]
    exact Q.φ.residual_degree hm x (hQ ▸ Q.φ.uncolored_mem_B)
  let Y := insert x base.B
  have hYx : Y.erase x = base.B := Finset.erase_insert hxB
  have hYy : Y.erase y = Q.φ.B := by
    rw [hB]
    exact Finset.erase_insert_of_ne hxy.ne.symm
  have hNx : neighbors F Y x = insert y (neighbors F Q.φ.B x) := by
    ext v
    rw [← hYy]
    simp only [neighbors,Finset.mem_filter,Finset.mem_insert,Finset.mem_erase]
    by_cases hv : v = y
    · have hyY : y ∈ Y := Finset.mem_insert_of_mem hy
      simp [hv,hxy.symm,hyY]
    · simp [hv]
  have hNy : neighbors F Y y = insert x (neighbors F base.B y) := by
    ext v
    change v ∈ (insert x base.B).filter (F.graph.Adj y) ↔ _
    simp only [neighbors,Finset.mem_filter,Finset.mem_insert]
    by_cases hv : v = x <;> simp [hv,hxy]
  have hNy' : (neighbors F Y y).card = base.b + 1 := by
    have hn : x ∉ neighbors F base.B y := fun h => hxB (Finset.mem_filter.mp h).1
    rw [hNy,Finset.card_insert_of_notMem hn,hfull]
  have hNx' : (neighbors F Y x).card ≤ base.b + 1 := by
    have hn : y ∉ neighbors F Q.φ.B x := fun h =>
      Finset.notMem_erase y Y (hYy.symm ▸ (Finset.mem_filter.mp h).1)
    rw [hNx,Finset.card_insert_of_notMem hn]
    omega
  have hE₁ := F.edges_erase_add_degree Y x (Finset.mem_insert_self _ _)
  have hE₂ := F.edges_erase_add_degree Y y (Finset.mem_insert_of_mem hy)
  rw [hYx] at hE₁
  rw [hYy,hNy'] at hE₂
  have hEB : (F.induced Q.φ.B).edges = (F.induced base.B).edges := by
    have hmin := hext.2.2 Q.φ hqa Q.edges.symm
    omega
  refine ⟨Q.φ,⟨fun ψ => hqa.symm ▸ hext.1 ψ,?_,?_⟩,Q.labels,hB,hQ⟩
  · intro ψ hψ
    rw [Q.edges]
    exact hext.2.1 ψ (hψ.trans hqa)
  · intro ψ hψ he
    rw [hEB]
    exact hext.2.2 ψ (hψ.trans hqa) (Q.edges.symm.trans he)

private theorem regular_component_colorable (hm : Minimal k s F) {p : ℕ}
    (hp : 3 ≤ p) (hpk : p < k) (H : FiniteGraph) (hc : H.graph.Connected)
    (hreg : H.graph.IsRegularOfDegree p) (hK : ¬ IsCompleteGraph p H.graph) :
    H.graph.Colorable p := by
  classical
  by_cases hB : IsCompleteBipartiteGraph p H.graph
  · obtain ⟨e⟩ := hB
    have hc := (SimpleGraph.CompleteBipartiteGraph.bicoloring (Fin p) (Fin p)).colorable
    have hcol : H.graph.Colorable 2 := by simpa using hc.of_hom e.toHom
    exact hcol.mono (by omega)
  · have hmax : maximumDegree H.graph ≤ p := by
      exact H.graph.maxDegree_le_of_forall_degree_le p (fun v => (hreg v).le)
    have had := Admissible.connected H hc hmax hK (fun _ => hB)
    by_contra hn
    have hnot : ¬ H.Equitable p := fun ⟨col,_⟩ => hn ⟨col⟩
    obtain ⟨t,m,hbad⟩ := bad_divisible (by omega) had hnot
    exact hm.palette_min p hp hpk t m hbad

/-- Lemma 3.5(ii): the neighborhood in the accessible side is a clique
with no edges from it to the rest of that side. -/
theorem accessible_neighbor_component_of_good (hm : Minimal k s F) (base : Almost F k s)
    (hext : base.Extremal) (ha : 3 ≤ base.a)
    (y : F.Vertex) (hy : y ∈ base.B) (hdeg : (neighbors F base.A y).card = base.a)
    (hgood : (F.induced (base.B.erase y)).Equitable base.b) :
    Clique F (neighbors F base.A y) ∧
      ∀ v ∈ neighbors F base.A y, ∀ w ∈ base.A, F.graph.Adj v w →
        w ∈ neighbors F base.A y := by
  classical
  let X := insert y base.A
  let G : SimpleGraph {z // z ∈ X} := (F.induced X).graph
  let u : {x // x ∈ X} := ⟨y,Finset.mem_insert_self _ _⟩
  let C := G.connectedComponentMk u
  have huC : u ∈ C.supp := rfl
  obtain ⟨P₀,hP₀⟩ := initial_position base hext.1 y hy hdeg hgood
  have hwalk (v w : {x // x ∈ X}) (p : G.Walk v w) :
      (∃ P : ExchangePosition base X, P.φ.uncolored = w.val) →
        ∃ Q : ExchangePosition base X, Q.φ.uncolored = v.val := by
    induction p with
    | nil => exact id
    | @cons v w z hvw p ih =>
      intro hz
      obtain ⟨P,hP⟩ := ih hz
      have hv : v.val ∈ neighbors F X P.φ.uncolored := by
        rw [hP]
        exact Finset.mem_filter.mpr ⟨v.property,hvw.symm⟩
      obtain ⟨Q,hQ,_,_⟩ := P.step hm hext v.val hv
      exact ⟨Q,hQ⟩
  have hreach (v : {x // x ∈ X}) (hv : G.Reachable u v) :
      ∃ P : ExchangePosition base X, P.φ.uncolored = v.val := by
    obtain ⟨p⟩ := hv
    exact hwalk v u p.reverse ⟨P₀,hP₀⟩
  let H : FiniteGraph := ⟨C, inferInstance,C.toSimpleGraph⟩
  have hreg : H.graph.IsRegularOfDegree base.a := by
    intro v
    obtain ⟨P,hP⟩ := hreach v.val (SimpleGraph.ConnectedComponent.exact v.property.symm)
    have he : H.graph.degree v = (neighbors F X v.val.val).card := by
      let N := H.graph.neighborFinset v
      let emb : C → F.Vertex := fun w => w.val.val
      have he : N.image emb = neighbors F X v.val.val := by
        ext w
        constructor
        · intro hw
          obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
          exact Finset.mem_filter.mpr ⟨z.val.property,(H.graph.mem_neighborFinset v z).mp hz⟩
        · intro hw
          obtain ⟨hwX,ha⟩ := Finset.mem_filter.mp hw
          let z : {x // x ∈ X} := ⟨w,hwX⟩
          have hz : z ∈ C.supp := C.mem_supp_of_adj_mem_supp v.property (show G.Adj v.val z from ha)
          exact Finset.mem_image.mpr ⟨⟨z,hz⟩,(H.graph.mem_neighborFinset v _).mpr ha,rfl⟩
      have hinj : Function.Injective emb := fun _ _ h => Subtype.ext (Subtype.ext h)
      rw [← he,Finset.card_image_of_injective _ hinj]
      exact (H.graph.card_neighborFinset_eq_degree v).symm
    rw [he,← hP,P.degree]
  have hK : IsCompleteGraph base.a H.graph := by
    by_contra hnot
    have hcol : H.graph.Colorable base.a := by
      by_cases hlt : base.a < k
      · exact regular_component_colorable hm ha hlt H C.connected_toSimpleGraph hreg hnot
      · have he : base.a = k := by have := base.a_add_b; omega
        rw [he]
        have hf := F.colorable_of_degree hm.palette_ge hm.admissible.degree_bound
          hm.admissible.no_complete_copy
        let hom : H.graph →g F.graph := ⟨fun v => v.val.val, fun h => h⟩
        exact hf.of_hom hom
    let α := {d // d ∈ base.accessible}
    let f : H.graph.Coloring α := hcol.toColoring (by rw [Fintype.card_coe]; exact le_rfl)
    let agrees (P : ExchangePosition base X) :=
      (Finset.univ : Finset C).filter (fun w => P.φ.color w.val.val = some (f w).val)
    let scores := (Finset.range (Fintype.card C + 1)).filter (fun n =>
      ∃ P : ExchangePosition base X, (∃ w : C, P.φ.uncolored = w.val.val) ∧ (agrees P).card = n)
    have hscore (P : ExchangePosition base X) (hu : ∃ w : C, P.φ.uncolored = w.val.val) :
        (agrees P).card ∈ scores := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,P,hu,rfl⟩
      have h : (agrees P).card ≤ (Finset.univ : Finset C).card :=
        Finset.card_le_card (Finset.subset_univ (agrees P))
      exact Nat.lt_succ_of_le (h.trans_eq Finset.card_univ)
    have hne : scores.Nonempty := ⟨_,hscore P₀ ⟨⟨u,huC⟩,hP₀⟩⟩
    obtain ⟨n,hn,hmax⟩ := Finset.exists_max_image scores id hne
    obtain ⟨P,⟨w,hw⟩,hbest⟩ := (Finset.mem_filter.mp hn).2
    have hfP : (f w).val ∈ P.φ.accessible := P.labels.symm ▸ (f w).property
    obtain ⟨v,hv,ha⟩ := P.φ.uncolored_sees hm (f w).val hfP
    have hvX := Finset.mem_of_mem_erase
      (P.side ▸ P.φ.cls_sub_A _ hfP hv : v ∈ X.erase P.φ.uncolored)
    let v₀ : {x // x ∈ X} := ⟨v,hvX⟩
    have hawv : G.Adj w.val v₀ := by change F.graph.Adj w.val.val v; rwa [← hw]
    let v' : C := ⟨v₀,C.mem_supp_of_adj_mem_supp w.property hawv⟩
    have hfv : f w ≠ f v' := f.valid (show H.graph.Adj w v' from hawv)
    obtain ⟨Q,hQ,hQc,hQoff⟩ := P.step hm hext v (Finset.mem_filter.mpr ⟨hvX,ha⟩)
    have hvc : P.φ.color v = some (f w).val := by simpa [Almost.cls,fiber] using hv
    have hnew : w ∈ agrees Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hw ▸ (hQc.trans hvc)⟩
    have hold : w ∉ agrees P := by
      intro ha
      have hc := (Finset.mem_filter.mp ha).2
      rw [← hw,(P.φ.uncolored_iff _).mpr rfl] at hc
      cases hc
    have hvold : v' ∉ agrees P := by
      intro hm
      have he := Option.some.inj (hvc.symm.trans ((Finset.mem_filter.mp hm).2))
      exact hfv (Subtype.ext he)
    have hsub : agrees P ⊂ agrees Q := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,fun he => hold (he.symm ▸ hnew)⟩
      intro z hz
      have hzv : z.val.val ≠ v := fun he => hvold ((show z = v' from
        Subtype.ext (Subtype.ext he)) ▸ hz)
      have hzw : z.val.val ≠ P.φ.uncolored := fun he => hold ((show z = w from
        Subtype.ext (Subtype.ext (he.trans hw))) ▸ hz)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hQoff z.val.val hzv hzw).trans ((Finset.mem_filter.mp hz).2)⟩
    have hlt := Finset.card_lt_card hsub
    have hle := hmax _ (hscore Q ⟨v',hQ⟩)
    change (agrees Q).card ≤ n at hle
    omega
  obtain ⟨e⟩ := hK
  have hcomplete (v w : C) (hne : v ≠ w) : F.graph.Adj v.val.val w.val.val := by
    exact (e.map_rel_iff).mp (show (SimpleGraph.completeGraph (Fin (base.a + 1))).Adj
        (e v) (e w) from fun h => hne (e.injective h))
  have hnmem (x : F.Vertex) (hx : x ∈ neighbors F base.A y) :
      ∃ v : C, v.val.val = x := by
    obtain ⟨hxA,hya⟩ := Finset.mem_filter.mp hx
    let w : {z // z ∈ X} := ⟨x,Finset.mem_insert_of_mem hxA⟩
    exact ⟨⟨w,C.mem_supp_of_adj_mem_supp huC (show G.Adj u w from hya)⟩,rfl⟩
  refine ⟨?_,?_⟩
  · intro x hx z hz hne
    obtain ⟨v,rfl⟩ := hnmem x hx
    obtain ⟨w,rfl⟩ := hnmem z hz
    exact hcomplete v w (fun he => hne (congrArg (fun q : C => q.val.val) he))
  · intro x hx z hz ha
    obtain ⟨v,hv⟩ := hnmem x hx
    let w : {z // z ∈ X} := ⟨z,Finset.mem_insert_of_mem hz⟩
    have hvw : G.Adj v.val w := by change F.graph.Adj v.val.val z; rwa [hv]
    let z' : C := ⟨w,C.mem_supp_of_adj_mem_supp v.property hvw⟩
    have hne : (⟨u,huC⟩ : C) ≠ z' := by
      intro h
      have hyz : y = z := congrArg (fun q : C => q.val.val) h
      exact (Finset.mem_sdiff.mp hy).2 (hyz.symm ▸ hz)
    exact Finset.mem_filter.mpr ⟨hz,hcomplete ⟨u,huC⟩ z' hne⟩

private theorem accessible_neighbor_component (hm : Minimal k s F) (S : State F k s)
    (hb : 2 ≤ S.φ.b)
    (y : F.Vertex) (hy : y ∈ S.φ.B) (hdeg : (neighbors F S.φ.A y).card = S.φ.a) :
    Clique F (neighbors F S.φ.A y) ∧
      ∀ v ∈ neighbors F S.φ.A y, ∀ w ∈ S.φ.A, F.graph.Adj v w →
        w ∈ neighbors F S.φ.A y :=
  accessible_neighbor_component_of_good hm S.φ (S.remaining_extremal hb).1 (S.remaining_extremal hb).2
    y hy hdeg (S.good _ (fun v hv => (Finset.card_le_card (show neighbors F (S.φ.B.erase y) v ⊆ neighbors F S.φ.B v from
      Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans
      (S.φ.residual_degree hm v (Finset.mem_of_mem_erase hv)))
      (fun _ hv hn => (hn (Finset.mem_of_mem_erase hv)).elim))

theorem shared_accessible_neighborhood (hm : Minimal k s F) (φ : Almost F k s)
    (hext : φ.Extremal) (ha : 3 ≤ φ.a) {y z : F.Vertex} (hy : y ∈ φ.B)
    (hz : z ∈ φ.B) (hzne : z ≠ y) (hydeg : (neighbors F φ.A y).card = φ.a)
    (hzdeg : (neighbors F φ.A z).card = φ.a)
    (hyGood : (F.induced (φ.B.erase y)).Equitable φ.b)
    (hzGood : (F.induced (φ.B.erase z)).Equitable φ.b)
    (hcommon : (neighbors F φ.A y ∩ neighbors F φ.A z).Nonempty) :
    neighbors F φ.A y = neighbors F φ.A z ∧ F.graph.Adj y z := by
  obtain ⟨_,hyclosed⟩ := accessible_neighbor_component_of_good hm φ hext ha y hy hydeg hyGood
  obtain ⟨x,hx⟩ := hcommon
  obtain ⟨hxy,hxz⟩ := Finset.mem_inter.mp hx
  obtain ⟨hzcl,_⟩ := accessible_neighbor_component_of_good hm φ hext ha z hz hzdeg hzGood
  have hsub : neighbors F φ.A z ⊆ neighbors F φ.A y := by
    intro w hw
    by_cases he : x = w
    · exact he ▸ hxy
    · exact hyclosed x hxy w (Finset.mem_filter.mp hw).1 (hzcl x hxz w hw he)
  have he : neighbors F φ.A y = neighbors F φ.A z :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨P,hP⟩ := initial_position φ hext.1 y hy hydeg hyGood
  let X := insert y φ.A
  have hX : X.erase y = φ.A := Finset.erase_insert (Finset.mem_sdiff.mp hy).2
  have hPA : P.φ.A = φ.A := by rw [P.side,hP,hX]
  have hxX : x ∈ neighbors F X P.φ.uncolored := by
    rw [hP,← neighbors_erase_self X y,hX]
    exact hxy
  obtain ⟨Q,hQ,hQcolor,hQoff⟩ := P.step hm hext x hxX
  obtain ⟨c,hca,hxcol⟩ := (Finset.mem_filter.mp
    (hPA.symm ▸ (Finset.mem_filter.mp hxy).1 : x ∈ P.φ.A)).2
  have hcQ : c ∈ Q.φ.accessible := (Q.labels.trans P.labels.symm).symm ▸ hca
  have hzQ : z ∈ Q.φ.B := by
    have hzA := (Finset.mem_sdiff.mp hz).2
    rw [Almost.B,Q.side,hQ]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun ht => by
      have hmem := Finset.mem_insert.mp (Finset.mem_of_mem_erase ht)
      exact hmem.elim hzne hzA⟩
  obtain ⟨v,hv,hzv⟩ := Q.φ.residual_sees hm z hzQ c hcQ
  have hvcol : Q.φ.color v = some c := by simpa [Almost.cls,fiber] using hv
  have hvx : v ≠ x := fun he => by
    rw [he,(Q.φ.uncolored_iff _).mpr hQ.symm] at hvcol
    cases hvcol
  have huniq : ∀ w ∈ P.φ.cls c, F.graph.Adj z w → w = x := by
    have hzP : z ∈ P.φ.B := by rw [Almost.B,hPA]; exact hz
    have hdP : (neighbors F P.φ.A z).card = P.φ.a := by
      rw [hPA,show P.φ.a = φ.a from congrArg Finset.card P.labels]
      exact hzdeg
    obtain ⟨w,_,hw⟩ := P.φ.solo_of_accessible_degree hm z hzP hdP c hca
    have hxcls : x ∈ P.φ.cls c := by simpa [Almost.cls,fiber] using hxcol
    exact fun v hv ha => (hw v ⟨hv,ha⟩).trans (hw x ⟨hxcls,(Finset.mem_filter.mp hxz).2⟩).symm
  have hvy : v = y := by
    by_contra hn
    have he := hQoff v hvx (fun he => hn (he.trans hP))
    rw [he] at hvcol
    exact hvx (huniq v (by simpa [Almost.cls,fiber] using hvcol) hzv)
  exact ⟨he,(hvy ▸ hzv).symm⟩

theorem accessible_neighborhood_cliques (hm : Minimal k s F) (S : State F k s) (hb : 2 ≤ S.φ.b) :
    S.AccessibleNeighborhoodCliques := by
  intro y hy hydeg
  obtain ⟨hycl,_⟩ := accessible_neighbor_component hm S hb y hy hydeg
  refine ⟨hycl,?_⟩
  intro z hz hzne hzdeg hcommon
  have hgood (v : F.Vertex) : (F.induced (S.φ.B.erase v)).Equitable S.φ.b :=
    S.good _ (fun w hw =>
      (count_neighbors_mono (Finset.erase_subset _ _) w).trans
        (S.φ.residual_degree hm w (Finset.mem_of_mem_erase hw)))
      (fun _ hw hn => (hn (Finset.mem_of_mem_erase hw)).elim)
  exact shared_accessible_neighborhood hm S.φ (S.remaining_extremal hb).1
    (S.remaining_extremal hb).2 hy hz hzne hydeg hzdeg (hgood y) (hgood z) hcommon

end State

end
end ChenLihWu.Certificate
