module

public import Certificate.TreeContact
public import Certificate.OneMatching

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace State

variable {F : FiniteGraph} {k s : ℕ}

/-- The proposed class contents can occur as the small class on the fixed
accessible and residual sides. -/
def CanBeSmall (S : State F k s) (D : Finset F.Vertex) : Prop :=
  ∃ ψ : State F k s, S.SamePartition ψ ∧ ψ.φ.cls ψ.φ.small = D

private theorem two_contacts_of_punctures (hm : Minimal k s F) (S : State F k s)
    (hcontact : S.TreeContact) (T : ExchangeTree S) (D : Finset F.Vertex)
    (hD : D.Nonempty)
    (hpuncture : ∀ x ∈ D, S.CanBeSmall (T.U ∪ D.erase x)) :
    2 ≤ (componentOwners _ T.component S.φ.B D).card := by
  classical
  let C := componentOwners _ T.component S.φ.B D
  change 2 ≤ C.card
  by_contra hn
  have hcard : C.card ≤ 1 := by omega
  obtain ⟨x,hx,honly⟩ : ∃ x ∈ D, ∀ v ∈ C, v = x := by
    by_cases hC : C.Nonempty
    · obtain ⟨x,hx⟩ := hC
      exact ⟨x,(Finset.mem_filter.mp hx).1,fun v hv => Finset.card_le_one.mp hcard v hv x hx⟩
    · obtain ⟨x,hx⟩ := hD
      exact ⟨x,hx,fun v hv => (hC ⟨v,hv⟩).elim⟩
  obtain ⟨ψ,hψ,hsmall⟩ := hpuncture x hx
  have hsub : T.U ⊆ ψ.φ.cls ψ.φ.small := by rw [hsmall]; exact Finset.subset_union_left
  obtain ⟨y,hy,hyT,v,hv,hvU,ha⟩ := S.tree_contact_including_isolated hm hcontact T ψ hψ hsub
  rw [hsmall] at hv
  have hvD := (Finset.mem_union.mp hv).resolve_left hvU
  have hvC : v ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hvD,y,
    Finset.mem_filter.mpr ⟨hy,hyT⟩,ha.symm⟩
  exact (Finset.mem_erase.mp hvD).1 (honly v hvC)

/-- If each (h)-subset contains (m>0) marked vertices, at most (h-m)
of the vertices in the entire set are unmarked. -/
private theorem card_marked_of_subsets {α : Type*} [DecidableEq α]
    {W M : Finset α} {h q m : ℕ} (hM : M ⊆ W) (hW : W.card = h+q)
    (hm : 0 < m) (hsmall : ∀ Y ⊆ W, Y.card = h → m ≤ (Y ∩ M).card) :
    q+m ≤ M.card := by
  by_contra hn
  let N := W \ M
  have hsum := Finset.card_sdiff_add_card_eq_card hM
  change N.card + M.card = W.card at hsum
  have hmle : m ≤ h := by
    obtain ⟨Y,hY,hYc⟩ := Finset.exists_subset_card_eq (s := W) (n := h) (by omega)
    exact ((hsmall Y hY hYc).trans (Finset.card_le_card Finset.inter_subset_left)).trans_eq hYc
  have hN : h-m+1 ≤ N.card := by omega
  obtain ⟨D,hDN,hD⟩ := Finset.exists_subset_card_eq hN
  obtain ⟨Y,hDY,hWY,hY⟩ := Finset.exists_subsuperset_card_eq
    (hDN.trans Finset.sdiff_subset) (show D.card ≤ h by omega) (show h ≤ W.card by omega)
  have hdis : Disjoint D (Y ∩ M) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (Finset.mem_sdiff.mp (hDN hx)).2 (Finset.mem_inter.mp hx').2
  have hbound : (D ∪ (Y ∩ M)).card ≤ Y.card :=
    Finset.card_le_card (Finset.union_subset hDY Finset.inter_subset_left)
  rw [Finset.card_union_of_disjoint hdis] at hbound
  have hmin := hsmall Y hWY hY
  omega

private theorem unique_contact_degree (hm : Minimal k s F) (S : State F k s)
    (T : ExchangeTree S) (ψ : State F k s) (hψ : S.SamePartition ψ)
    (hU : T.U ⊆ ψ.φ.cls ψ.φ.small) (howner : ∃ u ∈ T.U, u ∈ T.component.supp)
    (r : T.component) (hr : r.val ∈ S.φ.B)
    {x : F.Vertex} (hx : x ∈ ψ.φ.cls ψ.φ.small) (hxU : x ∉ T.U)
    (hxr : F.graph.Adj x r.val) : (neighbors F S.φ.B r.val).card < S.φ.b := by
  obtain ⟨u,hu,huT⟩ := howner
  obtain ⟨p⟩ := T.component.connected_toSimpleGraph r ⟨u,huT⟩
  cases p with
  | nil => exact (Finset.disjoint_left.mp T.owners_disjoint hu hr).elim
  | @cons _ v _ h _ =>
    have ha : (F.graph.between (T.U : Set F.Vertex) S.φ.B).Adj r.val v.val := h
    have hv : v.val ∈ T.U := ha.2.elim
      (fun h => (Finset.disjoint_left.mp T.owners_disjoint h.1 hr).elim) And.right
    have hcount : 2 ≤ (neighbors F (ψ.φ.cls ψ.φ.small) r.val).card :=
      Finset.one_lt_card.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hxr.symm⟩,v.val,
        Finset.mem_filter.mpr ⟨hU hv,ha.1⟩,fun he => hxU (he.symm ▸ hv)⟩
    have hb := ψ.φ.residual_class_degree_add hm ψ.φ.small ψ.φ.small_accessible r.val
      (hψ.B_eq.symm ▸ hr)
    rw [hψ.B_eq,hψ.b_eq] at hb
    omega

/-- Equality in Lemma 4.4. The punctures expose an independent light part
and an arbitrary subset of the remaining full-degree vertices. -/
theorem common_neighbors_of_punctures (hm : Minimal k s F) (S : State F k s)
    (hb : 2 ≤ S.φ.b) (hcontacts : S.TreeContact)
    (hneighborhood : S.ResidualNeighborhoodCliques) (hrooted : S.RootedTreeExchange)
    (U V W : Finset F.Vertex) (hUA : U ⊆ S.φ.A) (hI : Independent F U)
    (hUW : Disjoint U W)
    (h q : ℕ) (hh : 2 ≤ h) (hq : 1 ≤ q)
    (hsize : U.card + V.card + h = s) (hW : W.card = h + q)
    (hUdeg : ∀ u ∈ U, (neighbors F S.φ.B u).card ≤ S.φ.b + 1)
    (hVdeg : ∀ v ∈ V, (neighbors F S.φ.B v).card ≤ 2 * S.φ.b)
    (hWdeg : ∀ w ∈ W, (neighbors F S.φ.B w).card ≤ 2 * S.φ.b + 1)
    (hpuncture : ∀ Y ⊆ W, Y.card = h → ∀ x ∈ V ∪ Y,
      S.CanBeSmall (U ∪ (V ∪ Y).erase x)) :
    h = 2 ∧ ∃ Q : Finset F.Vertex, Q ⊆ S.φ.B ∧ Q.card = 2 * S.φ.b + 1 ∧
      ∀ x ∈ W, neighbors F S.φ.B x = Q := by
  classical
  let b := S.φ.b
  let B := S.φ.B
  let G := F.graph.between (U : Set F.Vertex) B
  let P := positiveComponents F U B b
  let nc (C : G.ConnectedComponent) (D : Finset F.Vertex) := componentOwners G C B D
  let P₀ := P.filter (fun C => (nc C V).card = 0)
  let P₁ := P.filter (fun C => (nc C V).card = 1)
  have hdis : Disjoint U B := Finset.disjoint_left.mpr fun _ hu hy =>
    (Finset.mem_sdiff.mp hy).2 (hUA hu)
  let htree (C : G.ConnectedComponent) (hC : C ∈ P) : ExchangeTree S := {
    U := U
    accessible := hUA
    independent := hI
    degree_bound := hUdeg
    component := C
    supported := (component_tree_of_balance U B b hdis hUdeg C (Finset.mem_filter.mp hC).2).2.1
    tree := (component_tree_of_balance U B b hdis hUdeg C (Finset.mem_filter.mp hC).2).1
    saturated := (component_tree_of_balance U B b hdis hUdeg C (Finset.mem_filter.mp hC).2).2.2 }
  have htwo (C : G.ConnectedComponent) (hC : C ∈ P) (Y : Finset F.Vertex)
      (hY : Y ⊆ W) (hYcard : Y.card = h) :
      2 ≤ (nc C V).card + (Y ∩ nc C W).card := by
    have hne : Y.Nonempty := Finset.card_pos.mp (by omega)
    have ht := S.two_contacts_of_punctures hm hcontacts (htree C hC) (V ∪ Y)
      (hne.mono Finset.subset_union_right) (by exact hpuncture Y hY hYcard)
    change 2 ≤ (nc C (V ∪ Y)).card at ht
    have he : nc C (V ∪ Y) = nc C V ∪ (Y ∩ nc C W) := by
      ext x
      simp only [nc,componentOwners,Finset.mem_filter,Finset.mem_inter,Finset.mem_union]
      constructor
      · rintro ⟨hx,ha⟩
        exact hx.elim (fun hv => Or.inl ⟨hv,ha⟩) (fun hy => Or.inr ⟨hy,hY hy,ha⟩)
      · rintro (⟨hv,ha⟩ | ⟨hy,_,ha⟩)
        · exact ⟨Or.inl hv,ha⟩
        · exact ⟨Or.inr hy,ha⟩
    rw [he] at ht
    exact ht.trans (Finset.card_union_le _ _)
  have hw₀ (C : G.ConnectedComponent) (hC : C ∈ P₀) : q+2 ≤ (nc C W).card := by
    have hc := (Finset.mem_filter.mp hC).2
    have hsub : nc C W ⊆ W := Finset.filter_subset _ _
    exact card_marked_of_subsets hsub hW (by decide : 0 < 2) (fun Y hy hyc => by
      have ht := htwo C (Finset.mem_filter.mp hC).1 Y hy hyc
      simpa only [hc,zero_add] using ht)
  have hw₁ (C : G.ConnectedComponent) (hC : C ∈ P₁) : q+1 ≤ (nc C W).card := by
    have hc := (Finset.mem_filter.mp hC).2
    exact card_marked_of_subsets (Finset.filter_subset _ _) hW (by decide : 0 < 1)
      (fun Y hy hyc => by
        have ht := htwo C (Finset.mem_filter.mp hC).1 Y hy hyc
        omega)
  have hchargeV : (∑ C ∈ P, (nc C V).card) ≤ 2*b*V.card := by
    apply (sum_componentOwners_le G P B V).trans
    simpa [Nat.mul_comm] using Finset.sum_le_sum hVdeg
  have hchargeW : (∑ C ∈ P, (nc C W).card) ≤ (2*b+1)*W.card := by
    apply (sum_componentOwners_le G P B W).trans
    simpa [Nat.mul_comm] using Finset.sum_le_sum hWdeg
  have hbudget : b*h + 1 + b*V.card ≤ P.card := by
    have hc := positiveComponents_budget U B b hdis hUdeg
    change S.φ.B.card ≤ b * U.card + P.card at hc
    rw [S.φ.B_card] at hc
    change b * s + 1 ≤ b * U.card + P.card at hc
    have ht : b * (U.card + V.card + h) = b * s := congrArg (b * ·) hsize
    simp only [Nat.mul_add] at ht
    omega
  have hpoint (C : G.ConnectedComponent) (hC : C ∈ P) :
      2*(q+2) + (if (nc C V).card = 1 then q else 0) ≤
        2*(nc C W).card + (q+2)*(nc C V).card := by
    by_cases hc₀ : (nc C V).card = 0
    · have hw := hw₀ C (Finset.mem_filter.mpr ⟨hC,hc₀⟩)
      simp [hc₀]
      omega
    by_cases hc₁ : (nc C V).card = 1
    · have hw := hw₁ C (Finset.mem_filter.mpr ⟨hC,hc₁⟩)
      simp [hc₁]
      omega
    · rw [ite_eq_right hc₁]
      exact le_trans (by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_left _ _)
  have htotal := Finset.sum_le_sum hpoint
  have hif : (∑ C ∈ P, if (nc C V).card = 1 then q else 0) = P₁.card * q := by
    rw [← Finset.sum_filter]
    exact Finset.sum_const_nat (fun _ _ => rfl)
  have hsW : (∑ C ∈ P, 2 * (nc C W).card) = 2 * ∑ C ∈ P, (nc C W).card :=
    (Finset.mul_sum _ _ _).symm
  have hsV : (∑ C ∈ P, (q+2) * (nc C V).card) = (q+2) * ∑ C ∈ P, (nc C V).card :=
    (Finset.mul_sum _ _ _).symm
  simp only [Finset.sum_add_distrib,Finset.sum_const_nat] at htotal
  rw [hif,hsW,hsV] at htotal
  have hnum : 2*(q+2)*(b*h+1) + P₁.card*q ≤ 2*((2*b+1)*(h+q)) := by
    have hv := Nat.mul_le_mul_left (q+2) hchargeV
    have hw := Nat.mul_le_mul_left 2 hchargeW
    have hp := Nat.mul_le_mul_left (2*(q+2)) hbudget
    rw [hW] at hw
    nlinarith only [hv,hw,hp,htotal]
  have hnum' : (h-2)*(b*q-1)*2 + P₁.card*q ≤ 0 := by
    have hh' : h-2+2 = h := by omega
    have hbq : 1 ≤ b*q := by nlinarith
    have hbq' : b*q-1+1 = b*q := by omega
    have he : (h-2)*(b*q-1)*2 + 2*((2*b+1)*(h+q)) = 2*(q+2)*(b*h+1) := by
      nlinarith only [congrArg (fun n => n * (b*q-1)) hh',
        congrArg (fun n => n * h) hbq', hbq']
    omega
  have hh2 : h = 2 := by
    have hprod₂ : 2 ≤ b*q := Nat.mul_le_mul (show 2 ≤ b from hb) hq
    have hprod : 0 < b*q-1 := by omega
    have hz : (h-2)*(b*q-1)*2 = 0 := by omega
    rcases Nat.mul_eq_zero.mp hz with hz | hz
    · rcases Nat.mul_eq_zero.mp hz with hz | hz <;> omega
    · omega
  have hP₁ : P₁ = ∅ := by
    have hz : P₁.card*q = 0 := by omega
    exact Finset.card_eq_zero.mp ((Nat.mul_eq_zero.mp hz).resolve_right (by omega))
  have hP₀ : 2*b+1 ≤ P₀.card := by
    have hp (C : G.ConnectedComponent) (hC : C ∈ P) :
        2 ≤ (nc C V).card + (if (nc C V).card = 0 then 2 else 0) := by
      split_ifs with hc
      · omega
      · have hn : (nc C V).card ≠ 1 := fun h => by
          have hc' : C ∈ P₁ := Finset.mem_filter.mpr ⟨hC,h⟩
          simp [hP₁] at hc'
        omega
    have hs := Finset.sum_le_sum hp
    have he : (∑ C ∈ P, if (nc C V).card = 0 then 2 else 0) = P₀.card * 2 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_const_nat (fun _ _ => rfl)
    rw [Finset.sum_add_distrib,he] at hs
    simp only [Finset.sum_const_nat] at hs
    rw [hh2] at hbudget
    nlinarith only [hs,hbudget,hchargeV]
  have hall (C : G.ConnectedComponent) (hC : C ∈ P₀) : nc C W = W := by
    have hc := hw₀ C hC
    exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have himage (x : F.Vertex) (hx : x ∈ W) :
      P₀ ⊆ (neighbors F B x).image G.connectedComponentMk := by
    intro C hC
    have hx' : x ∈ nc C W := (hall C hC).symm ▸ hx
    obtain ⟨y,hy,ha⟩ := (Finset.mem_filter.mp hx').2
    exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,ha⟩,
      (Finset.mem_filter.mp hy).2⟩
  have hbij (x : F.Vertex) (hx : x ∈ W) :
      (neighbors F B x).image G.connectedComponentMk = P₀ ∧
        Set.InjOn G.connectedComponentMk (neighbors F B x : Set F.Vertex) := by
    have hle := Finset.card_le_card (himage x hx)
    have hcard : ((neighbors F B x).image G.connectedComponentMk).card ≤
        (neighbors F B x).card := Finset.card_image_le
    have hd : (neighbors F B x).card ≤ 2*b+1 := hWdeg x hx
    exact ⟨(Finset.eq_of_subset_of_card_le (himage x hx) (by omega)).symm,
      Finset.card_image_iff.mp (by omega)⟩
  obtain ⟨x₀,hx₀⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  let Q := neighbors F B x₀
  have hQc : Q.card = 2*b+1 := by
    have hl : P₀.card ≤ (Q.image G.connectedComponentMk).card :=
      Finset.card_le_card (himage x₀ hx₀)
    have hu : Q.card ≤ 2*b+1 := hWdeg x₀ hx₀
    have he : (Q.image G.connectedComponentMk).card ≤ Q.card := Finset.card_image_le
    omega
  refine ⟨hh2,Q,Finset.filter_subset _ _,hQc,?_⟩
  intro x hx
  apply Finset.eq_of_subset_of_card_le _ (by rw [hQc]; exact hWdeg x hx) |>.symm
  intro y hy
  have hC : G.connectedComponentMk y ∈ P₀ := by
    rw [← (hbij x₀ hx₀).1]
    exact Finset.mem_image_of_mem _ hy
  let C := G.connectedComponentMk y
  have hyC : y ∈ C.supp := rfl
  obtain ⟨z,hz,hzC⟩ := Finset.mem_image.mp (himage x hx hC)
  have hzT : z ∈ C.supp := hzC
  have hCP : C ∈ P := (Finset.mem_filter.mp hC).1
  let T := htree C hCP
  have hnone : nc C V = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hC).2
  have huniq (u : F.Vertex) (hu : u ∈ W) (v : F.Vertex) (hv : v ∈ neighbors F B u)
      (hvC : v ∈ C.supp) :
      ∀ w ∈ B, w ∈ C.supp → F.graph.Adj u w → w = v := by
    intro w hw hwC ha
    exact (hbij u hu).2 (Finset.mem_filter.mpr ⟨hw,ha⟩) hv (hwC.trans hvC.symm)
  have hsame : y = z := by
    by_cases howner : ∃ u ∈ U, u ∈ C.supp
    · have hroot (u : F.Vertex) (hu : u ∈ W) (r : T.component)
          (hr : r.val ∈ neighbors F B u) : T.RootedCliques r := by
        have hne : (W.erase u).Nonempty := by
          rw [← Finset.card_pos,Finset.card_erase_of_mem hu]
          omega
        obtain ⟨v,hv⟩ := hne
        obtain ⟨hvne,hvW⟩ := Finset.mem_erase.mp hv
        let Y := ({u,v} : Finset F.Vertex)
        have hYS : Y ⊆ W := Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hvW)
        have hYc : Y.card = h := by simp [Y,hh2,hvne.symm]
        have hvY : v ∈ V ∪ Y := Finset.mem_union_right _ (by simp [Y])
        obtain ⟨ψ,hψ,hsmall⟩ := hpuncture Y hYS hYc v hvY
        have hUψ : T.U ⊆ ψ.φ.cls ψ.φ.small := by rw [hsmall]; exact Finset.subset_union_left
        have huψ : u ∈ ψ.φ.cls ψ.φ.small := by
          rw [hsmall]
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr
            ⟨hvne.symm,Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩)
        have huU : u ∉ T.U := fun hh' => Finset.disjoint_left.mp hUW hh' hu
        have hrd := S.unique_contact_degree hm T ψ hψ hUψ howner r (Finset.mem_filter.mp hr).1
          huψ huU (Finset.mem_filter.mp hr).2
        apply hrooted T ψ hψ hUψ r (Finset.mem_filter.mp hr).1 hrd
        intro w hw hwC t ht htU hwt
        rw [hsmall] at ht
        have ht' := (Finset.mem_erase.mp ((Finset.mem_union.mp ht).resolve_left htU))
        rcases Finset.mem_union.mp ht'.2 with htV | htY
        · have hbad : t ∈ nc C V :=
            Finset.mem_filter.mpr ⟨htV,w,Finset.mem_filter.mpr ⟨hw,hwC⟩,hwt.symm⟩
          simp [hnone] at hbad
        · have he : t = u := (Finset.mem_insert.mp htY).resolve_right
            (fun ht => ht'.1 (Finset.mem_singleton.mp ht))
          exact huniq u hu r.val hr r.property w hw hwC (he ▸ hwt.symm)
      have hr₁ := hroot x₀ hx₀ ⟨y,hyC⟩ hy
      have hr₂ := hroot x hx ⟨z,hzT⟩ hz
      exact congrArg Subtype.val (T.root_unique hneighborhood _ _
        (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hz).1 hr₁ hr₂)
    · have hU0 : (componentPart G C U).card = 0 := Finset.card_eq_zero.mpr
        (Finset.eq_empty_iff_forall_notMem.mpr fun u hu =>
          howner ⟨u,(Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2⟩)
      have ht := (Finset.mem_filter.mp hCP).2
      change (componentPart G C B).card = b * (componentPart G C U).card + 1 at ht
      rw [hU0,mul_zero,zero_add] at ht
      exact Finset.card_le_one.mp (by omega : (componentPart G C B).card ≤ 1) y
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,hyC⟩) z
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,hzT⟩)
  exact hsame.symm ▸ hz

end State

end
end ChenLihWu.Certificate
