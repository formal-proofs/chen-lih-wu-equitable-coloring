module

public import Certificate.ParitySwap
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open SimpleGraph
open scoped BigOperators

namespace EdgeColor

variable {V : Type} {p : ℕ}

def incident (S : Finset (Sym2 V)) (x : V) : Finset (Sym2 V) := S.filter (fun e => x ∈ e)

def Proper (S : Finset (Sym2 V)) (f : Sym2 V → Fin p) : Prop :=
  ∀ x, Set.InjOn f (incident S x : Set (Sym2 V))

def missing (S : Finset (Sym2 V)) (f : Sym2 V → Fin p) (x : V) : Finset (Fin p) :=
  Finset.univ \ (incident S x).image f

theorem mem_incident {S : Finset (Sym2 V)} {x : V} {e : Sym2 V} :
    e ∈ incident S x ↔ e ∈ S ∧ x ∈ e := Finset.mem_filter

theorem mem_missing {S : Finset (Sym2 V)} {f : Sym2 V → Fin p} {x : V} {a : Fin p} :
    a ∈ missing S f x ↔ ∀ e ∈ S, x ∈ e → f e ≠ a := by
  classical
  simp only [missing,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_image,mem_incident]
  constructor
  · intro h e he hx hf
    exact h ⟨e,⟨he,hx⟩,hf⟩
  · rintro h ⟨e,⟨he,hx⟩,hf⟩
    exact h e he hx hf

theorem not_missing {S : Finset (Sym2 V)} {f : Sym2 V → Fin p} {x : V} {a : Fin p}
    (ha : a ∉ missing S f x) : ∃ e ∈ S, x ∈ e ∧ f e = a := by
  classical
  simpa only [missing,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not,Finset.mem_image,
    mem_incident,and_assoc] using ha

theorem Proper.mono {S T : Finset (Sym2 V)} {f : Sym2 V → Fin p} (hf : Proper S f) (hT : T ⊆ S) :
    Proper T f := fun x => (hf x).mono (Finset.filter_subset_filter _ hT)

theorem missing_card {S : Finset (Sym2 V)} {f : Sym2 V → Fin p} (hf : Proper S f) (x : V) :
    (missing S f x).card = p - (incident S x).card := by
  rw [missing,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
    Finset.card_image_of_injOn (hf x)]

theorem incident_erase {S : Finset (Sym2 V)} {e : Sym2 V} {x : V} :
    incident (S.erase e) x = (incident S x).erase e := by
  ext v
  simp only [mem_incident,Finset.mem_erase]
  tauto

theorem incident_eq_incidenceFinset [Fintype V] {G : SimpleGraph V} (x : V) :
    incident G.edgeFinset x = G.incidenceFinset x := by
  ext e
  simp [mem_incident,SimpleGraph.mem_incidenceFinset,SimpleGraph.incidenceSet]

theorem card_incident_edgeFinset [Fintype V] {G : SimpleGraph V} (x : V) :
    (incident G.edgeFinset x).card = G.degree x := by
  rw [incident_eq_incidenceFinset,SimpleGraph.card_incidenceFinset_eq_degree]

theorem incident_mono {S T : Finset (Sym2 V)} (h : S ⊆ T) (x : V) :
    incident S x ⊆ incident T x := Finset.filter_subset_filter _ h

theorem paint {S : Finset (Sym2 V)} {f : Sym2 V → Fin p} (hf : Proper S f)
    {x y : V} {c : Fin p} (hxy : s(x,y) ∉ S) (hx : c ∈ missing S f x)
    (hy : c ∈ missing S f y) : Proper (insert s(x,y) S) (Function.update f s(x,y) c) := by
  classical
  have old_color {e : Sym2 V} (he : e ∈ S) :
      Function.update f s(x,y) c e = f e :=
    Function.update_of_ne (fun (h : e = s(x,y)) => hxy (h ▸ he)) c f
  have fresh {v : V} (hv : v ∈ s(x,y)) {e : Sym2 V} (he : e ∈ S) (hve : v ∈ e) : f e ≠ c :=
    mem_missing.mp ((Sym2.mem_iff.mp hv).elim (fun h => h ▸ hx) (fun h => h ▸ hy)) e he hve
  intro v i hi j hj heq
  obtain ⟨hi, hvi⟩ := mem_incident.mp hi
  obtain ⟨hj, hvj⟩ := mem_incident.mp hj
  rcases Finset.mem_insert.mp hi with rfl | hi <;> rcases Finset.mem_insert.mp hj with rfl | hj
  · rfl
  · exact (fresh hvi hj hvj (by simpa only [Function.update_self, old_color hj] using heq.symm)).elim
  · exact (fresh hvj hi hvi (by simpa only [Function.update_self, old_color hi] using heq)).elim
  · exact hf v (mem_incident.mpr ⟨hi, hvi⟩) (mem_incident.mpr ⟨hj, hvj⟩)
      (by simpa only [old_color hi, old_color hj] using heq)

theorem rotate {S : Finset (Sym2 V)} {f : Sym2 V → Fin p} (hf : Proper S f)
    {x y z : V} (hxy : s(x,y) ∉ S) (hxz : s(x,z) ∈ S) (hy : f s(x,z) ∈ missing S f y) :
    Proper (insert s(x,y) (S.erase s(x,z))) (Function.update f s(x,y) (f s(x,z))) := by
  apply paint (hf.mono (Finset.erase_subset _ _))
    (fun h => hxy (Finset.mem_of_mem_erase h))
  · apply mem_missing.mpr
    intro e he hxe hfe
    exact (Finset.mem_erase.mp he).1 (hf x
      (mem_incident.mpr ⟨Finset.mem_of_mem_erase he,hxe⟩)
      (mem_incident.mpr ⟨hxz,Sym2.mem_iff.mpr (Or.inl rfl)⟩) hfe)
  · exact mem_missing.mpr (fun e he => mem_missing.mp hy e (Finset.mem_of_mem_erase he))

def twoEdges (S : Finset (Sym2 V)) (f : Sym2 V → Fin p) (b c : Fin p) : Finset (Sym2 V) :=
  S.filter (fun e => f e = b ∨ f e = c)

def alternating (S : Finset (Sym2 V)) (f : Sym2 V → Fin p) (b c : Fin p) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (twoEdges S f b c)

theorem alternating_adj {S : Finset (Sym2 V)} {f : Sym2 V → Fin p} {b c : Fin p} {x y : V} :
    (alternating S f b c).Adj x y ↔ s(x,y) ∈ S ∧ (f s(x,y) = b ∨ f s(x,y) = c) ∧ x ≠ y := by
  simp only [alternating,SimpleGraph.fromEdgeSet_adj,Finset.mem_coe,twoEdges,Finset.mem_filter,and_assoc]

theorem alternating_edges [Fintype V] {S : Finset (Sym2 V)} {f : Sym2 V → Fin p} {b c : Fin p}
    (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    (alternating S f b c).edgeFinset = twoEdges S f b c := by
  apply Finset.coe_injective
  rw [SimpleGraph.coe_edgeFinset,alternating,SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  have h (he : e ∈ twoEdges S f b c) : e ∉ Sym2.diagSet := hS e (Finset.mem_filter.mp he).1
  simp only [Set.mem_sdiff,Finset.mem_coe]
  exact ⟨And.left,fun he => ⟨he,h he⟩⟩

/-- At a vertex of an alternating component, incident edges have distinct colors
in the two-color palette, and neither can use a color missing at that vertex. -/
private theorem alternating_degree_le_present [Fintype V] {S : Finset (Sym2 V)}
    {f : Sym2 V → Fin p} {b c : Fin p} (hS : ∀ e ∈ S, ¬ e.IsDiag) (hf : Proper S f) (x : V) :
    (alternating S f b c).degree x ≤ (({b, c} : Finset _) \ missing S f x).card := by
  rw [← card_incident_edgeFinset, alternating_edges hS]
  have hi := hf.mono (T := twoEdges S f b c) (Finset.filter_subset _ _)
  rw [← Finset.card_image_of_injOn (hi x)]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨he, hx⟩ := mem_incident.mp he
  obtain ⟨he, hcolor⟩ := Finset.mem_filter.mp he
  exact Finset.mem_sdiff.mpr ⟨by simpa using hcolor, fun hm => mem_missing.mp hm e he hx rfl⟩

theorem alternating_degree_le [Fintype V] {S : Finset (Sym2 V)} {f : Sym2 V → Fin p} {b c : Fin p}
    (hS : ∀ e ∈ S, ¬ e.IsDiag) (hf : Proper S f) (x : V) :
    (alternating S f b c).degree x ≤ 2 := by
  apply (alternating_degree_le_present hS hf x).trans
  exact (Finset.card_le_card Finset.sdiff_subset).trans ((Finset.card_insert_le _ _).trans (by simp))

theorem alternating_low [Fintype V] {S : Finset (Sym2 V)} {f : Sym2 V → Fin p} {b c : Fin p}
    (hS : ∀ e ∈ S, ¬ e.IsDiag) (hf : Proper S f) {x : V}
    (hm : b ∈ missing S f x ∨ c ∈ missing S f x) :
    (alternating S f b c).degree x ≤ 1 := by
  have bound {i j : Fin p} (hi : i ∈ missing S f x) :
      (({i, j} : Finset _) \ missing S f x).card ≤ 1 := by
    rw [Finset.insert_sdiff_of_mem _ hi]
    exact (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
  apply (alternating_degree_le_present hS hf x).trans
  rcases hm with hb | hc
  · exact bound hb
  · rw [Finset.pair_comm]
    exact bound hc

private def switch (S : Finset (Sym2 V)) (f : Sym2 V → Fin p) (b c : Fin p) (r : V)
    (e : Sym2 V) : Fin p :=
  if ∃ v ∈ e, (alternating S f b c).Reachable r v then Equiv.swap b c (f e) else f e

private theorem switch_at {S : Finset (Sym2 V)} {f : Sym2 V → Fin p}
    {b c : Fin p} {r v : V} {e : Sym2 V} (he : e ∈ S) (hv : v ∈ e) :
    switch S f b c r e = if (alternating S f b c).Reachable r v then Equiv.swap b c (f e) else f e := by
  classical
  by_cases h : (alternating S f b c).Reachable r v
  · simp [switch,h,show ∃ w ∈ e, (alternating S f b c).Reachable r w from ⟨v,hv,h⟩]
  · rw [ite_eq_right h]
    unfold switch
    split
    · rename_i hw
      obtain ⟨w,hw,hrw⟩ := hw
      have hne : w ≠ v := fun he => h (he ▸ hrw)
      apply Equiv.swap_apply_of_ne_of_ne <;> intro hc
      all_goals
        have he' := (Sym2.mem_and_mem_iff hne).mp ⟨hw,hv⟩
        subst e
        exact h (hrw.trans ((alternating_adj.mpr ⟨he,by tauto,hne⟩).reachable))
    · rfl

private theorem switch_proper {S : Finset (Sym2 V)} {f : Sym2 V → Fin p}
    (hf : Proper S f) {b c : Fin p} (r : V) : Proper S (switch S f b c r) := by
  intro v i hi j hj h
  obtain ⟨hi,hvi⟩ := mem_incident.mp hi
  obtain ⟨hj,hvj⟩ := mem_incident.mp hj
  rw [switch_at hi hvi,switch_at hj hvj] at h
  apply hf v (mem_incident.mpr ⟨hi,hvi⟩) (mem_incident.mpr ⟨hj,hvj⟩)
  split at h
  · exact (Equiv.swap b c).injective h
  · exact h

private theorem reachable_of_no_extension {S : Finset (Sym2 V)} {f : Sym2 V → Fin p}
    (hf : Proper S f) {x y : V} {b c : Fin p} (hxy : s(x,y) ∉ S)
    (hn : ∀ g : Sym2 V → Fin p, ¬ Proper (insert s(x,y) S) g)
    (hb : b ∈ missing S f x) (hc : c ∈ missing S f y) :
    (alternating S f b c).Reachable x y := by
  classical
  by_contra h
  let g := switch S f b c y
  have hx : b ∈ missing S g x := by
    apply mem_missing.mpr
    intro e he hxe
    change switch S f b c y e ≠ b
    rw [switch_at he hxe,ite_eq_right (fun he => h he.symm)]
    exact mem_missing.mp hb e he hxe
  have hy : b ∈ missing S g y := by
    apply mem_missing.mpr
    intro e he hye ha
    change switch S f b c y e = b at ha
    rw [switch_at he hye,ite_eq_left SimpleGraph.Reachable.rfl] at ha
    -- The final color is the image of the color that was missing at y.
    have heq : Equiv.swap b c (f e) = Equiv.swap b c c := by
      exact ha.trans (Equiv.swap_apply_right b c).symm
    exact mem_missing.mp hc e he hye ((Equiv.swap b c).injective heq)
  exact hn _ (paint (switch_proper hf y) hxy hx hy)

private theorem no_three_low_in_component [Fintype V] {G : SimpleGraph V}
    (hD : ∀ v, G.degree v ≤ 2) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : G.degree x ≤ 1) (hy : G.degree y ≤ 1) (hz : G.degree z ≤ 1)
    (hxy' : G.Reachable x y) (hxz' : G.Reachable x z) : False := by
  classical
  let C := G.connectedComponentMk x
  let H := C.toSimpleGraph
  let u : C := ⟨x,rfl⟩
  let v : C := ⟨y,SimpleGraph.ConnectedComponent.sound hxy'.symm⟩
  let w : C := ⟨z,SimpleGraph.ConnectedComponent.sound hxz'.symm⟩
  have hd (a : C) : H.degree a = G.degree a.val := by
    have hp : G.neighborSet a.val ⊆ C.supp := by
      intro b hb
      exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hb).symm.trans a.property
    exact SimpleGraph.degree_induce_of_neighborSet_subset (v := a) hp
  let low : Finset C := {u, v, w}
  have hc : low.card = 3 := Finset.card_eq_three.mpr
    ⟨u, v, w, fun h => hxy (congrArg Subtype.val h), fun h => hxz (congrArg Subtype.val h),
      fun h => hyz (congrArg Subtype.val h), rfl⟩
  -- Each of the three low vertices saves one from the degree bound of two.
  have bound (a : C) : H.degree a + (if a ∈ low then 1 else 0) ≤ 2 := by
    rw [hd]
    split
    · rename_i ha
      simp only [low, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact Nat.succ_le_succ hx
      · exact Nat.succ_le_succ hy
      · exact Nat.succ_le_succ hz
    · exact hD a.val
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => bound a)
  rw [Finset.sum_add_distrib, H.sum_degrees_eq_twice_card_edges,
    ← Finset.card_eq_sum_ite (Finset.subset_univ low), hc, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  change 2 * H.edgeFinset.card + 3 ≤ Fintype.card C * 2 at hsum
  have hsize : Fintype.card C ≤ H.edgeFinset.card + 1 := by
    simpa only [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] using
      C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  omega

private theorem alternating_after_rotate {S : Finset (Sym2 V)} {f : Sym2 V → Fin p}
    {x y z : V} {b c : Fin p} (hxy : s(x,y) ∉ S)
    (hzb : f s(x,z) ≠ b) (hzc : f s(x,z) ≠ c) :
    alternating (insert s(x,y) (S.erase s(x,z))) (Function.update f s(x,y) (f s(x,z))) b c =
      alternating S f b c := by
  suffices he : twoEdges (insert s(x,y) (S.erase s(x,z)))
      (Function.update f s(x,y) (f s(x,z))) b c = twoEdges S f b c by
    unfold alternating
    rw [he]
  ext e
  by_cases he : e = s(x,y)
  · subst e
    simp [twoEdges,hxy,hzb,hzc]
  by_cases hz : e = s(x,z)
  · have he' : s(x,z) ≠ s(x,y) := fun h => he (hz.trans h)
    simp [twoEdges,hz,hzb,hzc,he']
  · simp [twoEdges,he,hz]

private theorem fan_reaches {S : Finset (Sym2 V)} {f : Sym2 V → Fin p}
    (hf : Proper S f) {x y z : V} (hxz : s(x,z) ∈ S) (hxy : s(x,y) ∉ S)
    (hn : ∀ g : Sym2 V → Fin p, ¬ Proper (insert s(x,y) S) g)
    {b c : Fin p} (hb : b ∈ missing S f x) (hc : c ∈ missing S f z)
    (hy : f s(x,z) ∈ missing S f y) :
    (alternating S f b c).Reachable x z := by
  classical
  let e := s(x,y)
  let j := s(x,z)
  let α := f j
  let T := insert e (S.erase j)
  let g := Function.update f e α
  have hej : e ≠ j := fun h => hxy (show e ∈ S from h.symm ▸ (show j ∈ S from hxz))
  have hαb : α ≠ b := mem_missing.mp hb j hxz (Sym2.mem_iff.mpr (Or.inl rfl))
  have hαc : α ≠ c := mem_missing.mp hc j hxz (Sym2.mem_iff.mpr (Or.inr rfl))
  have ht : Proper T g := rotate hf hxy hxz hy
  have hj : j ∉ T := by simp [T,hej.symm]
  have hno : ∀ h : Sym2 V → Fin p, ¬ Proper (insert j T) h := by
    have he : insert j T = insert e S := by
      rw [show insert j T = insert j (insert e (S.erase j)) from rfl,
        Finset.insert_comm,Finset.insert_erase hxz]
    rw [he]
    exact hn
  -- Moving color α to a new edge leaves every other missing color missing.
  have still_missing {v : V} {i : Fin p} (hi : i ∈ missing S f v) (hne : α ≠ i) :
      i ∈ missing T g v := by
    apply mem_missing.mpr
    intro a ha hva
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simpa [g] using hne
    · have haS := Finset.mem_of_mem_erase ha
      have hae : a ≠ e := fun h => hxy (show e ∈ S from h ▸ haS)
      simpa only [g, Function.update_of_ne hae] using mem_missing.mp hi a haS hva
  have h := reachable_of_no_extension ht hj hno (still_missing hb hαb) (still_missing hc hαc)
  rw [show alternating T g b c = alternating S f b c from alternating_after_rotate hxy hαb hαc] at h
  exact h

private theorem color_insert [Fintype V] {d : ℕ} (hd : 3 ≤ d)
    {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag) {x y : V} (hxy : x ≠ y)
    (he : s(x,y) ∉ S) (hmax : (incident S x).card < 2*d)
    (hlo : (incident S y).card ≤ d)
    (hfan : ∀ z, s(x,z) ∈ S → (incident S z).card ≤ d+1)
    (f : Sym2 V → Fin (2*d)) (hf : Proper S f) :
    ∃ g : Sym2 V → Fin (2*d), Proper (insert s(x,y) S) g := by
  classical
  by_contra! hn
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (missing S f x).card by
    rw [missing_card hf]; omega)
  have hyc : d ≤ (missing S f y).card := by rw [missing_card hf]; omega
  obtain ⟨a,ha,a',ha',haa⟩ := Finset.one_lt_card.mp (show 1 < (missing S f y).card by omega)
  have hfind (a : Fin (2*d)) (ha : a ∈ missing S f y) :
      ∃ z, s(x,z) ∈ S ∧ f s(x,z) = a ∧ x ≠ z ∧ y ≠ z := by
    have hx : a ∉ missing S f x := fun h => hn _ (paint hf he h ha)
    obtain ⟨e,he',hx',hf'⟩ := not_missing hx
    obtain ⟨z,rfl⟩ := Sym2.mem_iff_exists.mp hx'
    refine ⟨z,he',hf',?_,?_⟩
    · intro hz
      subst z
      exact hS _ he' (by simp)
    · intro hz
      subst z
      exact he he'
  obtain ⟨u,hu,hu',hxu,hyu⟩ := hfind a ha
  obtain ⟨v,hv,hv',hxv,hyv⟩ := hfind a' ha'
  have huv : u ≠ v := fun h => haa (hu'.symm.trans (h.symm ▸ hv'))
  let Y := missing S f y
  let U := missing S f u
  let W := missing S f v
  have fan_bound {z : V} (hz : s(x,z) ∈ S) : d - 1 ≤ (missing S f z).card := by
    rw [missing_card hf]
    have := hfan z hz
    omega
  have hU : d - 1 ≤ U.card := fan_bound hu
  have hW : d - 1 ≤ W.card := fan_bound hv
  -- A shared missing color would give three low-degree vertices in one
  -- alternating component: x and the two endpoints under consideration.
  let reaches (z : V) := ∀ c ∈ missing S f z, (alternating S f b c).Reachable x z
  have disjoint_missing {z t : V} (hxz : x ≠ z) (hxt : x ≠ t) (hzt : z ≠ t)
      (hz : reaches z) (ht : reaches t) : Disjoint (missing S f z) (missing S f t) := by
    apply Finset.disjoint_left.mpr
    intro c hc hc'
    exact no_three_low_in_component (alternating_degree_le hS hf) hxz hxt hzt
      (alternating_low hS hf (Or.inl hb)) (alternating_low hS hf (Or.inr hc))
      (alternating_low hS hf (Or.inr hc')) (hz c hc) (ht c hc')
  have ry : reaches y := fun _ hc => reachable_of_no_extension hf he hn hb hc
  have ru : reaches u := fun _ hc => fan_reaches hf hu he hn hb hc (hu'.symm ▸ ha)
  have rv : reaches v := fun _ hc => fan_reaches hf hv he hn hb hc (hv'.symm ▸ ha')
  have hYU : Disjoint Y U := disjoint_missing hxy hxu hyu ry ru
  have hYW : Disjoint Y W := disjoint_missing hxy hxv hyv ry rv
  have hUW : Disjoint U W := disjoint_missing hxu hxv huv ru rv
  have hlim := Finset.card_le_univ (Y ∪ U ∪ W)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hYW,hUW⟩),
    Finset.card_union_of_disjoint hYU,Fintype.card_fin] at hlim
  change d ≤ Y.card at hyc
  omega

/-- A palette of size `2*d` suffices if every vertex has degree at most
`2*d` and each edge is incident to a vertex of degree at most `d+1`.
Two rotations and alternating paths suffice for the fan argument. -/
theorem exists_proper [Fintype V] {d : ℕ} (hd : 3 ≤ d) (S : Finset (Sym2 V))
    (hS : ∀ e ∈ S, ¬ e.IsDiag) (hD : ∀ x, (incident S x).card ≤ 2*d)
    (hL : ∀ x y, s(x,y) ∈ S → (incident S x).card ≤ d+1 ∨ (incident S y).card ≤ d+1) :
    ∃ f : Sym2 V → Fin (2*d), Proper S f := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hne : S.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨fun _ => ⟨0,by omega⟩,fun _ _ h => (Finset.notMem_empty _ (mem_incident.mp h).1).elim⟩
    have hchoice : ∃ x y, s(x,y) ∈ S ∧ ∀ z, s(x,z) ∈ S → (incident S z).card ≤ d+1 := by
      by_cases h : ∃ x, d+1 < (incident S x).card
      · obtain ⟨x,hx⟩ := h
        obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (incident S x).card by omega)
        obtain ⟨he,hxe⟩ := mem_incident.mp he
        obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hxe
        exact ⟨x,y,he,fun z hz => (hL x z hz).resolve_left (Nat.not_le.mpr hx)⟩
      · push Not at h
        obtain ⟨e,he⟩ := hne
        induction e using Sym2.inductionOn with
        | _ x y => exact ⟨x,y,he,fun z _ => h z⟩
    obtain ⟨x,y,hxy,hx⟩ := hchoice
    have hne' : x ≠ y := by intro h; subst y; exact hS _ hxy (by simp)
    let T := S.erase s(x,y)
    have hsub : T ⊆ S := Finset.erase_subset _ _
    have hlt : T ⊂ S := Finset.erase_ssubset hxy
    have hdT (x : V) := Finset.card_le_card (incident_mono hsub x)
    have hL' (x y : V) (h : s(x,y) ∈ T) :
        (incident T x).card ≤ d+1 ∨ (incident T y).card ≤ d+1 :=
      (hL x y (hsub h)).imp ((hdT x).trans) ((hdT y).trans)
    obtain ⟨f,hf⟩ := ih T hlt (fun e he => hS e (hsub he))
      (fun v => (hdT v).trans (hD v)) hL'
    have he : s(x,y) ∉ T := Finset.notMem_erase _ _
    have hc (v : V) (hv : v ∈ s(x,y)) : (incident T v).card = (incident S v).card-1 := by
      rw [incident_erase,Finset.card_erase_of_mem (mem_incident.mpr ⟨hxy,hv⟩)]
    have hdx : (incident T x).card < 2*d := by
      rw [hc x (Sym2.mem_iff.mpr (Or.inl rfl))]
      have hx' := hD x
      omega
    have hdy : (incident T y).card ≤ d := by
      rw [hc y (Sym2.mem_iff.mpr (Or.inr rfl))]
      have hy' := hx y hxy
      omega
    obtain ⟨g,hg⟩ := color_insert hd (fun e he => hS e (hsub he)) hne' he hdx hdy
      (fun z hz => (hdT z).trans (hx z (hsub hz))) f hf
    exact ⟨g,Finset.insert_erase hxy ▸ hg⟩

end EdgeColor
end
end ChenLihWu.Certificate
