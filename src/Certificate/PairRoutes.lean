module

public import Certificate.Shift

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open Relation

namespace Directed

variable {α : Type}

private theorem reverse_route {r : α → α → Prop} {x y : α}
    (h : ReflTransGen r x y) : ReflTransGen (fun a b => r b a) y x :=
  (reflTransGen_swap (r := r)).2 h

/-- Keep only the prefix up to the first occurrence of the target. -/
theorem last_avoiding_target (r : α → α → Prop) {x y : α}
    (h : ReflTransGen r x y) (hne : x ≠ y) :
    ∃ d, d ≠ y ∧ ReflTransGen (Avoid r y) x d ∧ r d y := by
  obtain ⟨d,hd,hdy,hr⟩ := first_avoiding_source (fun a b => r b a)
    (reverse_route h) hne.symm
  exact ⟨d,hd,ReflTransGen.mono (fun _ _ h => ⟨h.2.1,h.1,h.2.2⟩) _ _
    (reverse_route hr),hdy⟩

/-- A two-route consequence of Hall. Assign successors to all non-target
vertices, allowing unused vertices to match themselves. Two outside targets
for every nonempty subset give enough room to reserve both starting vertices
from the range of this assignment. -/
theorem two_routes [DecidableEq α] (r : α → α → Prop) (D : Finset α) (e t u v : α)
    (huv : u ≠ v)
    (hu : u ∈ insert e (insert t D)) (hv : v ∈ insert e (insert t D))
    (hcut : ∀ X ⊆ D, X.Nonempty →
      ∃ y ∈ insert e (insert t D) \ X, ∃ z ∈ insert e (insert t D) \ X,
        y ≠ z ∧ (∃ a ∈ X, r a y) ∧ (∃ a ∈ X, r a z)) :
    ∃ P Q : Finset α, Disjoint P Q ∧ P ⊆ insert e (insert t D) ∧
      Q ⊆ insert e (insert t D) ∧ t ∈ P ∧ e ∈ Q ∧
      ((u ∈ P ∧ v ∈ Q ∧ ReflTransGen (Inside r P) u t ∧ ReflTransGen (Inside r Q) v e) ∨
       (v ∈ P ∧ u ∈ Q ∧ ReflTransGen (Inside r P) v t ∧ ReflTransGen (Inside r Q) u e)) := by
  classical
  let V := insert e (insert t D)
  let N (a : {a // a ∈ D}) := V.filter (fun y =>
    y ≠ u ∧ y ≠ v ∧ (y = a.val ∨ r a.val y))
  have hHall (A : Finset {a // a ∈ D}) : A.card ≤ (A.biUnion N).card := by
    by_cases hA : A.Nonempty
    · let X := A.image Subtype.val
      have hX : X ⊆ D := by
        intro x hx
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
        exact a.prop
      obtain ⟨y,hy,z,hz,hyz,⟨a,ha,hay⟩,b,hb,hbz⟩ :=
        hcut X hX (hA.image _)
      have hlarge : (insert y (insert z X)).card = A.card + 2 := by
        have hyn : y ∉ insert z X := by simp [hyz,(Finset.mem_sdiff.mp hy).2]
        rw [Finset.card_insert_of_notMem hyn,Finset.card_insert_of_notMem
          (Finset.mem_sdiff.mp hz).2,Finset.card_image_of_injective _ Subtype.val_injective]
      have hsub : insert y (insert z X) \ {u,v} ⊆ A.biUnion N := by
        intro w hw
        obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp hw
        have hwu : w ≠ u := fun h => hn (by simp [h])
        have hwv : w ≠ v := fun h => hn (by simp [h])
        rcases Finset.mem_insert.mp hw with rfl | hw
        · obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
          exact Finset.mem_biUnion.mpr ⟨a',ha',Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp hy).1,hwu,hwv,Or.inr hay⟩⟩
        rcases Finset.mem_insert.mp hw with rfl | hw
        · obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
          exact Finset.mem_biUnion.mpr ⟨b',hb',Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp hz).1,hwu,hwv,Or.inr hbz⟩⟩
        · obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp hw
          exact Finset.mem_biUnion.mpr ⟨a',ha',Finset.mem_filter.mpr
            ⟨by simp [V,a'.prop],hwu,hwv,Or.inl rfl⟩⟩
      have hl := Finset.le_card_sdiff ({u,v} : Finset α) (insert y (insert z X))
      have hp : ({u,v} : Finset α).card ≤ 2 := Finset.card_le_two
      have hh := Finset.card_le_card hsub
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hA]
  obtain ⟨f,hf,hfN⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hHall
  let step (a b : α) : Prop := ∃ ha : a ∈ D, f ⟨a,ha⟩ = b
  have hstep {a b} (h : step a b) : b ∈ V ∧ b ≠ u ∧ b ≠ v ∧ (b = a ∨ r a b) := by
    obtain ⟨ha,rfl⟩ := h
    exact Finset.mem_filter.mp (hfN ⟨a,ha⟩)
  have huniq : Relator.RightUnique (fun a b => step b a) := by
    intro b a a' h h'
    obtain ⟨ha,hab⟩ := h
    obtain ⟨ha',ha'b⟩ := h'
    exact congrArg Subtype.val (hf (hab.trans ha'b.symm))
  let reach (a : α) := V.filter (ReflTransGen step a)
  have hdisj : Disjoint (reach u) (reach v) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    have hwu := reverse_route (Finset.mem_filter.mp hw).2
    have hwv := reverse_route (Finset.mem_filter.mp hw').2
    rcases ReflTransGen.total_of_right_unique huniq hwu hwv with h | h
    · rcases (reverse_route h).cases_tail with h | ⟨_,_,hs⟩
      · exact huv h
      · exact (hstep hs).2.1 rfl
    · rcases (reverse_route h).cases_tail with h | ⟨_,_,hs⟩
      · exact huv h.symm
      · exact (hstep hs).2.2.1 rfl
  have hsink (a : α) (ha : a ∈ V) (hna : ∀ i, ¬ step i a) :
      e ∈ reach a ∨ t ∈ reach a := by
    by_contra! h
    have hsub : reach a ⊆ D := by
      intro b hb
      have hbV := (Finset.mem_filter.mp hb).1
      have hbe : b ≠ e := fun he => h.1 (he ▸ hb)
      have hbt : b ≠ t := fun ht => h.2 (ht ▸ hb)
      simpa [V,hbe,hbt] using hbV
    let X := (reach a).attach
    let g (b : {b // b ∈ reach a}) := f ⟨b.val,hsub b.prop⟩
    have hginj : Function.Injective g := by
      intro b b' hh
      exact Subtype.ext (congrArg (fun p : {p // p ∈ D} => p.val) (hf hh))
    have hImg : X.image g ⊆ (reach a).erase a := by
      intro b hb
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
      have hi : step i.val (g i) := ⟨hsub i.prop,rfl⟩
      exact Finset.mem_erase.mpr ⟨fun he => hna i.val ⟨hsub i.prop,he⟩,
        Finset.mem_filter.mpr ⟨(hstep hi).1,((Finset.mem_filter.mp i.prop).2).tail hi⟩⟩
    have hle := Finset.card_le_card hImg
    have haa : a ∈ reach a := Finset.mem_filter.mpr ⟨ha,.refl⟩
    rw [Finset.card_image_of_injective _ hginj,Finset.card_erase_of_mem haa] at hle
    dsimp [X] at hle
    rw [Finset.card_attach] at hle
    have hpos := Finset.card_pos.mpr ⟨a,haa⟩
    omega
  have hroute (a b : α) (hb : b ∈ reach a) :
      ReflTransGen (Inside r (reach a)) a b := by
    have hp := (Finset.mem_filter.mp hb).2
    clear hb
    induction hp with
    | refl => exact .refl
    | @tail i j hi hij ih =>
      obtain ⟨hj,_,_,heq | harc⟩ := hstep hij
      · rwa [heq]
      have hiV : i ∈ V := by
        obtain ⟨hiD,_⟩ := hij
        simp [V,hiD]
      exact ih.tail ⟨Finset.mem_filter.mpr ⟨hiV,hi⟩,
        Finset.mem_filter.mpr ⟨hj,hi.tail hij⟩,harc⟩
  have huu : u ∈ reach u := Finset.mem_filter.mpr ⟨hu,.refl⟩
  have hvv : v ∈ reach v := Finset.mem_filter.mpr ⟨hv,.refl⟩
  have hut := hsink u hu (fun _ h => (hstep h).2.1 rfl)
  have hvt := hsink v hv (fun _ h => (hstep h).2.2.1 rfl)
  rcases hut with hue | hut
  · have hvt := hvt.resolve_left (Finset.disjoint_left.mp hdisj hue)
    exact ⟨reach v,reach u,hdisj.symm,Finset.filter_subset _ _,Finset.filter_subset _ _,hvt,hue,
      Or.inr ⟨hvv,huu,hroute v t hvt,hroute u e hue⟩⟩
  · have hve := hvt.resolve_right (Finset.disjoint_left.mp hdisj hut)
    exact ⟨reach u,reach v,hdisj,Finset.filter_subset _ _,Finset.filter_subset _ _,hut,hve,
      Or.inl ⟨huu,hvv,hroute u t hut,hroute v e hve⟩⟩

/-- The targets of edges leaving a set within a prescribed vertex set. -/
def outsideTargets [DecidableEq α] (r : α → α → Prop) (V X : Finset α) : Finset α :=
  (V \ X).filter (fun y => ∃ x ∈ X, r x y)

theorem mem_outsideTargets [DecidableEq α] {r : α → α → Prop} {V X : Finset α} {y : α} :
    y ∈ outsideTargets r V X ↔ y ∈ V \ X ∧ ∃ x ∈ X, r x y := by
  simp only [outsideTargets,Finset.mem_filter]

/-- Keep all arcs except those entering `t` from a vertex other than `d`. -/
def retainIncoming (r : α → α → Prop) (t d i j : α) : Prop :=
  r i j ∧ (j ≠ t ∨ i = d)

/-- The uncrossing in Lemma 6.7. If every set that loses an outside target
on deletion of `t` is large, their smallest such set lies in all the
others. An arc from it to `t` restores two outside targets for every cut. -/
theorem exists_retained_incoming [DecidableEq α] (r : α → α → Prop) (D : Finset α)
    (e t : α) (ht : t ∉ insert e D) (hD : D.Nonempty)
    (m : ℕ) (hsize : D.card < 2 * m)
    (hcut : ∀ X ⊆ D, X.Nonempty →
      2 ≤ (outsideTargets r (insert e (insert t D)) X).card)
    (hlarge : ∀ X ⊆ D, X.Nonempty →
      (outsideTargets r (insert e D) X).card = 1 → m ≤ X.card) :
    ∃ d ∈ D, r d t ∧ ∀ X ⊆ D, X.Nonempty →
      ∃ y ∈ insert e (insert t D) \ X, ∃ z ∈ insert e (insert t D) \ X,
        y ≠ z ∧ (∃ a ∈ X, retainIncoming r t d a y) ∧
          (∃ a ∈ X, retainIncoming r t d a z) := by
  classical
  let U := insert e D
  let V := insert e (insert t D)
  let out := outsideTargets r U
  have htU : t ∉ U := ht
  have hUV : U ⊆ V := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy)
  have htarget (X : Finset α) {z : α} (hz : z ∈ outsideTargets r V X) (hzt : z ≠ t) :
      z ∈ out X := by
    obtain ⟨hzVX,ha⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzV,hzX⟩ := Finset.mem_sdiff.mp hzVX
    have hzU : z ∈ U := by
      rcases Finset.mem_insert.mp hzV with rfl | hz'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((Finset.mem_insert.mp hz').resolve_left hzt)
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hzU,hzX⟩,ha⟩
  have hout (X : Finset α) (hX : X ⊆ D) (hn : X.Nonempty) : (out X).Nonempty := by
    obtain ⟨y,hy,z,hz,hyz⟩ := Finset.one_lt_card.mp (hcut X hX hn)
    by_cases hyt : y = t
    · exact ⟨z,htarget X hz (hyt ▸ hyz.symm)⟩
    · exact ⟨y,htarget X hy hyt⟩
  let cuts := D.powerset.filter (fun X => X.Nonempty ∧ (out X).card = 1)
  have hcuts : cuts.Nonempty := by
    have hone : (out D).card ≤ 1 := by
      have hsub : out D ⊆ {e} := by
        intro y hy
        obtain ⟨hyU,hyD⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1
        exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp hyU).resolve_right hyD)
      simpa using Finset.card_le_card hsub
    have hpos := Finset.card_pos.mpr (hout D (Finset.Subset.refl _) hD)
    exact ⟨D,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),hD,by omega⟩⟩
  obtain ⟨Q,hQ,hmin⟩ := Finset.exists_min_image cuts Finset.card hcuts
  obtain ⟨hQpow,hQn,hQone⟩ := Finset.mem_filter.mp hQ
  have hQD := Finset.mem_powerset.mp hQpow
  have hQm := hlarge Q hQD hQn hQone
  have hinter_subset (A B : Finset α) {z : α} (hz : z ∈ out A) (hzB : z ∉ B)
      (hAone : (out A).card = 1) : out (A ∩ B) ⊆ out B := by
    intro y hy
    obtain ⟨hyUAB,x,hx,hxy⟩ := Finset.mem_filter.mp hy
    obtain ⟨hyU,hyAB⟩ := Finset.mem_sdiff.mp hyUAB
    obtain ⟨hxA,hxB⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyU,?_⟩,x,hxB,hxy⟩
    intro hyB
    have hyA : y ∉ A := fun hyA => hyAB (Finset.mem_inter.mpr ⟨hyA,hyB⟩)
    have hyOut : y ∈ out A := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hyU,hyA⟩,x,hxA,hxy⟩
    have hyz := Finset.card_le_one.mp (le_of_eq hAone) y hyOut z hz
    exact hzB (hyz ▸ hyB)
  have hcore (X : Finset α) (hXD : X ⊆ D) (hXn : X.Nonempty)
      (hXone : (out X).card = 1) : Q ⊆ X := by
    have hUD : X ∪ Q ⊆ D := Finset.union_subset hXD hQD
    have hID : X ∩ Q ⊆ D := (Finset.inter_subset_left).trans hXD
    have hIn : (X ∩ Q).Nonempty := by
      by_contra hn
      have hcard := Finset.card_union_add_card_inter X Q
      rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty] at hcard
      have hle := Finset.card_le_card hUD
      have hXm := hlarge X hXD hXn hXone
      omega
    obtain ⟨z,hz⟩ := hout (X ∪ Q) hUD (hXn.mono Finset.subset_union_left)
    obtain ⟨hzUXQ,x,hx,hxz⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzU,hzXQ⟩ := Finset.mem_sdiff.mp hzUXQ
    have hzX : z ∉ X := fun hz => hzXQ (Finset.mem_union_left _ hz)
    have hzQ : z ∉ Q := fun hz => hzXQ (Finset.mem_union_right _ hz)
    have hIcard : (out (X ∩ Q)).card ≤ 1 := by
      rcases Finset.mem_union.mp hx with hxX | hxQ
      · have htX : z ∈ out X := Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hzU,hzX⟩,x,hxX,hxz⟩
        exact (Finset.card_le_card (hinter_subset X Q htX hzQ hXone)).trans (le_of_eq hQone)
      · have htQ : z ∈ out Q := Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hzU,hzQ⟩,x,hxQ,hxz⟩
        rw [Finset.inter_comm]
        exact (Finset.card_le_card (hinter_subset Q X htQ hzX hQone)).trans (le_of_eq hXone)
    have hIpos := Finset.card_pos.mpr (hout (X ∩ Q) hID hIn)
    have hI : X ∩ Q ∈ cuts := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hID,hIn,by omega⟩
    have heq : X ∩ Q = Q :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hmin _ hI)
    exact heq ▸ Finset.inter_subset_left
  have hentry : ∃ d ∈ Q, r d t := by
    obtain ⟨y,hy,z,hz,hyz⟩ := Finset.one_lt_card.mp (hcut Q hQD hQn)
    by_cases hyt : y = t
    · exact hyt ▸ (Finset.mem_filter.mp hy).2
    by_cases hzt : z = t
    · exact hzt ▸ (Finset.mem_filter.mp hz).2
    exact (hyz (Finset.card_le_one.mp (le_of_eq hQone) y (htarget Q hy hyt)
      z (htarget Q hz hzt))).elim
  obtain ⟨d,hd,hdt⟩ := hentry
  refine ⟨d,hQD hd,hdt,?_⟩
  intro X hXD hXn
  have houtside {y : α} (hy : y ∈ out X) :
      y ∈ V \ X ∧ ∃ a ∈ X, retainIncoming r t d a y := by
    obtain ⟨hyUX,a,ha,hay⟩ := Finset.mem_filter.mp hy
    obtain ⟨hyU,hyX⟩ := Finset.mem_sdiff.mp hyUX
    exact ⟨Finset.mem_sdiff.mpr ⟨hUV hyU,hyX⟩,a,ha,hay,Or.inl (fun h => htU (h ▸ hyU))⟩
  by_cases htwo : 2 ≤ (out X).card
  · obtain ⟨y,hy,z,hz,hyz⟩ := Finset.one_lt_card.mp htwo
    exact ⟨y,(houtside hy).1,z,(houtside hz).1,hyz,(houtside hy).2,(houtside hz).2⟩
  · obtain ⟨y,hy⟩ := hout X hXD hXn
    have hXone : (out X).card = 1 := by
      have := Finset.card_pos.mpr ⟨y,hy⟩
      omega
    have hynt : y ≠ t := fun h => htU (h ▸ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1)
    have htX : t ∉ X := fun h => htU (Finset.mem_insert_of_mem (hXD h))
    exact ⟨y,(houtside hy).1,t,Finset.mem_sdiff.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),htX⟩,
      hynt,(houtside hy).2,d,hcore X hXD hXn hXone hd,hdt,Or.inr rfl⟩

end Directed

namespace SingleExit

variable {F : FiniteGraph} {k s : ℕ} {S : State F k s}

/-- Each nonempty subset of the family with the terminal target removed has
two outside targets, by strong connectivity and terminal avoidance. -/
theorem two_outside_targets (R : SingleExit S) (c : Fin k) (hc : c ∈ R.members)
    (X : Finset (Fin k)) (hX : X ⊆ R.members.erase c) (hne : X.Nonempty) :
    ∃ j ∈ insert R.exit R.members \ X, ∃ l ∈ insert R.exit R.members \ X,
      j ≠ l ∧ (∃ d ∈ X, S.φ.Arc d j) ∧ (∃ d ∈ X, S.φ.Arc d l) := by
  obtain ⟨d,hd⟩ := hne
  have hdR := Finset.mem_of_mem_erase (hX hd)
  have hcX : c ∉ X := fun h => Finset.notMem_erase c _ (hX h)
  have hstrong := R.strong d hdR c hc
  obtain ⟨a,ha,j,hj,haj,_⟩ := Directed.exit_on_route _ hstrong hd hcX
  have hjc := R.terminal j haj.2.1
  have hdj : d ≠ j := fun h => hj (h ▸ hd)
  have hpath := hjc.2.2 d (R.accessible hdR) hdj
  obtain ⟨b,hb,l,hl,hbl,hlt⟩ :=
    Directed.exit_on_route _ hpath hd (fun h => R.small_notMem (Finset.mem_of_mem_erase (hX h)))
  have hlacc : l ∈ S.φ.accessible := Finset.mem_filter.mpr
    ⟨Finset.mem_univ l,ReflTransGen.mono (fun _ _ h => h.2.2) _ _ hlt⟩
  have hlV : l ∈ insert R.exit R.members := by
    by_cases hlR : l ∈ R.members
    · exact Finset.mem_insert_of_mem hlR
    · rw [R.unique_exit b (Finset.mem_of_mem_erase (hX hb)) l hlacc hlR hbl.2.2]
      exact Finset.mem_insert_self _ _
  exact ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem haj.2.1,hj⟩,
    l,Finset.mem_sdiff.mpr ⟨hlV,hl⟩,Ne.symm hbl.2.1,⟨a,ha,haj.2.2⟩,b,hb,hbl.2.2⟩

end SingleExit

end
end ChenLihWu.Certificate
