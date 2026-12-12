module

public import Certificate.Colorings

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false

namespace Directed

open Relation

variable {α : Type} (r : α → α → Prop)

def Avoid (c : α) (x y : α) : Prop := x ≠ c ∧ y ≠ c ∧ r x y

theorem avoid_end_ne {c x y : α} (h : ReflTransGen (Avoid r c) x y) (hx : x ≠ c) :
    y ≠ c := by
  induction h with
  | refl => exact hx
  | tail _ hxy _ => exact hxy.2.1

/-- Loop erasure at two marked vertices, without choosing a shortest path. -/
theorem avoid_alternative {c d y : α} (hcd : c ≠ d) (h : ReflTransGen r c y) :
    ReflTransGen (Avoid r d) c y ∨ ReflTransGen (Avoid r c) d y := by
  classical
  induction h with
  | refl => exact Or.inl .refl
  | @tail x y hcx hxy ih =>
    by_cases hyc : y = c
    · subst y
      exact Or.inl .refl
    by_cases hyd : y = d
    · subst y
      exact Or.inr .refl
    rcases ih with hc | hd
    · exact Or.inl (hc.tail ⟨avoid_end_ne r hc hcd, hyd, hxy⟩)
    · exact Or.inr (hd.tail ⟨avoid_end_ne r hd hcd.symm, hyc, hxy⟩)

/-- A vertex with no route to the endpoint never occurs on this route. -/
theorem avoid_of_no_route {c x y : α} (h : ReflTransGen r x y)
    (hc : ¬ ReflTransGen r c y) : ReflTransGen (Avoid r c) x y := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head x z hxz hzy ih =>
    have hx : x ≠ c := by intro he; subst x; exact hc (hzy.head hxz)
    have hz : z ≠ c := by intro he; subst z; exact hc hzy
    exact ih.head ⟨hx,hz,hxz⟩

theorem path_within {P : Finset α} {x y : α} (hx : x ∈ P)
    (hclosed : ∀ a ∈ P, ∀ b, r a b → b ∈ P) (h : ReflTransGen r x y) :
    y ∈ P ∧ ReflTransGen (fun a b => a ∈ P ∧ b ∈ P ∧ r a b) x y := by
  induction h with
  | refl => exact ⟨hx,.refl⟩
  | @tail a b hxa hab ih =>
    have hb := hclosed a ih.1 b hab
    exact ⟨hb,ih.2.tail ⟨ih.1,hb,hab⟩⟩

/-- At the first edge entering a region, the prefix stays outside and the suffix
continues to the original destination. -/
theorem first_entry_on_route {p : α → Prop} {x o : α} (h : ReflTransGen r x o)
    (hx : ¬ p x) (ho : p o) :
    ∃ a, ¬ p a ∧ ∃ b, p b ∧ r a b ∧
      ReflTransGen (fun i j => ¬ p i ∧ ¬ p j ∧ r i j) x a ∧ ReflTransGen r b o := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact (hx ho).elim
  | @head a b hab hbo ih =>
    by_cases hb : p b
    · exact ⟨a,hx,b,hb,hab,.refl,hbo⟩
    · obtain ⟨u,hu,v,hv,huv,hpre,hsuf⟩ := ih hb
      exact ⟨u,hu,v,hv,huv,hpre.head ⟨hx,hb,hab⟩,hsuf⟩

/-- Find the first edge leaving a finite set along a rooted route. -/
theorem exit_on_route {P : Finset α} {x o : α} (h : ReflTransGen r x o)
    (hx : x ∈ P) (ho : o ∉ P) :
    ∃ a ∈ P, ∃ b, b ∉ P ∧ r a b ∧ ReflTransGen r b o := by
  obtain ⟨a,ha,b,hb,hab,_,hbo⟩ := first_entry_on_route r (p := (· ∉ P)) h (not_not_intro hx) ho
  exact ⟨a,Classical.not_not.mp ha,b,hb,hab,hbo⟩

variable [Fintype α]

def accessible (o : α) : Finset α := Finset.univ.filter (fun x => ReflTransGen r x o)

@[simp] theorem mem_accessible {o x : α} : x ∈ accessible r o ↔ ReflTransGen r x o := by
  simp [accessible]

def dominated (o c : α) : Finset α :=
  (accessible r o).filter (fun x => x ≠ c ∧ ¬ ReflTransGen (Avoid r c) x o)

@[simp] theorem mem_dominated {o c x : α} : x ∈ dominated r o c ↔
    ReflTransGen r x o ∧ x ≠ c ∧ ¬ ReflTransGen (Avoid r c) x o := by
  simp [dominated]

theorem self_not_dominated (o c : α) : c ∉ dominated r o c := by simp

theorem root_not_dominated (o c : α) : o ∉ dominated r o c := by
  simp only [mem_dominated]
  exact fun h => h.2.2 .refl

/-- Proper domination is asymmetric: a dominator can avoid its dependent. -/
theorem dominator_avoids {o c d : α} (hd : d ∈ dominated r o c) :
    ReflTransGen (Avoid r d) c o := by
  have hd' := (mem_dominated r).mp hd
  rcases avoid_alternative r hd'.2.1 hd'.1 with h | h
  · exact (hd'.2.2 h).elim
  · exact h

/-- This is the strict inclusion used in the minimal-domination-set argument. -/
theorem dominated_ssubset {o c d : α} (hd : d ∈ dominated r o c) :
    dominated r o d ⊂ dominated r o c := by
  have hd' := (mem_dominated r).mp hd
  have hcd := dominator_avoids r hd
  have hsub : dominated r o d ⊆ dominated r o c := by
    intro x hx
    have hx' := (mem_dominated r).mp hx
    have hxc : x ≠ c := by intro he; subst x; exact hx'.2.2 hcd
    refine (mem_dominated r).mpr ⟨hx'.1,hxc,?_⟩
    intro havoid
    have h := avoid_of_no_route (Avoid r c) havoid hd'.2.2
    exact hx'.2.2 (ReflTransGen.mono (fun _ _ h => ⟨h.1,h.2.1,h.2.2.2.2⟩) _ _ h)
  exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub,by
    intro he
    exact self_not_dominated r o d (he.symm ▸ hd)⟩

theorem dominated_exit {o c x y : α} (hx : x ∈ dominated r o c)
    (hy : ReflTransGen r y o) (hout : y ∉ dominated r o c) (hxy : r x y) : y = c := by
  have hx' := (mem_dominated r).mp hx
  by_contra hyc
  have hyavoid : ReflTransGen (Avoid r c) y o := by
    by_contra hn
    exact hout ((mem_dominated r).mpr ⟨hy,hyc,hn⟩)
  exact hx'.2.2 (hyavoid.head ⟨hx'.2.1,hyc,hxy⟩)

def Inside (P : Finset α) (x y : α) : Prop := x ∈ P ∧ y ∈ P ∧ r x y

def descendants (P : Finset α) (x : α) : Finset α :=
  P.filter (fun y => ReflTransGen (Inside r P) x y)

omit [Fintype α] in
theorem descendant_self {P : Finset α} {x : α} (hx : x ∈ P) :
    x ∈ descendants r P x := Finset.mem_filter.mpr ⟨hx,.refl⟩

omit [Fintype α] in
theorem descendants_closed {P : Finset α} {q x y : α}
    (hx : x ∈ descendants r P q) (hy : y ∈ P) (hxy : r x y) :
    y ∈ descendants r P q :=
  Finset.mem_filter.mpr ⟨hy,(Finset.mem_filter.mp hx).2.tail
    ⟨(Finset.mem_filter.mp hx).1,hy,hxy⟩⟩

omit [Fintype α] in
/-- A minimal reachable set is a sink strongly connected component. -/
theorem sink_family (P : Finset α) (hP : P.Nonempty) :
    ∃ Q : Finset α, Q.Nonempty ∧ Q ⊆ P ∧
      (∀ x ∈ Q, ∀ y ∈ Q, ReflTransGen (Inside r Q) x y) ∧
      (∀ x ∈ Q, ∀ y ∈ P, r x y → y ∈ Q) := by
  classical
  obtain ⟨q,hq,hmin⟩ := P.exists_min_image (fun x => (descendants r P x).card) hP
  let Q := descendants r P q
  have hsub : Q ⊆ P := Finset.filter_subset _ _
  have hclosed : ∀ x ∈ Q, ∀ y ∈ P, r x y → y ∈ Q := by
    intro x hx y hy hxy
    exact descendants_closed r hx hy hxy
  have hback (x : α) (hx : x ∈ Q) : ReflTransGen (Inside r P) x q := by
    have hxq := (Finset.mem_filter.mp hx).2
    have hsub' : descendants r P x ⊆ Q := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
        hxq.trans (Finset.mem_filter.mp hy).2⟩
    have he : descendants r P x = Q :=
      Finset.eq_of_subset_of_card_le hsub' (hmin x (hsub hx))
    have hqin : q ∈ descendants r P x := he.symm ▸ descendant_self r hq
    exact (Finset.mem_filter.mp hqin).2
  refine ⟨Q,⟨q,descendant_self r hq⟩,hsub,?_,hclosed⟩
  intro x hx y hy
  have hxy := (hback x hx).trans (Finset.mem_filter.mp hy).2
  have hp := path_within (Inside r P) hx
    (fun a ha b hab => hclosed a ha b hab.2.1 hab.2.2) hxy
  exact ReflTransGen.mono (fun _ _ h => ⟨h.1,h.2.1,h.2.2.2.2⟩) _ _ hp.2

/-- The finite rooted-digraph part of PAPER.md, Lemma 6.1(i). -/
theorem rooted_single_exit (o : α) (ha : 1 < (accessible r o).card) :
    ∃ (Q : Finset α) (e : α),
      Q.Nonempty ∧ Q ⊆ accessible r o ∧ o ∉ Q ∧
      ReflTransGen r e o ∧ e ∉ Q ∧
      (∀ c ∈ Q, c ≠ o ∧ ∀ d, ReflTransGen r d o → d ≠ c →
        ReflTransGen (Avoid r c) d o) ∧
      (∀ c ∈ Q, ∀ d ∈ Q, ReflTransGen (Inside r Q) c d) ∧
      (∃ c ∈ Q, r c e) ∧
      (∀ c ∈ Q, ∀ d, ReflTransGen r d o → d ∉ Q → r c d → d = e) := by
  classical
  obtain ⟨x,hx,hxo⟩ := Finset.exists_mem_ne ha o
  have hxdom : x ∈ dominated r o o := by
    refine (mem_dominated r).mpr ⟨(mem_accessible r).mp hx,hxo,?_⟩
    intro h
    exact avoid_end_ne r h hxo rfl
  let candidates := (accessible r o).filter (fun c => (dominated r o c).Nonempty)
  have hcan : candidates.Nonempty :=
    ⟨o,Finset.mem_filter.mpr ⟨(mem_accessible r).mpr .refl,⟨x,hxdom⟩⟩⟩
  obtain ⟨e,he,hmin⟩ := candidates.exists_min_image (fun c => (dominated r o c).card) hcan
  have heacc := (mem_accessible r).mp (Finset.mem_filter.mp he).1
  have hdom := (Finset.mem_filter.mp he).2
  have hterminal (c : α) (hc : c ∈ dominated r o e) :
      c ≠ o ∧ ∀ d, ReflTransGen r d o → d ≠ c → ReflTransGen (Avoid r c) d o := by
    have hco : c ≠ o := by intro h; subst c; exact root_not_dominated r o e hc
    refine ⟨hco,?_⟩
    intro d hd hdc
    by_contra hn
    have hdmem : d ∈ dominated r o c := (mem_dominated r).mpr ⟨hd,hdc,hn⟩
    have hcand : c ∈ candidates := Finset.mem_filter.mpr
      ⟨(mem_accessible r).mpr ((mem_dominated r).mp hc).1,⟨d,hdmem⟩⟩
    have hlt := Finset.card_lt_card (dominated_ssubset r hc)
    have hle := hmin c hcand
    omega
  obtain ⟨Q,hQ,hsub,hstrong,hclosed⟩ := sink_family r (dominated r o e) hdom
  have hQacc : Q ⊆ accessible r o := fun c hc =>
    (mem_accessible r).mpr ((mem_dominated r).mp (hsub hc)).1
  have ho : o ∉ Q := fun h => root_not_dominated r o e (hsub h)
  have heout : e ∉ Q := fun h => self_not_dominated r o e (hsub h)
  have hunique : ∀ c ∈ Q, ∀ d, ReflTransGen r d o → d ∉ Q → r c d → d = e := by
    intro c hc d hd hdQ hcd
    have hdP : d ∉ dominated r o e := fun hp => hdQ (hclosed c hc d hp hcd)
    exact dominated_exit r (hsub hc) hd hdP hcd
  obtain ⟨q,hq⟩ := hQ
  obtain ⟨c,hc,d,hd,hcd,hdo⟩ := exit_on_route r ((mem_accessible r).mp (hQacc hq)) hq ho
  have hde : d = e := hunique c hc d hdo hd hcd
  refine ⟨Q,e,⟨q,hq⟩,hQacc,ho,heacc,heout,?_,hstrong,?_,hunique⟩
  · exact fun c hc => hterminal c (hsub hc)
  · exact ⟨c,hc,hde ▸ hcd⟩

end Directed

/-- Lemma 6.1(i), proved from finite directed reachability alone. -/
theorem single_exit_exists {F : FiniteGraph} {k s : ℕ} (S : State F k s) :
    Nonempty (SingleExit S) := by
  have ha : 1 < (Directed.accessible S.φ.Arc S.φ.small).card := by
    change 1 < S.φ.a
    have := S.accessible_ge
    omega
  obtain ⟨Q,e,hQ,hacc,hsmall,heacc,heout,hterm,hstrong,hexit,hunique⟩ :=
    Directed.rooted_single_exit S.φ.Arc S.φ.small ha
  refine ⟨{
    members := Q
    exit := e
    nonempty := hQ
    accessible := hacc
    small_notMem := hsmall
    exit_accessible := ?_
    exit_notMem := heout
    terminal := ?_
    strong := hstrong
    has_exit := hexit
    unique_exit := ?_ }⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,heacc⟩
  · intro c hc
    refine ⟨hacc hc,(hterm c hc).1,?_⟩
    intro d hd hdc
    exact (hterm c hc).2 d (Finset.mem_filter.mp hd).2 hdc
  · intro c hc d hd hdout hcd
    exact hunique c hc d (Finset.mem_filter.mp hd).2 hdout hcd

end
end ChenLihWu.Certificate
