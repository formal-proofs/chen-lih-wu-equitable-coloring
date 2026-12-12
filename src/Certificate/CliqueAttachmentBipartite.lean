module

public import Certificate.CliqueAttachmentCut
public import Certificate.CliqueAttachmentStar

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open SimpleGraph
open scoped BigOperators

variable {F : FiniteGraph} {k s : ℕ}

/-- One missing cross edge supplies a mixed pair. The rest of the two
independent shores can be colored in same-shore pairs. -/
private theorem color_shores_with_pair {L R : Finset F.Vertex} {x y : F.Vertex}
    (hk : Odd k) (hL : L.card = k) (hR : R.card = k) (hd : Disjoint L R)
    (hx : x ∈ L) (hy : y ∈ R) (hmiss : ¬ F.graph.Adj x y)
    (hiL : Independent F (L.erase x)) (hiR : Independent F (R.erase y)) :
    ∃ P : ClassPartition F k, P.used = L ∪ R ∧ ∀ c, (P.cls c).card = 2 := by
  classical
  obtain ⟨a,ha⟩ := hk
  let j : Fin k := ⟨0,by omega⟩
  let I := (Finset.univ : Finset (Fin k)).erase j
  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hd hx (h.symm ▸ hy)
  let M : Finset F.Vertex := {x,y}
  have hMi : Independent F M := by
    intro u hu v hv huv
    simp only [M,Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv.ne rfl
    · exact hmiss huv
    · exact hmiss huv.symm
    · exact huv.ne rfl
  let empty : ClassPartition F k := ⟨fun _ => ∅, by simp [Independent], by simp⟩
  have hempty : empty.used = ∅ := by ext v; simp [ClassPartition.mem_used, empty]
  obtain ⟨P, hPU, hj, hother⟩ := empty.add_set j M (by simp [hempty]) hMi (by simp [empty])
  have hused : P.used = M := by simpa [hempty] using hPU
  have hyL : y ∉ L := fun hl => Finset.disjoint_left.mp hd hl hy
  have hxR : x ∉ R := fun hr => Finset.disjoint_left.mp hd hx hr
  have hfresh : Disjoint P.used (L.erase x ∪ R.erase y) := by
    simp [hused, M, Finset.disjoint_insert_left, hxR, hyL]
  have hLc : (L.erase x).card = 2 * a := by rw [Finset.card_erase_of_mem hx, hL]; omega
  have hRc : (R.erase y).card = 2 * a := by rw [Finset.card_erase_of_mem hy, hR]; omega
  have hIc : I.card = 2 * a := by simp [I]; omega
  obtain ⟨Q, hQ, hsize⟩ := P.fill_pairs (L.erase x) (R.erase y) I hfresh
    (hd.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hiL hiR
    ⟨a, by omega⟩ ⟨a, by omega⟩ (by omega)
    (fun c hc _ _ v hv => by simp [hother c (Finset.mem_erase.mp hc).1, empty] at hv)
  refine ⟨Q, ?_, fun c => ?_⟩
  · rw [hQ, hused]
    ext v
    simp only [M, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_erase]
    grind
  · rw [hsize]
    by_cases hc : c = j
    · subst c
      simp [hj, M, empty, I, hxy]
    · simp [hother c hc, empty, I, hc]

set_option maxHeartbeats 800000 in
/-- Two missing edges incident with the same vertex leave a colorable block
with at most four edges to its complement. -/
private theorem Minimal.excludes_near_bipartite (hm : Minimal k s F) (ho : Odd k)
    {L R : Finset F.Vertex} (hL : L.card = k) (hR : R.card = k) (hd : Disjoint L R)
    {x : F.Vertex} (hx : x ∈ L) (hcross : ∀ u ∈ L.erase x, ∀ v ∈ R, F.graph.Adj u v)
    (hmany : (R.filter (fun v => ¬ F.graph.Adj x v)).card ≤ 2)
    (hcut : 2 * (R.filter (fun v => ¬ F.graph.Adj x v)).card < k)
    (hmiss : ∃ y ∈ R, ¬ F.graph.Adj x y) : False := by
  classical
  obtain ⟨y,hy,hxy⟩ := hmiss
  let D := R.filter (fun v => ¬ F.graph.Adj x v)
  let Y := Finset.univ \ (L ∪ R)
  have hyD : y ∈ D := Finset.mem_filter.mpr ⟨hy,hxy⟩
  have hdL : Disjoint L Y := Finset.disjoint_left.mpr fun _ hv hw =>
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ hv)
  have hdR : Disjoint R Y := Finset.disjoint_left.mpr fun _ hv hw =>
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ hv)
  have hsee (v : F.Vertex) (hv : v ∈ R) (hn : v ∉ D) (u : F.Vertex) (hu : u ∈ L) :
      F.graph.Adj v u := by
    by_cases h : u = x
    · subst u
      exact (not_not.mp (fun hn' => hn (Finset.mem_filter.mpr ⟨hv,hn'⟩))).symm
    · exact (hcross u (Finset.mem_erase.mpr ⟨h,hu⟩) v hv).symm
  have hiL : Independent F (L.erase x) := by
    intro u hu v hv ha
    have hdis : Disjoint R ({v} : Finset F.Vertex) := Finset.disjoint_left.mpr fun z hz hv' =>
      Finset.disjoint_left.mp hd ((Finset.mem_singleton.mp hv').symm ▸ Finset.mem_of_mem_erase hv) hz
    have hb := hm.degree_budget_of_neighbors u hdis (hcross u hu)
    have hpos : 0 < (neighbors F {v} u).card :=
      Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,ha⟩⟩
    omega
  have hdD : (D.erase y).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hyD]
    change D.card ≤ 2 at hmany
    omega
  have hiR : Independent F (R.erase y) := by
    have hmiss' (u : F.Vertex) (hu : u ∈ R) (hn : u ∉ D) (v : F.Vertex) (hv : v ∈ R) :
        ¬ F.graph.Adj u v := by
      intro ha
      have hdis : Disjoint L ({v} : Finset F.Vertex) := Finset.disjoint_left.mpr fun z hz hv' =>
        Finset.disjoint_left.mp hd hz ((Finset.mem_singleton.mp hv').symm ▸ hv)
      have hb := hm.degree_budget_of_neighbors u hdis (hsee u hu hn)
      have hpos : 0 < (neighbors F {v} u).card :=
        Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,ha⟩⟩
      omega
    intro u hu v hv ha
    have hu' := Finset.mem_erase.mp hu
    have hv' := Finset.mem_erase.mp hv
    by_cases huD : u ∈ D
    · by_cases hvD : v ∈ D
      · exact ha.ne (Finset.card_le_one.mp hdD u (Finset.mem_erase.mpr ⟨hu'.1,huD⟩)
          v (Finset.mem_erase.mpr ⟨hv'.1,hvD⟩))
      · exact hmiss' v hv'.2 hvD u hu'.2 ha.symm
    · exact hmiss' u hu'.2 huD v hv'.2 ha
  obtain ⟨P,hPU,hP⟩ := color_shores_with_pair ho hL hR hd hx hy hxy hiL hiR
  apply hm.excludes_small_cut P 2 (by decide) hP
  rw [hPU]
  change (∑ v ∈ L ∪ R, (neighbors F Y v).card) < k
  rw [Finset.sum_union hd]
  have hl : (∑ v ∈ L, (neighbors F Y v).card) ≤ D.card := by
    have hsplit := Finset.sum_erase_add (f := fun v => (neighbors F Y v).card) L hx
    have hZero (v : F.Vertex) (hv : v ∈ L.erase x) : (neighbors F Y v).card = 0 := by
      have h := hm.degree_budget_of_neighbors v hdR (hcross v hv)
      omega
    have hz := Finset.sum_eq_zero hZero
    have hX := hm.degree_budget_of_neighbors x (hdR.mono_left (Finset.sdiff_subset : R \ D ⊆ R))
      (fun v hv => by
        by_contra hn
        exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1,hn⟩))
    have hDsub : D ⊆ R := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hDsub,hR] at hX
    have hDc : D.card ≤ k := hR ▸ Finset.card_le_card hDsub
    omega
  have hr : (∑ v ∈ R, (neighbors F Y v).card) ≤ D.card := by
    have hsum := Finset.sum_le_sum (s := R) (g := fun v => if v ∈ D then 1 else 0)
      (f := fun v => (neighbors F Y v).card) (fun v hv => by
        by_cases h : v ∈ D
        · rw [ite_eq_left h]
          have hb := hm.degree_budget_of_neighbors v (hdL.mono_left (Finset.erase_subset _ _))
            (fun u hu => (hcross u hu v hv).symm)
          rw [Finset.card_erase_of_mem hx,hL] at hb
          omega
        · rw [ite_eq_right h]
          have hb := hm.degree_budget_of_neighbors v hdL (hsee v hv h)
          omega)
    rw [← Finset.sum_filter] at hsum
    have he : R.filter (fun v => v ∈ D) = D := by
      ext v
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun h => ⟨(Finset.mem_filter.mp h).1,h⟩⟩
    simpa [he] using hsum
  change D.card ≤ 2 at hmany
  change 2 * D.card < k at hcut
  omega

set_option maxHeartbeats 800000 in
/-- At most two new edges at the hub cannot create a forbidden odd biclique. -/
theorem AddedStar.no_odd_biclique_of_small_cut {Y : Finset F.Vertex} (A : AddedStar F Y)
    (hm : Minimal k s F) (hc : A.leaves.card ≤ 2) (hcut : 2 * A.leaves.card < k) (ho : Odd k) :
    ¬ completeBipartiteGraph (Fin k) (Fin k) ⊑ A.graph.graph := by
  classical
  rintro ⟨f⟩
  let L := Finset.univ.image (fun i : Fin k => (f (.inl i)).val)
  let R := Finset.univ.image (fun i : Fin k => (f (.inr i)).val)
  have hL : L.card = k := by
    have hi : Function.Injective (fun i : Fin k => (f (.inl i)).val) :=
      Subtype.val_injective.comp (f.injective.comp Sum.inl_injective)
    rw [Finset.card_image_of_injective _ hi,
      Finset.card_univ,Fintype.card_fin]
  have hR : R.card = k := by
    have hi : Function.Injective (fun i : Fin k => (f (.inr i)).val) :=
      Subtype.val_injective.comp (f.injective.comp Sum.inr_injective)
    rw [Finset.card_image_of_injective _ hi,
      Finset.card_univ,Fintype.card_fin]
  have hd : Disjoint L R := Finset.disjoint_left.mpr fun _ hl hr => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hr
    have hd : (Sum.inr j : Fin k ⊕ Fin k) = Sum.inl i := f.injective (Subtype.ext he)
    cases hd
  have hcross (v : F.Vertex) (hv : v ∈ L) (w : F.Vertex) (hw : w ∈ R) :
      F.graph.Adj v w ∨ (v = A.hub ∧ w ∈ A.leaves) ∨ (w = A.hub ∧ v ∈ A.leaves) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    exact A.adj.mp (f.toHom.map_adj (by simp))
  have hbad (U V : Finset F.Vertex) (hU : U.card = k) (hV : V.card = k) (hUV : Disjoint U V)
      (hUhub : A.hub ∈ U)
      (hcross : ∀ u ∈ U, ∀ v ∈ V, F.graph.Adj u v ∨
        (u = A.hub ∧ v ∈ A.leaves) ∨ (v = A.hub ∧ u ∈ A.leaves))
      (hmiss : ∃ v ∈ V, ¬ F.graph.Adj A.hub v) : False := by
    have hHub : A.hub ∉ V := fun hv => Finset.disjoint_left.mp hUV hUhub hv
    have hle : (V.filter (fun v => ¬ F.graph.Adj A.hub v)).card ≤ A.leaves.card := by
      apply Finset.card_le_card
      intro v hv
      obtain ⟨hv,hn⟩ := Finset.mem_filter.mp hv
      rcases (hcross A.hub hUhub v hv).resolve_left hn with h | ⟨he,_⟩
      · exact h.2
      · exact (hHub (he ▸ hv)).elim
    apply hm.excludes_near_bipartite ho hU hV hUV hUhub _ (hle.trans hc) (by omega) hmiss
    intro u hu v hv
    rcases hcross u (Finset.mem_of_mem_erase hu) v hv with h | ⟨he,_⟩ | ⟨he,_⟩
    · exact h
    · exact ((Finset.mem_erase.mp hu).1 he).elim
    · exact (hHub (he ▸ hv)).elim
  by_cases h : ∀ v ∈ L, ∀ w ∈ R, F.graph.Adj v w
  · exact hm.admissible.no_odd_complete_bipartite_copy ho
      (completeBipartiteGraph_isContained_iff.mpr ⟨L, R, by simpa using hL, by simpa using hR, h⟩)
  · push Not at h
    obtain ⟨v,hv,w,hw,hn⟩ := h
    rcases (hcross v hv w hw).resolve_left hn with ⟨he,_⟩ | ⟨he,_⟩
    · exact hbad L R hL hR hd (he ▸ hv) hcross ⟨w,hw,he ▸ hn⟩
    · exact hbad R L hR hL hd.symm (he ▸ hw)
        (fun w hw v hv => (hcross v hv w hw).imp (fun ha => ha.symm) (fun ha => ha.symm))
        ⟨v,hv,fun ha => hn (he.symm ▸ ha.symm)⟩

theorem AddedStar.no_odd_biclique {Y : Finset F.Vertex} (A : AddedStar F Y)
    (hm : Minimal k s F) (hk : 4 ≤ k) (hc : A.leaves.card ≤ 2) (ho : Odd k) :
    ¬ completeBipartiteGraph (Fin k) (Fin k) ⊑ A.graph.graph := by
  apply A.no_odd_biclique_of_small_cut hm hc _ ho
  obtain ⟨a,ha⟩ := ho
  omega

end
end ChenLihWu.Certificate
