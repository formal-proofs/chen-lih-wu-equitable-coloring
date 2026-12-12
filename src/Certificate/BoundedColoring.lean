module

public import Certificate.CountListColor
public import Certificate.CliqueAttachmentStar

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open SimpleGraph

variable {F : FiniteGraph}

private theorem clique_card_of_degree {X : Finset F.Vertex} (hX : Clique F X)
    {v : F.Vertex} (hv : v ∈ X) :
    (neighbors F X v).card + 1 = X.card := by
  have he : neighbors F X v = X.erase v := by
    ext w
    simp only [neighbors, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hw, ha⟩ => ⟨ha.ne.symm, hw⟩,
      fun ⟨hne, hw⟩ => ⟨hw, hX v hv w hw hne.symm⟩⟩
  rw [he]
  exact Finset.card_erase_add_one hv

/-- Brooks' bound for palettes at least three, with the excluded clique
stated in the ambient vertex set. -/
theorem colorable_on_of_degree (X : Finset F.Vertex) {p : ℕ} (hp : 3 ≤ p)
    (hd : ∀ v ∈ X, (neighbors F X v).card ≤ p)
    (hK : ∀ Q ⊆ X, Q.card ≠ p + 1 ∨ ¬ Clique F Q) :
    ∃ f : F.Vertex → Fin p, ProperFromLists F X (fun _ => Finset.univ) f := by
  classical
  let color₀ : Fin p := ⟨0, by omega⟩
  let : Nonempty (Fin p) := ⟨color₀⟩
  by_cases hX : X.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX]
    exact ⟨fun _ => color₀, by simp [ProperFromLists]⟩
  have restrictDegree {Y : Finset F.Vertex} (hYX : Y ⊆ X) :
      ∀ v ∈ Y, (neighbors F Y v).card ≤ p :=
    fun v hv => (count_neighbors_mono hYX v).trans (hd v (hYX hv))
  have restrictClique {Y : Finset F.Vertex} (hYX : Y ⊆ X) :
      ∀ Q ⊆ Y, Q.card ≠ p + 1 ∨ ¬ Clique F Q :=
    fun Q hQ => hK Q (hQ.trans hYX)
  have join (L R : Finset F.Vertex) (hcover : L ∪ R = X)
      (hcut : ∀ v ∈ L \ R, ∀ w ∈ R \ L, ¬ F.graph.Adj v w)
      (f g : F.Vertex → Fin p)
      (hf : ProperFromLists F L (fun _ => Finset.univ) f)
      (hg : ProperFromLists F R (fun _ => Finset.univ) g)
      (hagree : ∀ v ∈ L ∩ R, f v = g v) :
      ∃ h : F.Vertex → Fin p, ProperFromLists F X (fun _ => Finset.univ) h := by
    let h (v : F.Vertex) := if v ∈ L then f v else g v
    have hl (v : F.Vertex) (hv : v ∈ L) : h v = f v := ite_eq_left hv
    have hr (v : F.Vertex) (hv : v ∈ R) : h v = g v := by
      by_cases hvL : v ∈ L
      · exact (hl v hvL).trans (hagree v (Finset.mem_inter.mpr ⟨hvL,hv⟩))
      · exact ite_eq_right hvL
    refine ⟨h, fun _ _ => Finset.mem_univ _, ?_⟩
    intro u hu v hv huv
    rcases Finset.mem_union.mp (hcover.symm ▸ hu) with hu | hu <;>
      rcases Finset.mem_union.mp (hcover.symm ▸ hv) with hv | hv
    · rw [hl u hu, hl v hv]
      exact hf.2 u hu v hv huv
    · by_cases huR : u ∈ R
      · rw [hr u huR, hr v hv]
        exact hg.2 u huR v hv huv
      by_cases hvL : v ∈ L
      · rw [hl u hu, hl v hvL]
        exact hf.2 u hu v hvL huv
      exact (hcut u (Finset.mem_sdiff.mpr ⟨hu,huR⟩) v (Finset.mem_sdiff.mpr ⟨hv,hvL⟩) huv).elim
    · by_cases huL : u ∈ L
      · rw [hl u huL, hl v hv]
        exact hf.2 u huL v hv huv
      by_cases hvR : v ∈ R
      · rw [hr u hu, hr v hvR]
        exact hg.2 u hu v hvR huv
      exact (hcut v (Finset.mem_sdiff.mpr ⟨hv,hvR⟩) u (Finset.mem_sdiff.mpr ⟨hu,huL⟩) huv.symm).elim
    · rw [hr u hu, hr v hv]
      exact hg.2 u hu v hv huv
  by_cases hconn : ConnectedOn F X
  swap
  · unfold ConnectedOn at hconn
    push Not at hconn
    obtain ⟨u, hu, v, hv, hvu⟩ := hconn
    let L := piece F X u
    let R := X \ L
    have hLs := piece_sub X u
    have hRs : R ⊆ X := Finset.sdiff_subset
    have huL : u ∈ L := mem_piece_self hu
    have hvL : v ∉ L := fun h => hvu (Finset.mem_filter.mp h).2
    have hLlt : L.card < X.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hLs, fun e => hvL (e.symm ▸ hv)⟩)
    have hRlt : R.card < X.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hRs, fun e => (Finset.mem_sdiff.mp (e.symm ▸ hu)).2 huL⟩)
    obtain ⟨f,hf⟩ := colorable_on_of_degree L hp (restrictDegree hLs) (restrictClique hLs)
    obtain ⟨g,hg⟩ := colorable_on_of_degree R hp (restrictDegree hRs) (restrictClique hRs)
    refine join L R (by rw [Finset.union_comm]; exact Finset.sdiff_union_of_subset hLs) ?_ f g hf hg ?_
    · intro x hx y hy ha
      have hyR : y ∈ R := (Finset.mem_sdiff.mp hy).1
      exact (Finset.mem_sdiff.mp hyR).2 (piece_closed (Finset.mem_sdiff.mp hx).1 (hRs hyR) ha)
    · intro x hx
      obtain ⟨hxL,hxR⟩ := Finset.mem_inter.mp hx
      exact ((Finset.mem_sdiff.mp hxR).2 hxL).elim
  by_cases hslack : ∃ v ∈ X, (neighbors F X v).card < p
  · obtain ⟨v,hv,hdv⟩ := hslack
    apply ProperFromLists.of_slack hconn hv
    · simpa using hd
    · simpa using hdv
  have hreg (v : F.Vertex) (hv : v ∈ X) : (neighbors F X v).card = p := by
    have h := hd v hv
    have hn : ¬ (neighbors F X v).card < p := fun he => hslack ⟨v,hv,he⟩
    omega
  by_cases hnc : NoCutOn F X
  · obtain ⟨v,hv⟩ := hX
    have hn : ¬ Clique F X := by
      intro hcl
      have h := clique_card_of_degree hcl hv
      rw [hreg v hv] at h
      exact (hK X (Finset.Subset.refl _)).elim (fun hn => hn h.symm) (fun hn => hn hcl)
    exact regular_from_uniform_list hconn hnc hn hp hreg Finset.univ (by simp)
  · unfold NoCutOn ConnectedOn at hnc
    push Not at hnc
    obtain ⟨r,hr,u,hu,v,hv,hvu⟩ := hnc
    let L := insert r (piece F (X.erase r) u)
    let R := insert r (X \ L)
    have hLs : L ⊆ X := Finset.insert_subset_iff.mpr
      ⟨hr,(piece_sub _ _).trans (Finset.erase_subset _ _)⟩
    have hRs : R ⊆ X := Finset.insert_subset_iff.mpr ⟨hr,Finset.sdiff_subset⟩
    have huL : u ∈ L := Finset.mem_insert_of_mem (mem_piece_self hu)
    have hrL : r ∈ L := Finset.mem_insert_self _ _
    have hvL : v ∉ L := fun h => (Finset.mem_insert.mp h).elim (Finset.mem_erase.mp hv).1
      (fun h => hvu (Finset.mem_filter.mp h).2)
    have huR : u ∉ R := fun h => (Finset.mem_insert.mp h).elim (Finset.mem_erase.mp hu).1
      (fun h => (Finset.mem_sdiff.mp h).2 huL)
    have hLlt : L.card < X.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hLs, fun e => hvL (e.symm ▸ Finset.mem_of_mem_erase hv)⟩)
    have hRlt : R.card < X.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hRs, fun e => huR (e.symm ▸ Finset.mem_of_mem_erase hu)⟩)
    obtain ⟨f,hf⟩ := colorable_on_of_degree L hp (restrictDegree hLs) (restrictClique hLs)
    obtain ⟨g,hg⟩ := colorable_on_of_degree R hp (restrictDegree hRs) (restrictClique hRs)
    let e := Equiv.swap (g r) (f r)
    have hgr : ProperFromLists F R (fun _ => Finset.univ) (e ∘ g) :=
      ⟨fun _ _ => Finset.mem_univ _, fun x hx y hy ha h => hg.2 x hx y hy ha (e.injective h)⟩
    have hcover : L ∪ R = X := by
      apply Finset.Subset.antisymm (Finset.union_subset hLs hRs)
      intro x hx
      by_cases hxL : x ∈ L
      · exact Finset.mem_union_left _ hxL
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hx,hxL⟩))
    refine join L R hcover ?_ f (e ∘ g) hf hgr ?_
    · intro x hx y hy ha
      obtain ⟨hxL,hxR⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hyR,hyL⟩ := Finset.mem_sdiff.mp hy
      have hxr : x ≠ r := fun h => hxR (h.symm ▸ Finset.mem_insert_self _ _)
      have hyr : y ≠ r := fun h => hyL (h.symm ▸ hrL)
      have hxP := (Finset.mem_insert.mp hxL).resolve_left hxr
      exact hyL (Finset.mem_insert_of_mem (piece_closed hxP (Finset.mem_erase.mpr ⟨hyr,hRs hyR⟩) ha))
    · intro x hx
      obtain ⟨hxL,hxR⟩ := Finset.mem_inter.mp hx
      obtain rfl := (Finset.mem_insert.mp hxR).resolve_right (fun h => (Finset.mem_sdiff.mp h).2 hxL)
      exact (Equiv.swap_apply_left _ _).symm
termination_by X.card
decreasing_by all_goals assumption

theorem FiniteGraph.colorable_of_degree {p : ℕ} (hp : 3 ≤ p)
    (hd : ∀ v, (neighbors F Finset.univ v).card ≤ p)
    (hK : ¬ SimpleGraph.completeGraph (Fin (p+1)) ⊑ F.graph) :
    F.graph.Colorable p := by
  obtain ⟨f,hf⟩ := colorable_on_of_degree Finset.univ hp (fun v _ => hd v)
    (fun Q _ => or_iff_not_imp_left.mpr (fun h he => hK (copy_of_clique (not_ne_iff.mp h) he)))
  exact ⟨SimpleGraph.Coloring.mk f (fun ha => hf.2 _ (Finset.mem_univ _) _ (Finset.mem_univ _) ha)⟩

end
end ChenLihWu.Certificate
