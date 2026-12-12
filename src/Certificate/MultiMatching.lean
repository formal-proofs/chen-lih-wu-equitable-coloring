module

public import Certificate.DefectSoloChain
public import Certificate.ExceptionalRouting
public import Certificate.SparseComplement

@[expose] public section

namespace ChenLihWu.Certificate.State

noncomputable section
attribute [local instance] Classical.propDecidable

variable {F : FiniteGraph} {k s : ℕ}

/-- Lemma 6.6: an exceptional vertex forces the single-exit family to have
only one member. -/
theorem exceptional_empty_of_family_size (hm : Minimal k s F) (S : State F k s)
    (hmove : MovePreservation (F := F) (k := k) (s := s))
    (R : SingleExit S) (c : Fin k) (hc : c ∈ R.members)
    (hr : 2 ≤ R.members.card) : S.φ.exceptional c = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hyB,htwo,hres,w,hw,hyw,hmiss⟩ := Finset.mem_filter.mp hy
  obtain ⟨z,hz,hwcol⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  have hwz : w ∈ S.φ.cls z := by simpa [Almost.cls,fiber] using hwcol
  have hzc : z ≠ c := fun he => (Finset.mem_sdiff.mp hw).2 (he ▸ hwz)
  obtain ⟨_,hR,_⟩ := S.exceptional_routes hm hmove R c hc hyB htwo hres z hz hzc hwz
    hyw hmiss
  simp [hR] at hr

private theorem clique_residual_lower {B : Finset F.Vertex} {b : ℕ}
    {blocks : Finset (Finset F.Vertex)} (hblocks : ResidualCliqueFamily F b B blocks)
    {y : F.Vertex} (hy : ∃ Q ∈ blocks, y ∈ Q) :
    b - 1 ≤ (neighbors F B y).card := by
  obtain ⟨Q,hQ,hyQ⟩ := hy
  obtain ⟨hQB,hcard,hclique,_⟩ := hblocks.2 Q hQ
  have hle := Finset.card_le_card (clique_erase_neighbors hQB hclique hyQ)
  rwa [Finset.card_erase_of_mem hyQ,hcard] at hle

private theorem covered_class_degree (hm : Minimal k s F) (S : State F k s)
    (c : Fin k) (hc : c ∈ S.φ.accessible)
    {blocks : Finset (Finset F.Vertex)}
    (hblocks : ResidualCliqueFamily F S.φ.b S.φ.B blocks)
    {y : F.Vertex} (hy : y ∈ S.φ.B)
    (hcover : (neighbors F (S.φ.cls c) y).card = 1 ∨ ∃ Q ∈ blocks, y ∈ Q) :
    (neighbors F (S.φ.cls c) y).card ≤ 2 := by
  rcases hcover with hs | hQ
  · omega
  · have h := clique_residual_lower hblocks hQ
    have hsum := S.φ.residual_class_degree_add hm c hc y hy
    omega

private theorem covered_misses_return (S : State F k s) (c : Fin k)
    (hnoException : S.φ.exceptional c = ∅)
    {blocks : Finset (Finset F.Vertex)}
    (hblocks : ResidualCliqueFamily F S.φ.b S.φ.B blocks)
    {y w : F.Vertex} (hy : y ∈ S.φ.B)
    (hcover : (neighbors F (S.φ.cls c) y).card = 1 ∨ ∃ Q ∈ blocks, y ∈ Q)
    (hdeg : (neighbors F (S.φ.cls c) y).card = 2)
    (hw : w ∈ S.φ.A \ S.φ.cls c) (hmiss : ∀ v ∈ S.φ.cls c, ¬ F.graph.Adj w v) :
    ¬ F.graph.Adj y w := by
  intro ha
  have hQ := hcover.resolve_left (by omega)
  have he : y ∈ S.φ.exceptional c := Finset.mem_filter.mpr
    ⟨hy,hdeg,clique_residual_lower hblocks hQ,w,hw,ha,hmiss⟩
  simp [hnoException] at he

/-- Lemma 6.8(i) follows from the two-vertex return after excluding solo
neighbors from the Hall defect and coloring its residual complement. -/
theorem light_matching_of_pair_returns (hm : Minimal k s F) (S : State F k s)
    (c : Fin k) (hc : S.φ.Terminal c) (hb : 2 ≤ S.φ.b)
    (hmove : MovePreservation (F := F) (k := k) (s := s))
    (hreturn : S.PairReturns c) (htwo : 2 ≤ (S.φ.nonlight c).card)
    (hnoException : S.φ.exceptional c = ∅)
    (blocks : Finset (Finset F.Vertex))
    (hblocks : ResidualCliqueFamily F S.φ.b S.φ.B blocks)
    (Y : Finset F.Vertex) (hY : Y ⊆ S.φ.B) (hI : Independent F Y)
    (hcover : ∀ y ∈ Y, (neighbors F (S.φ.cls c) y).card = 1 ∨
      ∃ Q ∈ blocks, y ∈ Q) : Nonempty (NeighborMatching F Y (S.φ.light c)) := by
  have hdegree (y : F.Vertex) (hy : y ∈ Y) :=
    covered_class_degree hm S c hc.1 hblocks (hY hy) (hcover y hy)
  apply light_matching_of_returns hm S c hc hmove hreturn htwo Y hY hI hdegree
  · intro y hy hdeg w hw hmiss
    exact covered_misses_return S c hnoException hblocks (hY hy) (hcover y hy) hdeg hw hmiss
  · intro U hUY
    dsimp only
    intro hcard hNtwo
    have hUB := hUY.trans hY
    have hIU : Independent F U := fun x hx y hy => hI x (hUY hx) y (hUY hy)
    have hnsolo := S.defect_has_no_solo hm c hc U hUB hIU
      (fun y hy => hdegree y (hUY hy)) hNtwo
    exact S.sparse_clique_complement hm c hc.1 hb blocks hblocks U _ U hUB hIU (Finset.Subset.refl _)
      (fun y hy => (hcover y (hUY hy)).resolve_left (hnsolo y hy))
      (fun _ hv => (mem_contacts.mp hv).1) (by omega) hNtwo

/-- Lemma 6.8(ii). In a deficient set, the light matching on the covered
vertices already exhausts the non-high neighborhood. -/
theorem augmented_matching_of_common_return (hm : Minimal k s F) (S : State F k s)
    (c : Fin k) (hc : S.φ.Terminal c) (hb : 2 ≤ S.φ.b)
    (hmove : MovePreservation (F := F) (k := k) (s := s))
    (htwo : 2 ≤ (S.φ.high c).card) (hnoException : S.φ.exceptional c = ∅)
    (w : F.Vertex) (hreturn : ∀ x₁ ∈ S.φ.high c, ∀ x₂ ∈ S.φ.high c,
      x₁ ≠ x₂ → S.PairReturn c x₁ x₂ w)
    (blocks : Finset (Finset F.Vertex))
    (hblocks : ResidualCliqueFamily F S.φ.b S.φ.B blocks)
    (Y : Finset F.Vertex) (hY : Y ⊆ S.φ.B)
    (hcover : ∀ y ∈ Y, (neighbors F (S.φ.cls c) y).card = 1 ∨ ∃ Q ∈ blocks, y ∈ Q)
    (M : NeighborMatching F Y (S.φ.light c))
    (z : F.Vertex) (hz : z ∈ S.φ.B) (hzdeg : (neighbors F (S.φ.cls c) z).card = 2)
    (hI : Independent F (insert z Y)) (hzmiss : ¬ F.graph.Adj w z) :
    Nonempty (NeighborMatching F (insert z Y) (S.φ.nonhigh c)) := by
  classical
  let L := S.φ.nonhigh c
  have hLL : S.φ.light c ⊆ L := S.φ.light_sub_nonhigh c
  have hdiff : S.φ.cls c \ L = S.φ.high c := by
    ext x
    simp [L,Almost.nonhigh,Almost.high,not_le]
    exact Or.inl
  have hZB : insert z Y ⊆ S.φ.B := Finset.insert_subset hz hY
  have hdegree (y : F.Vertex) (hy : y ∈ insert z Y) :
      (neighbors F (S.φ.cls c) y).card ≤ 2 := by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · omega
    · exact covered_class_degree hm S c hc.1 hblocks (hY hy) (hcover y hy)
  apply matching_of_returns hm S c hc hmove L (Finset.filter_subset _ _) hLL
    (hdiff.symm ▸ htwo) (insert z Y) hZB hI hdegree
  · intro x₁ hx₁ x₂ hx₂ hne
    have hw := hreturn x₁ (hdiff ▸ hx₁) x₂ (hdiff ▸ hx₂) hne
    refine ⟨w,hw,?_⟩
    intro y hy hd
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact fun ha => hzmiss ha.symm
    · exact covered_misses_return S c hnoException hblocks (hY hy) (hcover y hy) hd hw.1 hw.2.1
  · intro U hUZ
    dsimp only
    intro hcount hNtwo
    let N := contacts F L U
    let V := U.erase z
    have hVU : V ⊆ U := Finset.erase_subset _ _
    have hVY : V ⊆ Y := by
      intro y hy
      obtain ⟨hne,hyU⟩ := Finset.mem_erase.mp hy
      exact (Finset.mem_insert.mp (hUZ hyU)).resolve_left hne
    let f (y : {y // y ∈ V}) := (M.embedding ⟨y.val,hVY y.property⟩).val
    have hf : Function.Injective f := by
      intro x y he
      exact Subtype.ext
        (congrArg (fun v : {v // v ∈ Y} => v.val) (M.embedding.injective (Subtype.ext he)))
    let P := V.attach.image f
    have hPcard : P.card = V.card := by
      simp [P,Finset.card_image_of_injective _ hf]
    have hPN : P ⊆ N := by
      intro v hv
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hv
      exact mem_contacts.mpr ⟨hLL (M.embedding ⟨y.val,hVY y.property⟩).property,
        y.val,hVU y.property,M.adjacent ⟨y.val,hVY y.property⟩⟩
    have hVcard : N.card ≤ V.card := by
      change N.card + 1 = U.card at hcount
      by_cases hzU : z ∈ U
      · change N.card ≤ (U.erase z).card
        rw [Finset.card_erase_of_mem hzU]
        omega
      · simpa [V,Finset.erase_eq_of_notMem hzU] using (show N.card ≤ U.card by omega)
    have hNL : N ⊆ S.φ.light c := by
      rw [← Finset.eq_of_subset_of_card_le hPN (hPcard.symm ▸ hVcard)]
      intro v hv
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hv
      exact (M.embedding ⟨y.val,hVY y.property⟩).property
    have hUB := hUZ.trans hZB
    have hIU : Independent F U := fun x hx y hy => hI x (hUZ hx) y (hUZ hy)
    have hnsolo := S.defect_has_no_solo hm c hc U hUB hIU
      (fun y hy => hdegree y (hUZ hy)) (fun v hv => by
        obtain ⟨hvL,u,hu,ha⟩ := mem_contacts.mp hv
        exact hNtwo v (mem_contacts.mpr ⟨hLL hvL,u,hu,ha⟩))
    exact S.sparse_clique_complement hm c hc.1 hb blocks hblocks U N V hUB hIU hVU
      (fun y hy => (hcover y (hVY hy)).resolve_left (hnsolo y (hVU hy))) hNL hVcard hNtwo

end
end ChenLihWu.Certificate.State
