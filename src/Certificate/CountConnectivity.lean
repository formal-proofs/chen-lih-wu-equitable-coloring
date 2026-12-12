module

public import Certificate.DegreeBounds

@[expose] public section

namespace ChenLihWu.Certificate

noncomputable section
attribute [local instance] Classical.propDecidable

open Relation

variable {F : FiniteGraph}

def EdgeOn (F : FiniteGraph) (X : Finset F.Vertex) (u v : F.Vertex) : Prop :=
  u ∈ X ∧ v ∈ X ∧ F.graph.Adj u v

def ReachOn (F : FiniteGraph) (X : Finset F.Vertex) :=
  ReflTransGen (EdgeOn F X)

def ConnectedOn (F : FiniteGraph) (X : Finset F.Vertex) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, ReachOn F X u v

namespace ReachOn

variable {X Y : Finset F.Vertex} {u v w : F.Vertex}

theorem refl : ReachOn F X u u := ReflTransGen.refl

theorem single (hu : u ∈ X) (hv : v ∈ X) (h : F.graph.Adj u v) : ReachOn F X u v :=
  ReflTransGen.single ⟨hu,hv,h⟩

theorem trans (h : ReachOn F X u v) (h' : ReachOn F X v w) : ReachOn F X u w :=
  Relation.ReflTransGen.trans h h'

theorem symm (h : ReachOn F X u v) : ReachOn F X v u := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact (ReachOn.single hab.2.1 hab.1 hab.2.2.symm).trans ih

theorem mono (h : ReachOn F X u v) (hXY : X ⊆ Y) : ReachOn F Y u v :=
  ReflTransGen.mono (fun _ _ h => ⟨hXY h.1,hXY h.2.1,h.2.2⟩) _ _ h

theorem stays (h : ReachOn F X u v) (hu : u ∈ Y)
    (hclosed : ∀ a ∈ Y, ∀ b ∈ X, F.graph.Adj a b → b ∈ Y) : v ∈ Y ∧ ReachOn F Y u v := by
  induction h with
  | refl => exact ⟨hu,.refl⟩
  | tail _ hab ih =>
    have hb := hclosed _ ih.1 _ hab.2.1 hab.2.2
    exact ⟨hb,ih.2.trans (.single ih.1 hb hab.2.2)⟩

end ReachOn

namespace ConnectedOn

variable {X Y : Finset F.Vertex}

theorem of_root {a : F.Vertex} (h : ∀ v ∈ X, ReachOn F X a v) : ConnectedOn F X :=
  fun u hu v hv => (h u hu).symm.trans (h v hv)

theorem singleton (u : F.Vertex) : ConnectedOn F {u} := by
  intro v hv w hw
  rw [Finset.mem_singleton.mp hv,Finset.mem_singleton.mp hw]
  exact .refl

theorem insert_of_neighbor (hX : ConnectedOn F X) {a x : F.Vertex} (hx : x ∈ X)
    (h : F.graph.Adj a x) : ConnectedOn F (insert a X) := by
  apply of_root (a := a)
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact .refl
  · exact (ReachOn.single (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hx) h).trans
      ((hX x hx v hv).mono (Finset.subset_insert _ _))

/-- A nonempty connected set cannot be split by an empty edge cut. -/
theorem crossing (hX : ConnectedOn F X) (hYX : Y ⊆ X) (hY : Y.Nonempty)
    (hproper : Y ≠ X) : ∃ u ∈ Y, ∃ v ∈ X \ Y, F.graph.Adj u v := by
  by_contra! hn
  obtain ⟨u,hu⟩ := hY
  apply hproper (Finset.Subset.antisymm hYX ?_)
  intro v hv
  exact ((hX u (hYX hu) v hv).stays hu (fun a ha b hb hab => by
    by_contra hnot
    exact hn a ha b (Finset.mem_sdiff.mpr ⟨hb,hnot⟩) hab)).1

theorem closed_subset_eq (hX : ConnectedOn F X) (hYX : Y ⊆ X) (hY : Y.Nonempty)
    (hclosed : ∀ a ∈ Y, ∀ b ∈ X, F.graph.Adj a b → b ∈ Y) : Y = X := by
  obtain ⟨a,ha⟩ := hY
  exact Finset.Subset.antisymm hYX (fun b hb => ((hX a (hYX ha) b hb).stays ha hclosed).1)

end ConnectedOn

def piece (F : FiniteGraph) (X : Finset F.Vertex) (u : F.Vertex) : Finset F.Vertex :=
  X.filter (ReachOn F X u)

theorem piece_sub (X : Finset F.Vertex) (u : F.Vertex) : piece F X u ⊆ X := Finset.filter_subset _ _

theorem mem_piece_self {X : Finset F.Vertex} {u : F.Vertex} (hu : u ∈ X) : u ∈ piece F X u :=
  Finset.mem_filter.mpr ⟨hu,.refl⟩

theorem piece_closed {X : Finset F.Vertex} {u a b : F.Vertex}
    (ha : a ∈ piece F X u) (hb : b ∈ X) (h : F.graph.Adj a b) : b ∈ piece F X u := by
  obtain ⟨ha,hr⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨hb,hr.trans (.single ha hb h)⟩

theorem piece_connected {X : Finset F.Vertex} {u : F.Vertex} (hu : u ∈ X) :
    ConnectedOn F (piece F X u) := by
  apply ConnectedOn.of_root (a := u)
  intro v hv
  exact ((Finset.mem_filter.mp hv).2.stays (mem_piece_self hu)
    (fun _ ha _ hb h => piece_closed ha hb h)).2

theorem pieces_disjoint {X : Finset F.Vertex} {u v : F.Vertex} (h : ¬ ReachOn F X u v) :
    Disjoint (piece F X u) (piece F X v) := by
  exact Finset.disjoint_left.mpr fun _ ha hb =>
    h ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

/-- Remove a cut vertex, take one of the remaining components, and put the
cut vertex back. The resulting set has a single possible point of contact. -/
theorem cut_piece {X : Finset F.Vertex} (hX : ConnectedOn F X)
    {r u : F.Vertex} (hr : r ∈ X) (hu : u ∈ X.erase r) :
    ConnectedOn F (insert r (piece F (X.erase r) u)) := by
  let D := piece F (X.erase r) u
  have hDS : D ⊆ X := (piece_sub _ _).trans (Finset.erase_subset _ _)
  have huD : u ∈ D := mem_piece_self hu
  have hrD : r ∉ D := fun h => Finset.notMem_erase _ _ (piece_sub _ _ h)
  obtain ⟨a,ha,b,hb,hab⟩ := hX.crossing hDS ⟨u,huD⟩ (fun he => hrD (he.symm ▸ hr))
  obtain ⟨hbX,hbD⟩ := Finset.mem_sdiff.mp hb
  have he : b = r := by
    by_contra h
    exact hbD (piece_closed ha (Finset.mem_erase.mpr ⟨h,hbX⟩) hab)
  exact (piece_connected hu).insert_of_neighbor ha (he ▸ hab.symm)

def NoCutOn (F : FiniteGraph) (X : Finset F.Vertex) : Prop :=
  ∀ u ∈ X, ConnectedOn F (X.erase u)

/-- A terminal piece after cutting a connected graph at articulation vertices. -/
structure EndPiece (F : FiniteGraph) (X : Finset F.Vertex) where
  block : Finset F.Vertex
  root : F.Vertex
  sub : block ⊆ X
  root_mem : root ∈ block
  interior_nonempty : (block.erase root).Nonempty
  connected : ConnectedOn F block
  noCut : NoCutOn F block
  closedInterior : ∀ v ∈ block.erase root, ∀ w ∈ X \ block, ¬ F.graph.Adj v w

namespace EndPiece

variable {X : Finset F.Vertex}

private theorem trim (B : Finset F.Vertex) (r : F.Vertex) (hBX : B ⊆ X)
    (hr : r ∈ B) (hB : ConnectedOn F B) (hI : ConnectedOn F (B.erase r))
    (hIn : (B.erase r).Nonempty)
    (hclosed : ∀ v ∈ B.erase r, ∀ w ∈ X \ B, ¬ F.graph.Adj v w) :
    ∃ E : EndPiece F X, E.block ⊆ B ∧ r ∉ E.block.erase E.root := by
  classical
  by_cases hn : NoCutOn F B
  · exact ⟨⟨B,r,hBX,hr,hIn,hB,hn,hclosed⟩,Finset.Subset.refl _,Finset.notMem_erase _ _⟩
  unfold NoCutOn ConnectedOn at hn
  push Not at hn
  obtain ⟨r',hr',v,hv,u,hu,hvu⟩ := hn
  have hne : r ≠ r' := fun h => hvu (h ▸ hI v (h.symm ▸ hv) u (h.symm ▸ hu))
  have hrB : r ∈ B.erase r' := Finset.mem_erase.mpr ⟨hne,hr⟩
  have ht : ∃ t ∈ B.erase r', ¬ ReachOn F (B.erase r') t r := by
    by_contra! h
    exact hvu ((h v hv).trans (h u hu).symm)
  obtain ⟨t,ht,hn⟩ := ht
  let D := piece F (B.erase r') t
  let B' := insert r' D
  have hs : B' ⊆ B := Finset.insert_subset_iff.mpr
    ⟨hr',(piece_sub _ _).trans (Finset.erase_subset _ _)⟩
  have hrD : r ∉ D := fun h => hn (Finset.mem_filter.mp h).2
  have hrB' : r ∉ B' := fun h => (Finset.mem_insert.mp h).elim hne hrD
  have hD : B'.erase r' = D := Finset.erase_insert (fun h => Finset.notMem_erase _ _ (piece_sub _ _ h))
  have hconn := cut_piece hB hr' ht
  have hconnD : ConnectedOn F (B'.erase r') := hD.symm ▸ piece_connected ht
  have hDne : (B'.erase r').Nonempty := hD.symm ▸ ⟨t,mem_piece_self ht⟩
  have hclosed' (a : F.Vertex) (ha : a ∈ B'.erase r') (b : F.Vertex) (hb : b ∈ X \ B') :
      ¬ F.graph.Adj a b := by
    have haD : a ∈ D := hD ▸ ha
    obtain ⟨hbX,hbB'⟩ := Finset.mem_sdiff.mp hb
    by_cases hbB : b ∈ B
    · intro hab
      have hne : b ≠ r' := fun h => hbB' (Finset.mem_insert.mpr (Or.inl h))
      exact hbB' (Finset.mem_insert_of_mem (piece_closed haD (Finset.mem_erase.mpr ⟨hne,hbB⟩) hab))
    · exact hclosed a (Finset.mem_erase.mpr
        ⟨fun h => hrD (h ▸ haD),Finset.mem_of_mem_erase (piece_sub _ _ haD)⟩)
        b (Finset.mem_sdiff.mpr ⟨hbX,hbB⟩)
  obtain ⟨E,hE,_⟩ := trim B' r' (hs.trans hBX) (Finset.mem_insert_self _ _)
    hconn hconnD hDne hclosed'
  exact ⟨E,hE.trans hs,fun h => hrB' (hE (Finset.mem_of_mem_erase h))⟩
termination_by B.card
decreasing_by
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,?_⟩)
  intro he
  apply hrB'
  change B' = B at he
  exact he.symm ▸ hr

private theorem inside_cut {r u : F.Vertex} (hX : ConnectedOn F X) (hr : r ∈ X)
    (hu : u ∈ X.erase r) :
    ∃ E : EndPiece F X, E.block ⊆ insert r (piece F (X.erase r) u) ∧ r ∉ E.block.erase E.root := by
  let D := piece F (X.erase r) u
  let B := insert r D
  have hB : B ⊆ X := Finset.insert_subset_iff.mpr ⟨hr,(piece_sub _ _).trans (Finset.erase_subset _ _)⟩
  have hD : B.erase r = D := Finset.erase_insert
    (fun h => Finset.notMem_erase _ _ (piece_sub _ _ h))
  apply trim B r hB (Finset.mem_insert_self _ _) (cut_piece hX hr hu)
    (hD.symm ▸ piece_connected hu) (hD.symm ▸ ⟨u,mem_piece_self hu⟩)
  intro v hv w hw ha
  obtain ⟨hwX,hn⟩ := Finset.mem_sdiff.mp hw
  have hwr : w ≠ r := fun h => hn (Finset.mem_insert.mpr (Or.inl h))
  have hvD : v ∈ D := hD ▸ hv
  exact hn (Finset.mem_insert_of_mem (piece_closed hvD (Finset.mem_erase.mpr ⟨hwr,hwX⟩) ha))

theorem two_end_pieces (hX : ConnectedOn F X) (hn : ¬ NoCutOn F X) :
    ∃ A B : EndPiece F X, Disjoint (A.block.erase A.root) B.block ∧
      Disjoint (B.block.erase B.root) A.block := by
  classical
  unfold NoCutOn ConnectedOn at hn
  push Not at hn
  obtain ⟨r,hr,u,hu,v,hv,hn⟩ := hn
  obtain ⟨A,hA,hrA⟩ := inside_cut hX hr hu
  obtain ⟨B,hB,hrB⟩ := inside_cut hX hr hv
  have hd := pieces_disjoint hn
  refine ⟨A,B,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun a ha hb => by
      rcases Finset.mem_insert.mp (hA (Finset.mem_of_mem_erase ha)) with he | ha'
      · exact hrA (he ▸ ha)
      · rcases Finset.mem_insert.mp (hB hb) with he | hb'
        · exact hrA (he ▸ ha)
        · exact Finset.disjoint_left.mp hd ha' hb'
  · exact Finset.disjoint_left.mpr fun a hb ha => by
      rcases Finset.mem_insert.mp (hB (Finset.mem_of_mem_erase hb)) with he | hb'
      · exact hrB (he ▸ hb)
      · rcases Finset.mem_insert.mp (hA ha) with he | ha'
        · exact hrB (he ▸ hb)
        · exact Finset.disjoint_left.mp hd ha' hb'

/-- Deleting an interior vertex preserves connectivity in the whole graph. -/
theorem erase_connected (E : EndPiece F X) (hX : ConnectedOn F X)
    {a : F.Vertex} (ha : a ∈ E.block.erase E.root) : ConnectedOn F (X.erase a) := by
  let D := piece F (X.erase a) E.root
  have hne : E.root ≠ a := (Finset.mem_erase.mp ha).1.symm
  have hr : E.root ∈ X.erase a := Finset.mem_erase.mpr ⟨hne,E.sub E.root_mem⟩
  have hrD : E.root ∈ D := mem_piece_self hr
  have hDS := (piece_sub (X.erase a) E.root).trans (Finset.erase_subset _ _)
  have hB (v : F.Vertex) (hv : v ∈ E.block.erase a) : v ∈ D :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1,E.sub (Finset.mem_of_mem_erase hv)⟩,
      (E.noCut a (Finset.mem_of_mem_erase ha) E.root (Finset.mem_erase.mpr ⟨hne,E.root_mem⟩) v hv).mono
        (Finset.erase_subset_erase _ E.sub)⟩
  have hclosed (u : F.Vertex) (hu : u ∈ insert a D) (v : F.Vertex) (hv : v ∈ X)
      (h : F.graph.Adj u v) : v ∈ insert a D := by
    by_cases he : v = a
    · exact Finset.mem_insert.mpr (Or.inl he)
    have hvX : v ∈ X.erase a := Finset.mem_erase.mpr ⟨he,hv⟩
    rcases Finset.mem_insert.mp hu with he' | hu
    · subst u
      have hvB : v ∈ E.block := by
        by_contra hnot
        exact E.closedInterior a ha v (Finset.mem_sdiff.mpr ⟨hv,hnot⟩) h
      exact Finset.mem_insert_of_mem (hB v (Finset.mem_erase.mpr ⟨he,hvB⟩))
    · exact Finset.mem_insert_of_mem (piece_closed hu hvX h)
  have hD := hX.closed_subset_eq (Finset.insert_subset_iff.mpr
    ⟨E.sub (Finset.mem_of_mem_erase ha),hDS⟩) ⟨_,Finset.mem_insert_of_mem hrD⟩ hclosed
  have he : X.erase a = D := by
    rw [← hD,Finset.erase_insert (fun h => Finset.notMem_erase _ _ (piece_sub _ _ h))]
  exact he.symm ▸ piece_connected hr

/-- A second piece stays a terminal piece after deleting a vertex outside it. -/
def of_erase (E : EndPiece F X) {a : F.Vertex} (ha : a ∉ E.block) : EndPiece F (X.erase a) :=
  { E with
    sub := fun _ hv => Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hv),E.sub hv⟩
    closedInterior := fun v hv w hw => E.closedInterior v hv w
      (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hw).1,(Finset.mem_sdiff.mp hw).2⟩) }

end EndPiece

end
end ChenLihWu.Certificate
