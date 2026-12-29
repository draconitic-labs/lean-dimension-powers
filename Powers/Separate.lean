module

public import Mathlib.Topology.InductiveDimension.Functions
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Order.Disjointed
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Separating closed sets across countably many zero-dimensional pieces
-/

@[expose] public section
noncomputable section
namespace Powers

open Set TopologicalSpace Topology

variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X]

/-- A countable clopen cover can be made disjoint by subtracting the finitely
    many preceding members. Use this to split two disjoint closed sets. -/
theorem split_zero [ZeroDimensionalSpace X] {A B : Set X}
    (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B) :
    ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ B ⊆ Uᶜ := by
  classical
  obtain ⟨T, ht, hc, hbase⟩ := (isTopologicalBasis_isClopen (X := X)).exists_countable
  let S := insert (∅ : Set X) {U ∈ T | U ⊆ Aᶜ ∨ U ⊆ Bᶜ}
  have hs : S.Countable := (hc.mono (sep_subset _ _)).insert _
  obtain ⟨f, hf⟩ := hs.exists_eq_range (insert_nonempty _ _)
  have good (n : ℕ) : IsClopen (f n) ∧ (f n ⊆ Aᶜ ∨ f n ⊆ Bᶜ) := by
    have hm : f n ∈ S := hf.symm ▸ mem_range_self n
    rcases hm with he | ⟨h, h'⟩
    · rw [he]
      exact ⟨isClopen_empty, Or.inl (empty_subset _)⟩
    exact ⟨ht h, h'⟩
  have cover (x : X) : ∃ n, x ∈ disjointed f n := by
    rw [← mem_iUnion, iUnion_disjointed, ← sUnion_range, ← hf]
    by_cases h : x ∈ A
    · obtain ⟨V, hv, hx, hv'⟩ := hbase.exists_subset_of_mem_open
        (disjoint_left.mp hd h) hb.isOpen_compl
      exact mem_sUnion.mpr ⟨V, Or.inr ⟨hv, Or.inr hv'⟩, hx⟩
    · obtain ⟨V, hv, hx, hv'⟩ := hbase.exists_subset_of_mem_open h ha.isOpen_compl
      exact mem_sUnion.mpr ⟨V, Or.inr ⟨hv, Or.inl hv'⟩, hx⟩
  have hop (n : ℕ) : IsOpen (disjointed f n) := by
    rw [disjointed_eq_inter_compl]
    apply (good n).1.isOpen.inter
    simpa only [Finset.mem_range] using isOpen_biInter_finset (s := Finset.range n)
      (f := fun i => (f i)ᶜ) (fun i _ => (good i).1.compl.isOpen)
  let U := ⋃ (i : ℕ) (_ : f i ⊆ Bᶜ), disjointed f i
  refine ⟨U, ⟨isOpen_compl_iff.mp ?_, isOpen_iUnion (fun i => isOpen_iUnion (fun _ => hop i))⟩,
    ?_, ?_⟩
  · apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨i, hi⟩ := cover x
    refine ⟨_, ?_, hop i, hi⟩
    intro y hy hy'
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp hy'
    by_cases h : i = j
    · subst j
      exact hx (mem_iUnion₂.mpr ⟨i, hj, hi⟩)
    exact disjoint_left.mp (disjoint_disjointed f h) hy hj'
  · intro x hx
    obtain ⟨i, hi⟩ := cover x
    exact mem_iUnion₂.mpr ⟨i, (good i).2.resolve_left
      (fun h => h (disjointed_subset f i hi) hx), hi⟩
  · intro x hx hx'
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp hx'
    exact hi (disjointed_subset f i hi') hx

private structure Sides (X : Type) [TopologicalSpace X] where
  left : Set X
  right : Set X
  lc : IsClosed left
  rc : IsClosed right
  sep : Disjoint left right

variable [NormalSpace X]

/-- Extend both closed sets over the next closed piece and then thicken. -/
private theorem extend_sides (p : Sides X) {S : Set X} (hs : IsClosed S)
    [ZeroDimensionalSpace S] : ∃ q : Sides X,
    p.left ⊆ interior q.left ∧ p.right ⊆ interior q.right ∧
    S ⊆ interior q.left ∪ interior q.right := by
  let i : S → X := Subtype.val
  obtain ⟨U, hu, hul, hur⟩ := split_zero (p.lc.preimage (show Continuous i from continuous_subtype_val))
    (p.rc.preimage (show Continuous i from continuous_subtype_val)) (p.sep.preimage i)
  let L := p.left ∪ i '' U
  let R := p.right ∪ i '' Uᶜ
  have hcl : IsClosed L := p.lc.union (hs.isClosedEmbedding_subtypeVal.isClosedMap _ hu.isClosed)
  have hcr : IsClosed R := p.rc.union
    (hs.isClosedEmbedding_subtypeVal.isClosedMap _ hu.compl.isClosed)
  have hlr : L ⊆ Rᶜ := by
    rintro x (h | ⟨y, hy, rfl⟩) (h' | ⟨z, hz, he⟩)
    · exact disjoint_left.mp p.sep h h'
    · subst x
      exact hz (hul h)
    · exact hur h' hy
    · exact hz ((Subtype.val_injective he).symm ▸ hy)
  obtain ⟨a, ha, hla, hac⟩ := normal_exists_closure_subset hcl hcr.isOpen_compl hlr
  obtain ⟨b, hb, hrb, hbc⟩ := normal_exists_closure_subset hcr
    (isClosed_closure (s := a)).isOpen_compl (fun x hx hx' => hac hx' hx)
  have l : L ⊆ interior (closure a) := hla.trans (ha.subset_interior_iff.mpr subset_closure)
  have r : R ⊆ interior (closure b) := hrb.trans (hb.subset_interior_iff.mpr subset_closure)
  refine ⟨⟨_, _, isClosed_closure, isClosed_closure, subset_compl_iff_disjoint_left.mp hbc⟩,
    subset_union_left.trans l, subset_union_left.trans r, ?_⟩
  intro x hx
  by_cases h : (⟨x, hx⟩ : S) ∈ U
  · exact .inl (l (.inr ⟨⟨x, hx⟩, h, rfl⟩))
  · exact .inr (r (.inr ⟨⟨x, hx⟩, h, rfl⟩))

/-- Separate two closed sets in a normal second-countable space with a
    countable closed cover by zero-dimensional spaces. -/
theorem split_cover {A B : Set X} (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B)
    (S : ℕ → Set X) (hc : ∀ n, IsClosed (S n)) (hz : ∀ n, ZeroDimensionalSpace (S n))
    (hs : ∀ x, ∃ n, x ∈ S n) :
    ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ B ⊆ Uᶜ := by
  have step (n : ℕ) (p : Sides X) := @extend_sides X _ _ _ p _ (hc n) (hz n)
  choose next hstep using step
  let p : ℕ → Sides X := Nat.rec ⟨A, B, ha, hb, hd⟩ next
  let L n := (p n).left
  let R n := (p n).right
  have l (n : ℕ) : L n ⊆ interior (L (n + 1)) := (hstep n (p n)).1
  have r (n : ℕ) : R n ⊆ interior (R (n + 1)) := (hstep n (p n)).2.1
  have lm : Monotone L := monotone_nat_of_le_succ (fun n => (l n).trans interior_subset)
  have rm : Monotone R := monotone_nat_of_le_succ (fun n => (r n).trans interior_subset)
  let U := ⋃ n, interior (L n)
  let V := ⋃ n, interior (R n)
  have cover : univ ⊆ U ∪ V := by
    intro x _
    obtain ⟨i, hi⟩ := hs x
    rcases (hstep i (p i)).2.2 hi with h | h
    · exact .inl (mem_iUnion.mpr ⟨i+1, h⟩)
    · exact .inr (mem_iUnion.mpr ⟨i+1, h⟩)
  have sep : Disjoint U V := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact disjoint_left.mp (p (max i j)).sep
      (lm (le_max_left _ _) (interior_subset hi)) (rm (le_max_right _ _) (interior_subset hj))
  exact ⟨U, isClopen_of_disjoint_cover_open cover (isOpen_iUnion fun _ => isOpen_interior)
    (isOpen_iUnion fun _ => isOpen_interior) sep, (l 0).trans (subset_iUnion (fun n => interior (L n)) 1),
    ((r 0).trans (subset_iUnion (fun n => interior (R n)) 1)).trans (subset_compl_iff_disjoint_left.mpr sep)⟩

end Powers
