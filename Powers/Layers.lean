module

public import Powers.Separate
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Reducing a countable family of dimension bounds by one
-/

@[expose] public section
noncomputable section
namespace Powers

open Set TopologicalSpace Topology

/-- A countable family of closed sets in X of small inductive dimension < k. -/
structure Layers (X : Type) [TopologicalSpace X] (k : ℕ) where
  piece : ℕ → Set X
  closed : ∀ i, IsClosed (piece i)
  dim : ∀ i, HasSmallInductiveDimensionLT (piece i) k

variable {X : Type} [TopologicalSpace X] {k : ℕ}

def Layers.Covers (P : Layers X k) (x : X) : Prop := ∃ i, x ∈ P.piece i

theorem Layers.empty (P : Layers X 0) (x : X) : ¬ P.Covers x := by
  rintro ⟨i, hi⟩
  have := hasSmallInductiveDimensionLT_zero_iff.mp (P.dim i)
  exact isEmptyElim (⟨x, hi⟩ : P.piece i)

variable [SecondCountableTopology X]

/-- Form a countable family of frontiers in A, considered as closed sets in X.
    On a subspace avoiding them the original basis becomes clopen. -/
private theorem frontiers {A : Set X} (ha : IsClosed A)
    (hd : HasSmallInductiveDimensionLT A (k + 1)) :
    ∃ Q : Layers X k, ∀ Z : Set X, (∀ x ∈ Z, ¬ Q.Covers x) →
      ZeroDimensionalSpace (Subtype.val ⁻¹' A : Set Z) := by
  cases hd with
  | succ _ T ht hdim =>
    obtain ⟨B, hb, hc, hbase⟩ := ht.exists_countable
    obtain ⟨e, he⟩ := (hc.insert ∅).exists_eq_range (insert_nonempty _ _)
    have hd' (i : ℕ) : HasSmallInductiveDimensionLT (frontier (e i)) k := by
      have hm : e i ∈ insert ∅ B := he.symm ▸ mem_range_self i
      rcases hm with h | h
      · rw [h, frontier_empty]
        infer_instance
      exact hdim _ (hb h)
    let Q : Layers X k := {
      piece := fun i => Subtype.val '' frontier (e i)
      closed := fun i => ha.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_frontier
      dim := fun i => ((IsEmbedding.subtypeVal.homeomorphImage
        (frontier (e i))).hasSmallInductiveDimensionLT k).mp (hd' i) }
    refine ⟨Q, ?_⟩
    intro Z hz
    let W := (Subtype.val ⁻¹' A : Set Z)
    let f : W → A := fun x => ⟨x.val.val, x.property⟩
    have hf : IsInducing f := (IsInducing.subtypeVal.comp IsInducing.subtypeVal).codRestrict
      (s := A) (fun x : W => x.property)
    refine ZeroDimensionalSpace.of_isTopologicalBasis ?_ (hf.isTopologicalBasis hbase)
    rintro _ ⟨U, hu, rfl⟩
    rw [isClopen_iff_frontier_eq_empty]
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨i, rfl⟩ := (show U ∈ range e by rw [← he]; exact .inr hu)
    exact hz _ x.val.property ⟨i, f x, hf.continuous.frontier_preimage_subset _ hx, rfl⟩

/-- Gathering all the frontiers still gives a countable family. -/
theorem Layers.reduce (P : Layers X (k+1)) :
    ∃ Q : Layers X k, ∀ Z : Set X, (∀ x ∈ Z, ¬ Q.Covers x) →
      ∀ i, ZeroDimensionalSpace (Subtype.val ⁻¹' P.piece i : Set Z) := by
  choose F hf using fun i => frontiers (P.closed i) (P.dim i)
  let Q : Layers X k := {
    piece := fun n => (F (Nat.pairEquiv.symm n).1).piece (Nat.pairEquiv.symm n).2
    closed := fun _ => (F _).closed _
    dim := fun _ => (F _).dim _ }
  refine ⟨Q, fun Z hz i => hf i Z ?_⟩
  rintro x hx ⟨j, hj⟩
  apply hz x hx
  refine ⟨Nat.pairEquiv (i, j), ?_⟩
  simpa only [Q, Equiv.symm_apply_apply] using hj

end Powers
