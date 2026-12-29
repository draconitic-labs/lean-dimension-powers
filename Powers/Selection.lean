module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Bases

/-!
# Meeting all large closed sets while avoiding countable sections
-/

@[expose] public section
noncomputable section
namespace Powers

open Set Cardinal TopologicalSpace

variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X]

/-- A set meeting every closed subset of cardinality at least the continuum. -/
def HitsClosed (K : Set X) : Prop :=
  ∀ s : Set X, IsClosed s → 𝔠 ≤ #s → (s ∩ K).Nonempty

@[ext] private structure Targets (X : Type) [TopologicalSpace X] where
  val : Set X
  property : IsClosed val ∧ 𝔠 ≤ #val

private theorem targets_le (X : Type) [TopologicalSpace X] [SecondCountableTopology X] :
    #(Targets X) ≤ 𝔠 := by
  let code (s : Targets X) : Set (countableBasis X) := {U | U.val ⊆ s.valᶜ}
  have mono (s t : Targets X) (h : code s ⊆ code t) : s.valᶜ ⊆ t.valᶜ := by
    intro x hx
    obtain ⟨U, hU, hxU, hs⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
      hx s.property.1.isOpen_compl
    exact h (show (⟨U, hU⟩ : countableBasis X) ∈ code s from hs) hxU
  have hi : Function.Injective code := by
    intro s t h
    exact Targets.ext (compl_injective (Subset.antisymm (mono s t h.le) (mono t s h.ge)))
  apply (mk_le_of_injective hi).trans
  rw [mk_set, ← two_power_aleph0]
  exact power_le_power_left two_ne_zero mk_le_aleph0

private theorem find_point {X ι : Type} (hi : #ι < 𝔠)
    (D : Set X) (hD : D.Countable) (A : ι → Set X) (hA : ∀ i, (A i).Countable)
    {s : Set X} (hs : 𝔠 ≤ #s) :
    ∃ x ∈ s, x ∉ D ∧ ∀ i, x ∉ A i := by
  have hsmall : #(D ∪ ⋃ i, A i : Set X) < 𝔠 := by
    apply (mk_union_le _ _).trans_lt
    apply Cardinal.add_lt_of_lt aleph0_lt_continuum.le
    · exact (le_aleph0_iff_set_countable.mpr hD).trans_lt aleph0_lt_continuum
    apply (mk_iUnion_le A).trans_lt
    apply Cardinal.mul_lt_of_lt aleph0_lt_continuum.le hi
    exact (ciSup_le' fun i => le_aleph0_iff_set_countable.mpr (hA i)).trans_lt aleph0_lt_continuum
  have hn : ¬ s ⊆ D ∪ ⋃ i, A i := fun h =>
    hsmall.not_ge (hs.trans (mk_le_mk_of_subset h))
  obtain ⟨x, hx, h⟩ := Set.not_subset.mp hn
  exact ⟨x, hx, fun h' => h (.inl h'), fun i h' => h (.inr (mem_iUnion.mpr ⟨i, h'⟩))⟩

/-- At each stage only countably many exclusions per predecessor are needed.
    No regularity assumption on the continuum enters the argument. -/
theorem select (R : X → X → Prop) (hd : {x | R x x}.Countable)
    (hl : ∀ y, {x | R x y}.Countable) (hr : ∀ y, {x | R y x}.Countable) :
    ∃ K : Set X, HitsClosed K ∧ ∀ x ∈ K, ∀ y ∈ K, ¬ R x y := by
  classical
  obtain ⟨ord, wf, hord⟩ := exists_ord_eq_type_lt (Targets X)
  have step (s : Targets X) (f : ∀ t, t < s → X) :
      ∃ x ∈ s.val, ¬ R x x ∧ ∀ t (h : t < s), ¬ R x (f t h) ∧ ¬ R (f t h) x := by
    let A (t : Iio s) := {x | R x (f t t.property)} ∪ {x | R (f t t.property) x}
    obtain ⟨x, hx, hn, hn'⟩ := find_point ((mk_Iio_lt s hord).trans_le (targets_le X))
      _ hd A (fun _ => (hl _).union (hr _)) s.property.2
    exact ⟨x, hx, hn, fun t h => not_or.mp (hn' ⟨t, h⟩)⟩
  choose g hg using step
  let p : Targets X → X := wellFounded_lt.fix (C := fun _ => X) g
  have hp (s : Targets X) : p s ∈ s.val ∧ ¬ R (p s) (p s) ∧
      ∀ t < s, ¬ R (p s) (p t) ∧ ¬ R (p t) (p s) := by
    have he : p s = g s (fun t _ => p t) := WellFounded.fix_eq _ _ _
    rw [he]
    exact hg s (fun t _ => p t)
  refine ⟨range p, ?_, ?_⟩
  · intro s hs hm
    let i : Targets X := ⟨s, ⟨hs, hm⟩⟩
    exact ⟨p i, (hp i).1, mem_range_self _⟩
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    rcases lt_trichotomy s t with h | rfl | h
    · exact ((hp t).2.2 s h).2
    · exact (hp s).2.1
    · exact ((hp s).2.2 t h).1

end Powers
