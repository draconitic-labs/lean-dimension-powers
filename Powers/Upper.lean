module

public import Mathlib.Topology.InductiveDimension.Functions
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Bounding small inductive dimension by counting coordinates
-/

@[expose] public section
noncomputable section
namespace Powers

open Set TopologicalSpace Topology

variable {ι X : Type} [Fintype ι] [TopologicalSpace X]

/-- Indices where a vector takes values in the designated dense set. -/
def hits (D : Set ℝ) (x : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => x i ∈ D

@[simp] theorem mem_hits {D : Set ℝ} {x : ι → ℝ} {i : ι} :
    i ∈ hits D x ↔ x i ∈ D := by
  classical
  simp [hits]

private def intervals (D : Set ℝ) : Set (Set ℝ) :=
  {U | IsOpen U ∧ (frontier U).Finite ∧ frontier U ⊆ D}

private theorem interval_basis {D : Set ℝ} (h : Dense D) :
    IsTopologicalBasis (intervals D) := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hu => hu.1) ?_
  intro x U hx hU
  obtain ⟨l, r, ⟨hl, hr⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
  obtain ⟨a, ha, hla, hax⟩ := h.exists_between hl
  obtain ⟨b, hb, hxb, hbr⟩ := h.exists_between hr
  refine ⟨Ioo a b, ⟨isOpen_Ioo, ?_⟩, ⟨hax, hxb⟩, Ioo_subset_Ioo hla.le hbr.le |>.trans hs⟩
  rw [frontier_Ioo (hax.trans hxb)]
  exact ⟨(finite_singleton _).insert _, insert_subset ha (singleton_subset_iff.mpr hb)⟩

/-- In passing to the frontier of a box, each point acquires a coordinate on some
    end of the box. Removing all the ends from D therefore loses at least one hit
    at every frontier point, and leaves another dense set for the induction. -/
theorem dimLT_of_hits {k : ℕ} {f : X → ι → ℝ} (hf : IsInducing f) {D : Set ℝ}
    (hD : Dense D) (h : ∀ x, (hits D (f x)).card < k) :
    HasSmallInductiveDimensionLT X k := by
  induction k generalizing X D with
  | zero => exact hasSmallInductiveDimensionLT_zero_iff.mpr ⟨fun x => (Nat.not_lt_zero _) (h x)⟩
  | succ k ih =>
    have hb := isTopologicalBasis_pi (fun _ : ι => interval_basis hD)
    refine .succ k _ (hf.isTopologicalBasis hb) ?_
    rintro _ ⟨s, hs, rfl⟩
    have ho := (hb.isOpen hs).preimage hf.continuous
    obtain ⟨U, F, hU, rfl⟩ := hs
    let A := ⋃ i ∈ (F : Set ι), frontier (U i)
    have hA : A.Finite := F.finite_toSet.biUnion (fun i hi => (hU i hi).2.1)
    refine ih (hf.comp IsInducing.subtypeVal) (hD.sdiff_finite hA) (fun x => ?_)
    apply lt_of_lt_of_le _ (Nat.le_of_lt_succ (h x.val))
    apply Finset.card_lt_card
    have hsub : hits (D \ A) (f x.val) ⊆ hits D (f x.val) :=
      fun _ hi => mem_hits.mpr (mem_hits.mp hi).1
    apply (Finset.ssubset_iff_of_subset hsub).mpr
    have hx := (Set.ext_iff.mp ho.frontier_eq x.val).mp x.property
    have hx' : ¬ ∀ i ∈ F, f x.val i ∈ U i := hx.2
    push Not at hx'
    obtain ⟨i, hi, hni⟩ := hx'
    have hi' : f x.val i ∈ frontier (U i) := by
      rw [(hU i hi).1.frontier_eq]
      refine ⟨?_, hni⟩
      apply ((continuous_apply i).comp hf.continuous).closure_preimage_subset (U i)
      exact closure_mono (s := f ⁻¹' (F : Set ι).pi U) (fun _ hy => hy i hi) hx.1
    exact ⟨i, mem_hits.mpr ((hU i hi).2.2 hi'),
      fun hi'' => (mem_hits.mp hi'').2 (mem_biUnion (show i ∈ (F : Set ι) from hi) hi')⟩

end Powers
