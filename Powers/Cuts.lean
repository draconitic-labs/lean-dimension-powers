module

public import Powers.Layers
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.NormNum

/-!
# Turning a clopen split into a continuous cut of the ambient space
-/

@[expose] public section
noncomputable section
namespace Powers

open Set TopologicalSpace Topology Metric

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {g : Y → ℝ}

/-- The two signs needed at the faces of the unit cube. -/
def Cut (g h : Y → ℝ) : Prop :=
  Continuous h ∧ (∀ y, g y ≤ 0 → h y < 0) ∧ (∀ y, 1 ≤ g y → 0 < h y)

private theorem extend_cut {f : X → Y} (hf : IsInducing f) (hg : Continuous g)
    (h0 : ∃ y, g y ≤ 0) (h1 : ∃ y, 1 ≤ g y)
    {U : Set X} (hu : IsClopen U)
    (ha : ∀ x, g (f x) ≤ 1/3 → x ∈ U) (hb : ∀ x, 2/3 ≤ g (f x) → x ∉ U) :
    ∃ h, Cut g h ∧ ∀ x, h (f x) ≠ 0 := by
  let A := {y | g y ≤ 0}
  let B := {y | 1 ≤ g y}
  let L := A ∪ f '' U
  let R := B ∪ f '' Uᶜ
  have hL : L.Nonempty := (show A.Nonempty from h0).mono subset_union_left
  have hR : R.Nonempty := (show B.Nonempty from h1).mono subset_union_left
  have la : closure L ⊆ {y | g y ≤ 2/3} := by
    apply closure_minimal _ (isClosed_le hg continuous_const)
    rintro y (h | ⟨x, hx, rfl⟩)
    · exact le_trans (show g y ≤ 0 from h) (by norm_num)
    exact (lt_of_not_ge (fun h => hb x h hx)).le
  have rb : closure R ⊆ {y | 1/3 ≤ g y} := by
    apply closure_minimal _ (isClosed_le continuous_const hg)
    rintro y (h | ⟨x, hx, rfl⟩)
    · exact le_trans (by norm_num) (show 1 ≤ g y from h)
    exact (lt_of_not_ge (fun h => hx (ha x h))).le
  have lr : L ⊆ (closure R)ᶜ := by
    rintro y (h | ⟨x, hx, rfl⟩) h'
    · exact (by norm_num : ¬ (1:ℝ)/3 ≤ 0) (le_trans (rb h') h)
    unfold R at h'
    rw [closure_union, (show IsClosed B from
      isClosed_le continuous_const hg).closure_eq] at h'
    rcases h' with h | h
    · exact hb x (le_trans (by norm_num) h) hx
    have hmem : x ∈ closure Uᶜ := (hf.closure_eq_preimage_closure_image Uᶜ).symm ▸
      (show x ∈ f ⁻¹' closure (f '' Uᶜ) from h)
    exact (show x ∉ U by rwa [hu.compl.isClosed.closure_eq] at hmem) hx
  have rl : R ⊆ (closure L)ᶜ := by
    rintro y (h | ⟨x, hx, rfl⟩) h'
    · exact (by norm_num : ¬ (1:ℝ) ≤ 2/3) (le_trans h (la h'))
    unfold L at h'
    rw [closure_union, (show IsClosed A from
      isClosed_le hg continuous_const).closure_eq] at h'
    rcases h' with h | h
    · exact hx (ha x (le_trans h (by norm_num)))
    have hmem : x ∈ closure U := (hf.closure_eq_preimage_closure_image U).symm ▸
      (show x ∈ f ⁻¹' closure (f '' U) from h)
    exact hx (hu.isClosed.closure_subset hmem)
  let h (y : Y) := infDist y L - infDist y R
  have neg (y) (hy : y ∈ L) : h y < 0 := by
    apply sub_neg.mpr
    rw [infDist_zero_of_mem hy]
    exact (infDist_pos_iff_notMem_closure hR).mp (lr hy)
  have pos (y) (hy : y ∈ R) : 0 < h y := by
    apply sub_pos.mpr
    rw [infDist_zero_of_mem hy]
    exact (infDist_pos_iff_notMem_closure hL).mp (rl hy)
  refine ⟨h, ⟨(continuous_infDist_pt L).sub (continuous_infDist_pt R),
    fun y hy => neg y (.inl hy), fun y hy => pos y (.inl hy)⟩, fun x => ?_⟩
  by_cases hx : x ∈ U
  · exact (neg _ (.inr ⟨x, hx, rfl⟩)).ne
  · exact (pos _ (.inr ⟨x, hx, rfl⟩)).ne'


variable [SecondCountableTopology X] {k : ℕ}

/-- Choose the cut so that all remaining points lie in the next family. -/
theorem cut_down (P : Layers X (k+1)) {f : X → Y} (hf : IsInducing f) (hg : Continuous g)
    (h0 : ∃ y, g y ≤ 0) (h1 : ∃ y, 1 ≤ g y) :
    ∃ h Q, Cut g h ∧ ∀ x, P.Covers x → h (f x) = 0 → Layers.Covers (k := k) Q x := by
  obtain ⟨Q, hQ⟩ := P.reduce
  let Z := {x | P.Covers x ∧ ¬ Q.Covers x}
  let S (i : ℕ) := (Subtype.val ⁻¹' P.piece i : Set Z)
  have hz : ∀ i, ZeroDimensionalSpace (S i) := hQ Z (fun _ hx => hx.2)
  have hf' : IsInducing (fun z : Z => f z.val) := hf.comp IsInducing.subtypeVal
  have hc := hg.comp hf'.continuous
  obtain ⟨U, hu, ha, hb⟩ := split_cover (isClosed_le hc (continuous_const (y := (1:ℝ)/3)))
    (isClosed_le (continuous_const (y := (2:ℝ)/3)) hc)
    (disjoint_left.mpr (fun _ h h' => (by norm_num : ¬ (2:ℝ)/3 ≤ 1/3) (le_trans h' h)))
    S (fun i => (P.closed i).preimage continuous_subtype_val) hz (fun x => x.property.1)
  obtain ⟨h, hc', hn⟩ := extend_cut hf' hg h0 h1 hu (fun _ => @ha _) (fun _ => @hb _)
  refine ⟨h, Q, hc', ?_⟩
  intro x hx he
  by_contra hq
  exact hn ⟨x, hx, hq⟩ he

/-- After k cuts, no common zero can remain on the original space. -/
theorem miss [HasSmallInductiveDimensionLT X k] {f : X → Y} (hf : IsInducing f)
    (g : Fin k → Y → ℝ) (hg : ∀ i, Continuous (g i))
    (h0 : ∀ i, ∃ y, g i y ≤ 0) (h1 : ∀ i, ∃ y, 1 ≤ g i y) :
    ∃ H : Fin k → Y → ℝ, (∀ i, Cut (g i) (H i)) ∧ ∀ x, ¬ ∀ i, H i (f x) = 0 := by
  suffices aux : ∀ (n : ℕ) (P : Layers X n) (u : Fin n → Fin k),
      ∃ H : Fin n → Y → ℝ, (∀ i, Cut (g (u i)) (H i)) ∧
        ∀ x, P.Covers x → ¬ ∀ i, H i (f x) = 0 by
    let P : Layers X k := ⟨fun _ => univ, fun _ => isClosed_univ, fun _ => inferInstance⟩
    obtain ⟨H, hc, hn⟩ := aux k P id
    exact ⟨H, hc, fun x => hn x ⟨0, mem_univ _⟩⟩
  intro n
  induction n with
  | zero =>
    intro P _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun x hx => (P.empty x hx).elim⟩
  | succ m ih =>
    intro P u
    obtain ⟨h, Q, hc, hh⟩ := cut_down P hf (hg (u 0)) (h0 _) (h1 _)
    obtain ⟨H, hH, hn⟩ := ih Q (fun i => u i.succ)
    refine ⟨Fin.cons h H, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hc
      | succ j => simpa using hH j
    · intro x hx he
      exact hn x (hh x hx (by simpa using he 0)) (fun j => by simpa using he j.succ)

end Powers
