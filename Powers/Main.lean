module

public import Powers.Cuts
public import Powers.Selection
public import Powers.Coordinates
public import FixedPointTheorems.apply_cubical_sperner

/-!
# A separable metrizable space whose square has the same prescribed dimension
-/

@[expose] public section
noncomputable section
namespace Powers

open Set Topology TopologicalSpace Cardinal

variable {n : ℕ}

/-- On each slice with zeroth coordinate fixed, the cubical fixed-point
    theorem gives a simultaneous zero of all the cuts. -/
theorem slice (H : Fin n → E (n+1) → ℝ)
    (hc : ∀ i, Cut (fun y => y i.succ) (H i)) (t : ℝ) :
    ∃ y, y 0 = t ∧ ∀ i, H i y = 0 := by
  let C := @unit_cube n
  let p (x : C) : E (n+1) := Fin.cons t x.val
  have hp : Continuous p := by
    apply continuous_pi
    intro j
    cases j using Fin.cases with
    | zero =>
      simp only [p, Fin.cons_zero]
      exact continuous_const
    | succ i =>
      simp only [p, Fin.cons_succ]
      exact (continuous_apply i).comp continuous_subtype_val
  let F (x : C) (i : Fin n) := max 0 (min 1 (x.val i - H i (p x)))
  have hF : Continuous F :=
    continuous_pi fun i => continuous_const.max (continuous_const.min
      (((continuous_apply i).comp continuous_subtype_val).sub ((hc i).1.comp hp)))
  have hm (x : C) : F x ∈ C :=
    ⟨fun _ => le_max_left _ _, fun _ => max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨x, hx⟩ := fixed_point_unit_cube (n := n) ⟨fun z => ⟨F z, hm z⟩, hF.subtype_mk hm⟩
  refine ⟨p x, Fin.cons_zero _ _, ?_⟩
  intro i
  have eq : F x i = x.val i := congrArg (fun z : C => z.val i) hx
  have hp' : p x i.succ = x.val i := Fin.cons_succ _ _ _
  rcases lt_trichotomy (H i (p x)) 0 with h | h | h
  · have h1 : x.val i < 1 := by
      by_contra! he
      exact (hc i).2.2 (p x) (show 1 ≤ p x i.succ by rwa [hp']) |>.not_ge h.le
    have hlt : x.val i < F x i :=
      lt_max_iff.mpr (.inr (lt_min h1 (lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ h))))
    exact (hlt.ne eq.symm).elim
  · exact h
  · have h0 : 0 < x.val i := by
      by_contra! he
      exact (hc i).2.1 (p x) (show p x i.succ ≤ 0 by rwa [hp']) |>.not_ge h.le
    have hlt : F x i < x.val i := max_lt h0 (min_lt_iff.mpr (.inr (sub_lt_self _ h)))
    exact (hlt.ne eq).elim

/-- The common zero set is closed and projects onto the entire real line.
    It therefore meets K, contradicting the consequence of dimension < n. -/
theorem lower {K : Set (E (n+1))} (hk : HitsClosed K) :
    ¬ HasSmallInductiveDimensionLT K n := by
  intro he
  let g (i : Fin n) (y : E (n+1)) := y i.succ
  obtain ⟨H, hc, hn⟩ := miss (X := K) IsInducing.subtypeVal g
    (fun i => continuous_apply i.succ) (fun _ => ⟨0, le_rfl⟩) (fun _ => ⟨1, le_rfl⟩)
  let S := ⋂ i, {y | H i y = 0}
  have hs : IsClosed S := isClosed_iInter fun i => isClosed_eq (hc i).1 continuous_const
  have sur : Function.Surjective (fun x : S => x.val 0) := by
    intro t
    obtain ⟨y, hy, h⟩ := slice H hc t
    exact ⟨⟨y, mem_iInter.mpr h⟩, hy⟩
  obtain ⟨y, hy, hk'⟩ := hk S hs (mk_real ▸ mk_le_of_surjective sur)
  exact hn ⟨y, hk'⟩ (mem_iInter.mp hy)

/-- The square has few rational interpolation coordinates. -/
theorem upper {K : Set (E (n+1))} (hk : ∀ x ∈ K, ∀ y ∈ K, ¬ Bad x y) :
    HasSmallInductiveDimensionLE (K × K) n := by
  let f (z : K × K) := coordinates (n+1) (z.1.val, z.2.val)
  have hf : IsInducing f :=
    coordinates_inducing.comp (IsInducing.subtypeVal.prodMap IsInducing.subtypeVal)
  have hd : Dense rationals := Rat.denseRange_cast
  exact dimLT_of_hits hf hd (fun z => lt_of_not_ge (hk _ z.1.property _ z.2.property))

/-- The construction works for every natural number, including zero. -/
theorem all_dimensions (n : ℕ) : ∃ K : Set (E (n+1)),
    smallInductiveDimension K = n ∧ smallInductiveDimension (K × K) = n := by
  obtain ⟨K, hit, h⟩ := select Bad (bad_diagonal (n+1)) bad_left bad_right
  have diag : IsInducing (fun x : K => (x, x)) :=
    IsInducing.of_comp (continuous_id.prodMk continuous_id) continuous_fst IsInducing.id
  have u := upper h
  have l := lower hit
  exact ⟨K, smallInductiveDimension_eq n (diag.hasSmallInductiveDimensionLE u) l,
    smallInductiveDimension_eq n u (fun h' => l (diag.hasSmallInductiveDimensionLT h'))⟩

end Powers

open TopologicalSpace

namespace Erdos909

/-- Erdős Problem 909, in the separable metrizable formulation. -/
theorem erdos_909 :
    ∀ n : ℕ, 2 ≤ n → ∃ (S : Type) (_ : TopologicalSpace S),
      MetrizableSpace S ∧ SeparableSpace S ∧
        smallInductiveDimension S = n ∧ smallInductiveDimension (S × S) = n := by
  intro n _
  obtain ⟨K, h⟩ := Powers.all_dimensions n
  exact ⟨K, inferInstance, inferInstance, inferInstance, h⟩

end Erdos909
