module

public import Powers.Upper
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Interpolation coordinates for the square
-/

@[expose] public section
noncomputable section
namespace Powers

open Set Topology

abbrev E (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

def evalAt (x : E d) (t : ℝ) : ℝ :=
  ∑ i, t ^ i.val * x i

private theorem eq_of_values {t : E d} (ht : Function.Injective t) {x y : E d}
    (h : ∀ i, evalAt x (t i) = evalAt y (t i)) : x = y := by
  apply Matrix.mulVec_injective_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr ht)
  funext i
  simpa only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, evalAt] using h i

private theorem evalAt_append (x y : E d) (t : ℝ) :
    evalAt (Fin.append x y) t = evalAt x t + t ^ d * evalAt y t := by
  unfold evalAt
  rw [Fin.sum_univ_add, Finset.mul_sum]
  simp only [Fin.val_castAdd, Fin.append_left, Fin.val_natAdd, Fin.append_right, pow_add, mul_assoc]

def node {k : ℕ} (j : Fin k) : ℝ := j.val + 1

private theorem node_injective {k : ℕ} : Function.Injective (node (k := k)) := by
  intro i j h
  exact Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel h))

private theorem node_pos {k : ℕ} (j : Fin k) : 0 < node j :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos

/-- Evaluate the polynomial formed by concatenating the coefficient vectors. -/
def coordinates (d : ℕ) : E d × E d →ₗ[ℝ] E (d + d) where
  toFun z j := evalAt z.1 (node j) + node j ^ d * evalAt z.2 (node j)
  map_add' x y := by
    funext j
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, evalAt, mul_add, Finset.sum_add_distrib]
    ac_rfl
  map_smul' c z := by
    funext j
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      evalAt, mul_add, Finset.mul_sum]
    simp only [mul_left_comm _ c]

private theorem coordinates_injective : Function.Injective (coordinates d) := by
  intro x y h
  have he : Fin.append x.1 x.2 = Fin.append y.1 y.2 := by
    apply eq_of_values node_injective
    intro j
    rw [evalAt_append, evalAt_append]
    exact congrFun h j
  apply Prod.ext
  · funext i
    simpa only [Fin.append_left] using congrFun he (Fin.castAdd d i)
  · funext i
    simpa only [Fin.append_right] using congrFun he (Fin.natAdd d i)

theorem coordinates_inducing : IsInducing (coordinates d) :=
  (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr coordinates_injective)).isInducing

def rationals : Set ℝ := range ((↑) : ℚ → ℝ)

/-- Bad pairs are precisely those with at least d rational coordinates. -/
def Bad (x y : E d) : Prop :=
  d ≤ (hits rationals (coordinates d (x, y))).card

private theorem countable_bad (g : E d → E d × E d)
    (h : ∀ e : Fin d ↪ Fin (d + d), Function.Injective
      (fun x => fun i => coordinates d (g x) (e i))) :
    {x | Bad (g x).1 (g x).2}.Countable := by
  let Q := range (fun q : Fin d → ℚ => fun i => (q i : ℝ))
  let S (e : Fin d ↪ Fin (d + d)) := (fun x i => coordinates d (g x) (e i)) ⁻¹' Q
  have hc : (⋃ e, S e).Countable :=
    countable_iUnion fun e => (countable_range _).preimage (h e)
  apply hc.mono
  intro x hx
  let F := hits rationals (coordinates d (g x))
  have hn : d ≤ F.card := hx
  refine mem_iUnion.mpr ⟨(F.orderEmbOfCardLe hn).toEmbedding, ?_⟩
  have hq (i : Fin d) := mem_hits.mp (F.orderEmbOfCardLe_mem hn i)
  unfold rationals at hq
  choose q hq' using hq
  exact ⟨q, funext hq'⟩

theorem bad_left (y : E d) : {x | Bad x y}.Countable := by
  refine countable_bad (fun x => (x, y)) ?_
  intro e u v huv
  apply eq_of_values (node_injective.comp e.injective)
  exact fun i => add_right_cancel (congrFun huv i)

theorem bad_right (x : E d) : {y | Bad x y}.Countable := by
  refine countable_bad (fun y => (x, y)) ?_
  intro e u v huv
  apply eq_of_values (node_injective.comp e.injective)
  exact fun i => mul_left_cancel₀ (pow_pos (node_pos (e i)) d).ne'
    (add_left_cancel (congrFun huv i))

theorem bad_diagonal (d : ℕ) : {x : E d | Bad x x}.Countable := by
  refine countable_bad (fun x => (x, x)) ?_
  intro e u v huv
  apply eq_of_values (node_injective.comp e.injective)
  intro i
  apply mul_left_cancel₀ (add_pos one_pos (pow_pos (node_pos (e i)) d)).ne'
  rw [add_mul, add_mul, one_mul, one_mul]
  exact congrFun huv i

end Powers
