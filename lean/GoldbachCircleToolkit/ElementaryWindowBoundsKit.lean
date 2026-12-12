/-
Elementary analytic bounds shared by window / shell / moment arguments.

This module collects four small, self-contained pure-Mathlib inequalities that
recur across short-interval, geometric-sum and pretentious-distance arguments:

* `shell_transfer` — a monotone counting function that gains at least one unit on
  every multiplicative step `y ↦ (1+δ)y` gains at least `k` units on `(x/2, x]`
  once `(1+δ)^k ≤ 2`;
* `sum_range_geom_le` — every partial geometric sum is bounded by the infinite
  sum `(1-r)⁻¹`;
* `sum_range_geom_mul_le` — the weighted partial sum `Σ (j+1) r^j` is bounded by
  `r/(1-r)^2 + (1-r)⁻¹` (which is exactly `4` at `r = 1/2`);
* `rpow_le_rpow_of_log_le` — comparing real powers reduces to a linear
  inequality on the logarithmic scale;
* `weighted_l2_triangle` — the weighted ℓ² triangle inequality for an arbitrary
  finite index set and arbitrary positive weights.

Only `Mathlib` is imported; the statement set is deliberately generic so the
lemmas can be reused outside any single conjecture desk.

Attribution: written from scratch for this toolkit by an autonomous agent
working on the `CGandGameEngineLearner/goldbach-proofs` research desk; the shell
transfer argument follows the classical short-interval shell-counting reduction
used by Nagura-style arguments, the geometric bounds use the standard Mathlib
`HasSum` API, and the weighted ℓ² inequality is the usual Cauchy–Schwarz
(Minkowski) reduction.
-/
import Mathlib

namespace GoldbachCircleToolkit
namespace ElementaryWindowBounds

/-- Shell transfer: if `f` is monotone and every multiplicative step
`y ↦ (1+δ)y` on `[x₀, ∞)` gains at least `1`, then `k` shell steps upgrade the
interval `(x/2, x]` whenever `(1+δ)^k ≤ 2` and `2x₀ ≤ x`. -/
theorem shell_transfer {f : ℝ → ℝ} {δ x₀ x : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hx₀ : 0 < x₀) (_hk : 1 ≤ k)
    (hpow : (1 + δ) ^ k ≤ 2) (hx : 2 * x₀ ≤ x)
    (hmono : Monotone f)
    (hstep : ∀ y, x₀ ≤ y → 1 ≤ f ((1 + δ) * y) - f y) :
    (k : ℝ) ≤ f x - f (x / 2) := by
  have hx2_nonneg : (0 : ℝ) ≤ x / 2 := by linarith
  have hx0le : x₀ ≤ x / 2 := by linarith
  set r : ℝ := 1 + δ with hr
  have hr1 : (1 : ℝ) ≤ r := by rw [hr]; linarith
  set y : ℕ → ℝ := fun j => (x / 2) * r ^ j with hy
  have hy0 : y 0 = x / 2 := by simp [hy]
  have hyk : y k ≤ x := by
    have hrk : r ^ k ≤ 2 := by rw [hr] at hpow; exact hpow
    have hmul : (x / 2) * r ^ k ≤ (x / 2) * 2 :=
      mul_le_mul_of_nonneg_left hrk hx2_nonneg
    calc y k = (x / 2) * r ^ k := by simp [hy]
      _ ≤ (x / 2) * 2 := hmul
      _ = x := by ring
  have hterm : ∀ j : ℕ, (1 : ℝ) ≤ f (y (j + 1)) - f (y j) := by
    intro j
    have hbase : x₀ ≤ y j := by
      have h1 : (1 : ℝ) ≤ r ^ j := one_le_pow₀ hr1
      have hmul : (x / 2) * 1 ≤ (x / 2) * r ^ j :=
        mul_le_mul_of_nonneg_left h1 hx2_nonneg
      calc x₀ ≤ x / 2 := hx0le
        _ = (x / 2) * 1 := by ring
        _ ≤ (x / 2) * r ^ j := hmul
        _ = y j := by simp [hy]
    have hres : (1 : ℝ) ≤ f ((1 + δ) * y j) - f (y j) := hstep (y j) hbase
    have hyj : (1 + δ) * y j = y (j + 1) := by
      simp only [hy, hr]
      rw [pow_succ]
      ring
    rwa [hyj] at hres
  have hsum : (k : ℝ) ≤ Finset.sum (Finset.range k) (fun j => f (y (j + 1)) - f (y j)) := by
    calc (k : ℝ) = Finset.sum (Finset.range k) (fun _ => (1 : ℝ)) := by simp
      _ ≤ Finset.sum (Finset.range k) (fun j => f (y (j + 1)) - f (y j)) :=
          Finset.sum_le_sum (fun j _ => hterm j)
  have htel : Finset.sum (Finset.range k) (fun j => f (y (j + 1)) - f (y j)) =
      f (y k) - f (y 0) :=
    Finset.sum_range_sub (fun j => f (y j)) k
  have hmono_y : f (y k) ≤ f x := hmono hyk
  calc (k : ℝ) ≤ f (y k) - f (y 0) := by rw [← htel]; exact hsum
    _ = f (y k) - f (x / 2) := by rw [hy0]
    _ ≤ f x - f (x / 2) := by linarith

/-- Every partial geometric sum is bounded by the infinite geometric sum. -/
theorem sum_range_geom_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    Finset.sum (Finset.range K) (fun j => r ^ j) ≤ (1 - r)⁻¹ := by
  have hs : HasSum (fun n : ℕ => r ^ n) ((1 - r)⁻¹) := hasSum_geometric_of_lt_one hr0 hr1
  have h1 := hs.summable.sum_le_tsum (Finset.range K) (fun i _ => pow_nonneg hr0 i)
  rwa [hs.tsum_eq] at h1

/-- The weighted partial geometric sum `Σ (j+1) r^j` is bounded by its total. -/
theorem sum_range_geom_mul_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    Finset.sum (Finset.range K) (fun j => ((j : ℝ) + 1) * r ^ j) ≤
      r / (1 - r) ^ 2 + (1 - r)⁻¹ := by
  have hs1 : HasSum (fun n : ℕ => (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one
      (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
  have hs2 : HasSum (fun n : ℕ => r ^ n) ((1 - r)⁻¹) := hasSum_geometric_of_lt_one hr0 hr1
  have hsplit : Finset.sum (Finset.range K) (fun j => ((j : ℝ) + 1) * r ^ j)
      = Finset.sum (Finset.range K) (fun j => (j : ℝ) * r ^ j)
        + Finset.sum (Finset.range K) (fun j => r ^ j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have h1 := hs1.summable.sum_le_tsum (Finset.range K) (fun i _ => by positivity)
  have h2 := hs2.summable.sum_le_tsum (Finset.range K) (fun i _ => pow_nonneg hr0 i)
  rw [hs1.tsum_eq] at h1
  rw [hs2.tsum_eq] at h2
  rw [hsplit]
  linarith

/-- Comparing real powers reduces to a linear inequality on the logarithmic scale. -/
theorem rpow_le_rpow_of_log_le {A T y x : ℝ} (hA : 1 < A) (hT : 0 < T)
    (hx : y * Real.log A ≤ x * Real.log T) : T ^ (-x) ≤ A ^ (-y) := by
  have hstep : -(x * Real.log T) ≤ -y * Real.log A := by nlinarith
  calc T ^ (-x) = Real.exp (Real.log T * -x) := Real.rpow_def_of_pos hT _
    _ = Real.exp (-(x * Real.log T)) := by ring_nf
    _ ≤ Real.exp (-y * Real.log A) := Real.exp_le_exp.mpr hstep
    _ = A ^ (-y) := by
        rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < A) (-y)]
        ring_nf

/-- Weighted ℓ² triangle inequality for an arbitrary finite index set with
positive weights, from a pointwise triangle input. -/
theorem weighted_l2_triangle {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (a b c : ι → ℝ)
    (hc : ∀ i ∈ s, c i ≤ a i + b i) (hc0 : ∀ i ∈ s, 0 ≤ c i) :
    Real.sqrt (Finset.sum s (fun i => c i ^ 2 / w i)) ≤
      Real.sqrt (Finset.sum s (fun i => a i ^ 2 / w i)) +
        Real.sqrt (Finset.sum s (fun i => b i ^ 2 / w i)) := by
  set x : ι → ℝ := fun i => a i / Real.sqrt (w i) with hx
  set y : ι → ℝ := fun i => b i / Real.sqrt (w i) with hy
  set z : ι → ℝ := fun i => c i / Real.sqrt (w i) with hz
  have hsw : ∀ i ∈ s, (0 : ℝ) < Real.sqrt (w i) := fun i hi => Real.sqrt_pos.mpr (hw i hi)
  have hx2 : Finset.sum s (fun i => x i ^ 2) = Finset.sum s (fun i => a i ^ 2 / w i) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hx]
    field_simp
    rw [show Real.sqrt (w i) ^ 2 = w i by rw [Real.sq_sqrt (hw i hi).le]]
  have hy2 : Finset.sum s (fun i => y i ^ 2) = Finset.sum s (fun i => b i ^ 2 / w i) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hy]
    field_simp
    rw [show Real.sqrt (w i) ^ 2 = w i by rw [Real.sq_sqrt (hw i hi).le]]
  have hz2 : Finset.sum s (fun i => z i ^ 2) = Finset.sum s (fun i => c i ^ 2 / w i) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hz]
    field_simp
    rw [show Real.sqrt (w i) ^ 2 = w i by rw [Real.sq_sqrt (hw i hi).le]]
  have hpoint : ∀ i ∈ s, z i ≤ x i + y i := by
    intro i hi
    rw [hx, hy, hz]
    have hpos := hsw i hi
    calc c i / Real.sqrt (w i) ≤ (a i + b i) / Real.sqrt (w i) :=
          div_le_div_of_nonneg_right (hc i hi) hpos.le
      _ = a i / Real.sqrt (w i) + b i / Real.sqrt (w i) := by ring
  have hCS : Finset.sum s (fun i => x i * y i) ≤
      Real.sqrt (Finset.sum s (fun i => x i ^ 2)) *
        Real.sqrt (Finset.sum s (fun i => y i ^ 2)) :=
    Real.sum_mul_le_sqrt_mul_sqrt s x y
  have hkey : Finset.sum s (fun i => z i ^ 2) ≤
      (Real.sqrt (Finset.sum s (fun i => x i ^ 2)) +
        Real.sqrt (Finset.sum s (fun i => y i ^ 2))) ^ 2 := by
    have h1 : Finset.sum s (fun i => z i ^ 2) ≤ Finset.sum s (fun i => (x i + y i) ^ 2) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hz0 : (0 : ℝ) ≤ z i := by
        rw [hz]
        exact div_nonneg (hc0 i hi) (hsw i hi).le
      exact pow_le_pow_left₀ hz0 (hpoint i hi) 2
    have h2 : Finset.sum s (fun i => (x i + y i) ^ 2)
        = Finset.sum s (fun i => x i ^ 2) + 2 * Finset.sum s (fun i => x i * y i)
          + Finset.sum s (fun i => y i ^ 2) := by
      have hfun : (fun i => (x i + y i) ^ 2)
          = (fun i => x i ^ 2 + 2 * (x i * y i) + y i ^ 2) := by
        funext i
        ring
      rw [hfun, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have hA : (0 : ℝ) ≤ Finset.sum s (fun i => x i ^ 2) :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hB : (0 : ℝ) ≤ Finset.sum s (fun i => y i ^ 2) :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hcross : 2 * Finset.sum s (fun i => x i * y i) ≤
        2 * (Real.sqrt (Finset.sum s (fun i => x i ^ 2)) *
          Real.sqrt (Finset.sum s (fun i => y i ^ 2))) := by linarith
    nlinarith [h1, h2, hcross, hA, hB, Real.sq_sqrt hA, Real.sq_sqrt hB,
      Real.sqrt_nonneg (Finset.sum s (fun i => x i ^ 2)),
      Real.sqrt_nonneg (Finset.sum s (fun i => y i ^ 2))]
  have hfin : Real.sqrt (Finset.sum s (fun i => c i ^ 2 / w i)) ≤
      Real.sqrt (Finset.sum s (fun i => a i ^ 2 / w i)) +
        Real.sqrt (Finset.sum s (fun i => b i ^ 2 / w i)) := by
    rw [← hz2, ← hx2, ← hy2]
    calc Real.sqrt (Finset.sum s (fun i => z i ^ 2))
        ≤ Real.sqrt ((Real.sqrt (Finset.sum s (fun i => x i ^ 2)) +
            Real.sqrt (Finset.sum s (fun i => y i ^ 2))) ^ 2) := Real.sqrt_le_sqrt hkey
      _ = Real.sqrt (Finset.sum s (fun i => x i ^ 2)) +
            Real.sqrt (Finset.sum s (fun i => y i ^ 2)) := by
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg]
          positivity
  exact hfin

end ElementaryWindowBounds
end GoldbachCircleToolkit
