import Mathlib

/-!
# Norm bounds for geometric sums and periodic sums

Every minor-arc estimate starts from a bound on the initial-segment sum of a point on the unit
circle, and from a bound on the initial-segment sums of a sequence that repeats with period `q`
and sums to zero over one period.  The task files of the upstream repository re-prove these
bounds one at a time: a scan of `lean/Conjectures` there finds `norm_geometric_phase_sum_le`
declared in 33 files, `norm_geometric_sum_le_two_div` in 33, `norm_geometric_sum_le_card` in 28
and `periodic_sum_norm_le`, declared with `lemma`, in 40.

* `norm_geometric_sum_le_card`: for `z` on the unit circle the geometric sum is at most `N`.
* `norm_geometric_sum_le_two_div`: for `z` on the unit circle, `z ≠ 1`, it is at most
  `2 / ‖z - 1‖`.
* `norm_geometric_phase_sum_le`: for the phase `exp (2 π i x)`, `sin πx ≠ 0`, it is at most
  `1 / |sin πx|`.
* `periodic_sum_norm_le`: a `q`-periodic sequence whose sum over one period is zero and whose
  terms have norm at most `1` has initial-segment sums of norm at most `q`.

The statements keep the shape the upstream files use, so that a task file can cite one of them
without rewriting its sum.

## Relation to other modules of this repository

The same facts are on `main` in other shapes.  `GoldbachCircleToolkit.NormalisedExpKit` fixes the
phase `e x = exp (2 π i x)` and states the geometric bounds for it: `NormalisedExp.sum_e_le_card`,
`NormalisedExp.sum_e_mul_norm_le_two`, `NormalisedExp.sum_e_le_min`, and
`NormalisedExp.norm_e_sub_one` for the chord distance from `1`, which is the private step of
`norm_geometric_phase_sum_le` here.  `RegularizedLSeriesMellin.norm_sum_range_le_of_periodic` is
the periodic bound, in any seminormed commutative group and for `Function.Periodic f q`.
`TwistedGRHResidue.exp_eq_ex` bridges yet another normalised exponential.  This module does not
depend on any of them: it gives the shapes the upstream task files cite, which is the only thing
it does.

## Attribution

Adapted from `CGAndGameEngineLearner/goldbach-proofs` at commit `1e0dc60e` (Apache-2.0).  The three
geometric statements and their proofs, and the private chord identity, follow
`lean/Conjectures/Erdos/P148.lean`, lines 19506–19559, in the namespace `OAI.Problem337`; the
periodic statement and its proof follow `lean/Conjectures/Goldbach/ArcMajorFloor.lean`, lines
236–250, in the namespace `OAI.LargePrimeGaps`.  The headers of those files say, verbatim:

> OpenAI, Short Egyptian fractions, September 25, 2026.
> Original mathematics and formalization by OpenAI, Apache License 2.0.
> Source is github.com/openai/math at adc7f1241b42e322a6451854ab7e4b4c146bf78a.
> MiniMax-M78 adapted the counting consumer and proof for the frozen Erdős problem 148.
> Changes include the counting-only entry, the frozen statement bridge and compatible source layout.

and

> The analytic material in the namespaces OAI.LargePrimeGaps is selected and adapted
> from OpenAI's openai/math, lean/OAI/NumberTheory/PrimeGaps, at revision
> f5702854040e97fa7675c21ba37a9608f5f92dd3, licensed under Apache 2.0 (see LICENSE).
> It is specialized to the declarations required for the small-modulus estimate and
> ported from toolchain 4.34.1 to the version locked by this repository.
-/

namespace GoldbachCircleToolkit.GeometricSumBound

open Finset

/-- The distance of the phase `exp (2 π i x)` from `1` is twice the sine of half the angle: the
instance of `Complex.norm_exp_I_mul_ofReal_sub_one` at `2 π x`. -/
private theorem norm_exp_phase_sub_one (x : ℝ) :
    ‖Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) - 1‖ =
      2 * |Real.sin (Real.pi * x)| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  have heq : 2 * Real.pi * x / 2 = Real.pi * x := by ring
  rw [heq, Real.norm_eq_abs, abs_mul]
  norm_num

/-- The geometric sum of a point on the unit circle is at most its number of terms.
`NormalisedExp.sum_e_le_card` is this bound for the phase `e x` of `NormalisedExpKit`. -/
theorem norm_geometric_sum_le_card {z : ℂ} (hz : ‖z‖ = 1) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ (N : ℝ) := by
  calc
    ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ ∑ j ∈ Finset.range N, ‖z ^ j‖ := norm_sum_le _ _
    _ = (N : ℝ) := by simp [norm_pow, hz]

/-- The geometric sum of a point `z` of the unit circle other than `1` is at most `2 / ‖z - 1‖`:
the closed form of the geometric sum and the triangle inequality.  `NormalisedExp.sum_e_mul_norm_le_two`
is the same bound, multiplied through, for the phase `e x` of `NormalisedExpKit`. -/
theorem norm_geometric_sum_le_two_div {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq hne, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz]; norm_num

/-- The geometric sum of the phase `exp (2 π i x)` is at most `1 / |sin πx|`: the bound of
`norm_geometric_sum_le_two_div` for that phase, read through the chord distance. -/
theorem norm_geometric_phase_sum_le {x : ℝ} (hx : Real.sin (Real.pi * x) ≠ 0)
    (N : ℕ) :
    ‖∑ j ∈ Finset.range N, (Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))) ^ j‖ ≤
      1 / |Real.sin (Real.pi * x)| := by
  have habs : 0 < |Real.sin (Real.pi * x)| := abs_pos.mpr hx
  have hne : Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) ≠ 1 := by
    intro h
    have hn := norm_exp_phase_sub_one x
    rw [h, sub_self, norm_zero] at hn
    linarith
  have hbound := norm_geometric_sum_le_two_div
    (Complex.norm_exp_I_mul_ofReal (2 * Real.pi * x)) hne N
  rw [norm_exp_phase_sub_one] at hbound
  convert hbound using 1
  field_simp

/-- A sequence of complex numbers that repeats with period `q`, sums to zero over one period and
has terms of norm at most `1` has initial-segment sums of norm at most `q`.  This is
`RegularizedLSeriesMellin.norm_sum_range_le_of_periodic` for `ℂ` and `C = 1`, with the
periodicity written as `f (q + n) = f n`. -/
theorem periodic_sum_norm_le {f : ℕ → ℂ} {q : ℕ} (hq : 0 < q)
    (hp : ∀ n, f (q+n) = f n) (hz : ∑ n ∈ range q, f n = 0)
    (hb : ∀ n, ‖f n‖ ≤ 1) (N : ℕ) : ‖∑ n ∈ range N, f n‖ ≤ q := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN : N < q
    · calc
        _ ≤ ∑ n ∈ range N, ‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ range N, (1:ℝ) := sum_le_sum (fun n _ => hb n)
        _ = N := by simp
        _ ≤ q := by exact_mod_cast hN.le
    · have he : q+(N-q) = N := Nat.add_sub_of_le (not_lt.mp hN)
      rw [←he, sum_range_add, hz, zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)

end GoldbachCircleToolkit.GeometricSumBound
