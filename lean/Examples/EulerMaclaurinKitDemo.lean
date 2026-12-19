import GoldbachCircleToolkit.EulerMaclaurinKit

/-!
# Worked examples for `EulerMaclaurinKit`

Three concrete checks on the identity map, each calling one of the main theorems and evaluating
both sides.

* `sumEqIntegralDemo`: `sum_eq_integral_add_integral_deriv` on `[1, 3]`; both sides are `5`.
* `eulerMaclaurinIocDemo`: `euler_maclaurin_first_order_Ioc_complex` on `Ioc 1 3`; both sides
  are `5` (`2 + 3` and `4 + 1 + 0`).
* `integralBernoulliKernelDemo`: `integral_bernoulliKernel_one_mul_eq_sub_complex` on `[1, 2]`;
  both sides are `1 / 12`.
-/

namespace GoldbachCircleToolkit.EulerMaclaurinDemo

open GoldbachCircleToolkit.EulerMaclaurin
open MeasureTheory
open scoped Interval

/-- The sum over `Ioc 1 3` is `2 + 3`. -/
theorem sum_Ioc_one_three : (∑ k ∈ Finset.Ioc (1 : ℕ) 3, (k : ℝ)) = (5 : ℝ) := by
  have hIoc : Finset.Ioc (1 : ℕ) 3 = {2, 3} := by decide
  rw [hIoc, Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num

/-- The same sum, complex-valued. -/
theorem sum_Ioc_one_three_complex : (∑ k ∈ Finset.Ioc (1 : ℕ) 3, ((k : ℝ) : ℂ)) = (5 : ℂ) := by
  have hIoc : Finset.Ioc (1 : ℕ) 3 = {2, 3} := by decide
  rw [hIoc, Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num

/-- The sawtooth has zero integral over `[1, 3]`, two whole periods. -/
theorem integral_sawtooth_one_three :
    (∫ t in ((1 : ℕ) : ℝ)..((3 : ℕ) : ℝ), sawtooth t) = 0 := by
  have hb1 : (((1 : ℕ) : ℝ) + 1 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  have hb2 : (((2 : ℕ) : ℝ) + 1 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  have hu1 : (∫ t in ((1 : ℕ) : ℝ)..((1 : ℕ) : ℝ) + 1, sawtooth t) = 0 :=
    integral_sawtooth_unit_nat 1
  rw [hb1] at hu1
  have hu2 : (∫ t in ((2 : ℕ) : ℝ)..((2 : ℕ) : ℝ) + 1, sawtooth t) = 0 :=
    integral_sawtooth_unit_nat 2
  rw [hb2] at hu2
  have h1 : IntervalIntegrable sawtooth volume ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) :=
    intervalIntegrable_sawtooth (by norm_num)
  have h2 : IntervalIntegrable sawtooth volume ((2 : ℕ) : ℝ) ((3 : ℕ) : ℝ) :=
    intervalIntegrable_sawtooth (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hu1, hu2, add_zero]

/-- `sum_eq_integral_add_integral_deriv` for the identity map on `[1, 3]`. -/
theorem sumEqIntegralDemo :
    (∑ k ∈ Finset.Ioc (1 : ℕ) 3, (k : ℝ)) =
      ((1 : ℕ) : ℝ) * B1 ((1 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) * B1 ((3 : ℕ) : ℝ) +
        (∫ t in ((1 : ℕ) : ℝ)..((3 : ℕ) : ℝ), t) +
        ∫ t in ((1 : ℕ) : ℝ)..((3 : ℕ) : ℝ), B1 t := by
  have h := sum_eq_integral_add_integral_deriv (𝕜 := ℝ) (f := id) (a := ((1 : ℕ) : ℝ))
    (b := ((3 : ℕ) : ℝ)) (by norm_num) (by norm_num) (fun _ _ => differentiableAt_id)
    (show ContinuousOn (deriv id) [[((1 : ℕ) : ℝ), ((3 : ℕ) : ℝ)]] from
      continuousOn_const.congr (fun x _ => deriv_id x))
  simpa only [id_eq, Nat.floor_natCast, deriv_id, one_mul, RCLike.ofReal_real_eq_id] using h

/-- Both sides of `sumEqIntegralDemo` are `5`: `2 + 3` and `-1 / 2 + 3 / 2 + 4 + 0`. -/
theorem sumEqIntegralDemoEval :
    (∑ k ∈ Finset.Ioc (1 : ℕ) 3, (k : ℝ)) = (5 : ℝ) ∧
      (((1 : ℕ) : ℝ) * B1 ((1 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) * B1 ((3 : ℕ) : ℝ) +
        (∫ t in ((1 : ℕ) : ℝ)..((3 : ℕ) : ℝ), t) +
        ∫ t in ((1 : ℕ) : ℝ)..((3 : ℕ) : ℝ), B1 t) = (5 : ℝ) := by
  refine ⟨sum_Ioc_one_three, ?_⟩
  have hB : (∫ t in ((1 : ℕ) : ℝ)..((3 : ℕ) : ℝ), B1 t) = 0 := by
    have e : (∫ t in ((1 : ℕ) : ℝ)..((3 : ℕ) : ℝ), B1 t) =
        ∫ t in ((1 : ℕ) : ℝ)..((3 : ℕ) : ℝ), sawtooth t :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le (by norm_num)] at ht
        exact B1_eq_sawtooth ((by norm_num : (0 : ℝ) ≤ ((1 : ℕ) : ℝ)).trans ht.1)
    rw [e, integral_sawtooth_one_three]
  rw [B1_natCast, B1_natCast, integral_id, hB]
  norm_num

/-- `euler_maclaurin_first_order_Ioc_complex` for the identity map read as complex-valued on
`Ioc 1 3`. -/
theorem eulerMaclaurinIocDemo :
    (∑ n ∈ Finset.Ioc (1 : ℕ) 3, ((n : ℝ) : ℂ)) =
      (∫ t in ((1 : ℕ) : ℝ)..((3 : ℕ) : ℝ), ((t : ℝ) : ℂ)) +
        ((((3 : ℕ) : ℝ) : ℂ) - (((1 : ℕ) : ℝ) : ℂ)) / 2 +
        ∫ t in ((1 : ℕ) : ℝ)..((3 : ℕ) : ℝ), (sawtooth t : ℂ) := by
  have hd : ∀ t ∈ Set.Icc ((1 : ℕ) : ℝ) ((3 : ℕ) : ℝ),
      HasDerivAt (fun x : ℝ => ((x : ℝ) : ℂ)) (1 : ℂ) t := by
    intro t _
    simpa using (hasDerivAt_id' t).ofReal_comp
  have h := euler_maclaurin_first_order_Ioc_complex (M := 1) (N := 3) (by norm_num)
    (f := fun x : ℝ => ((x : ℝ) : ℂ)) (f' := fun _ => (1 : ℂ)) hd continuousOn_const
  simpa only [mul_one] using h

/-- Both sides of `eulerMaclaurinIocDemo` are `5`: `2 + 3` and `4 + 1 + 0`. -/
theorem eulerMaclaurinIocDemoEval :
    (∑ n ∈ Finset.Ioc (1 : ℕ) 3, ((n : ℝ) : ℂ)) = (5 : ℂ) ∧
      ((∫ t in ((1 : ℕ) : ℝ)..((3 : ℕ) : ℝ), ((t : ℝ) : ℂ)) +
        ((((3 : ℕ) : ℝ) : ℂ) - (((1 : ℕ) : ℝ) : ℂ)) / 2 +
        ∫ t in ((1 : ℕ) : ℝ)..((3 : ℕ) : ℝ), (sawtooth t : ℂ)) = (5 : ℂ) := by
  have hi : IntervalIntegrable (fun t : ℝ => t) volume ((1 : ℕ) : ℝ) ((3 : ℕ) : ℝ) :=
    continuousOn_id.intervalIntegrable
  have hint : (∫ t in ((1 : ℕ) : ℝ)..((3 : ℕ) : ℝ), ((t : ℝ) : ℂ)) = (4 : ℂ) := by
    have e := Complex.ofRealCLM.intervalIntegral_comp_comm (a := ((1 : ℕ) : ℝ))
      (b := ((3 : ℕ) : ℝ)) (f := fun t : ℝ => t) hi
    simp only [Complex.ofRealCLM_apply, integral_id] at e
    rw [show ((((((3 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) / 2 : ℝ) : ℂ)) = (4 : ℂ) by norm_num] at e
    exact e
  have hsaw : (∫ t in ((1 : ℕ) : ℝ)..((3 : ℕ) : ℝ), (sawtooth t : ℂ)) = (0 : ℂ) := by
    have e := Complex.ofRealCLM.intervalIntegral_comp_comm (a := ((1 : ℕ) : ℝ))
      (b := ((3 : ℕ) : ℝ)) (f := sawtooth) (intervalIntegrable_sawtooth (by norm_num))
    rw [integral_sawtooth_one_three] at e
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_zero] at e
    exact e
  refine ⟨sum_Ioc_one_three_complex, ?_⟩
  rw [hint, hsaw]
  norm_num

/-- `integral_bernoulliKernel_one_mul_eq_sub_complex` for the identity map read as
complex-valued on `[1, 2]`. -/
theorem integralBernoulliKernelDemo :
    (∫ t in ((1 : ℕ) : ℝ)..((2 : ℕ) : ℝ), (sawtooth t : ℂ) * ((t : ℝ) : ℂ)) =
      ((1 / 12 : ℂ) * (((2 : ℕ) : ℝ) : ℂ) - (1 / 12 : ℂ) * (((1 : ℕ) : ℝ) : ℂ)) -
        ∫ t in ((1 : ℕ) : ℝ)..((2 : ℕ) : ℝ), (bernoulliKernel 2 t : ℂ) := by
  have hd : ∀ t ∈ Set.Icc ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ),
      HasDerivAt (fun x : ℝ => ((x : ℝ) : ℂ)) (1 : ℂ) t := by
    intro t _
    simpa using (hasDerivAt_id' t).ofReal_comp
  have h := integral_bernoulliKernel_one_mul_eq_sub_complex (M := 1) (N := 2) (by norm_num)
    (g := fun x : ℝ => ((x : ℝ) : ℂ)) (g' := fun _ => (1 : ℂ)) hd continuousOn_const
  simpa only [mul_one] using h

/-- Both sides of `integralBernoulliKernelDemo` are `1 / 12`: on `(1, 2)` the sawtooth is
`t - 3 / 2`, the integral of `(t - 3 / 2) * t` is `1 / 12`, and the second Bernoulli kernel has
zero mean over the unit interval. -/
theorem integralBernoulliKernelDemoEval :
    (∫ t in ((1 : ℕ) : ℝ)..((2 : ℕ) : ℝ), (sawtooth t : ℂ) * ((t : ℝ) : ℂ)) = (1 / 12 : ℂ) ∧
      ((1 / 12 : ℂ) * (((2 : ℕ) : ℝ) : ℂ) - (1 / 12 : ℂ) * (((1 : ℕ) : ℝ) : ℂ)) -
          ∫ t in ((1 : ℕ) : ℝ)..((2 : ℕ) : ℝ), (bernoulliKernel 2 t : ℂ) = (1 / 12 : ℂ) := by
  have hcongr : (∫ t in ((1 : ℕ) : ℝ)..((2 : ℕ) : ℝ), (sawtooth t : ℂ) * ((t : ℝ) : ℂ)) =
      ∫ t in ((1 : ℕ) : ℝ)..((2 : ℕ) : ℝ), (((t - (1 : ℝ) - 1 / 2) * t : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t ∂volume, t ≠ ((2 : ℕ) : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hne] with t ht_ne ht
    rw [Set.uIoc_of_le (by norm_num)] at ht
    rw [sawtooth_eq_on_Ico (n := (1 : ℤ))
      ⟨le_of_lt (by simpa using ht.1), by
        rw [show (((1 : ℤ) : ℝ) + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num]
        exact lt_of_le_of_ne ht.2 ht_ne⟩]
    push_cast
    ring
  have hreal : ∀ t ∈ Set.Icc ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ),
      HasDerivAt (fun u : ℝ => (u ^ 3 / 3 - (3 / 4 : ℝ) * u ^ 2 : ℝ))
        ((t - (1 : ℝ) - 1 / 2) * t) t := fun t _ => by
    have h0 : HasDerivAt (fun u : ℝ => (u ^ 3 / 3 - (3 / 4 : ℝ) * u ^ 2 : ℝ))
        (3 * t ^ (3 - 1) * 1 / 3 - (3 / 4 : ℝ) * (2 * t ^ (2 - 1) * 1)) t :=
      ((hasDerivAt_id' t).pow 3).div_const 3 |>.sub
        ((hasDerivAt_id' t).pow 2 |>.const_mul (3 / 4 : ℝ))
    exact h0.congr_deriv (by ring)
  have hcont : ContinuousOn (fun t : ℝ => (((t - (1 : ℝ) - 1 / 2) * t : ℝ) : ℂ))
      [[((1 : ℕ) : ℝ), ((2 : ℕ) : ℝ)]] :=
    Complex.continuous_ofReal.comp_continuousOn (by fun_prop)
  have hint : IntervalIntegrable (fun t : ℝ => (((t - (1 : ℝ) - 1 / 2) * t : ℝ) : ℂ))
      volume ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) := hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ => ((y ^ 3 / 3 - (3 / 4 : ℝ) * y ^ 2 : ℝ) : ℂ))
    (f' := fun t : ℝ => (((t - (1 : ℝ) - 1 / 2) * t : ℝ) : ℂ))
    (fun x hx =>
      ((hreal x (Set.uIcc_of_le (a := ((1 : ℕ) : ℝ)) (b := ((2 : ℕ) : ℝ)) (by norm_num) ▸ hx :
        x ∈ Set.Icc ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ))).ofReal_comp))
    hint
  have hL : (∫ t in ((1 : ℕ) : ℝ)..((2 : ℕ) : ℝ), (sawtooth t : ℂ) * ((t : ℝ) : ℂ)) =
      (1 / 12 : ℂ) := by
    rw [hcongr]
    exact hftc.trans (by norm_num)
  have hP : (∫ t in ((1 : ℕ) : ℝ)..((2 : ℕ) : ℝ), (bernoulliKernel 2 t : ℂ)) = (0 : ℂ) := by
    have hi : IntervalIntegrable (bernoulliKernel 2) volume ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) := by
      simpa only [mul_one] using
        intervalIntegrable_bernoulliKernel_mul 2 (by norm_num) (g := fun _ => (1 : ℝ))
          continuousOn_const
    have e := Complex.ofRealCLM.intervalIntegral_comp_comm (a := ((1 : ℕ) : ℝ))
      (b := ((2 : ℕ) : ℝ)) (f := bernoulliKernel 2) hi
    have hb : (((1 : ℕ) : ℝ) + 1 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    have hu : (∫ t in ((1 : ℕ) : ℝ)..((1 : ℕ) : ℝ) + 1, bernoulliKernel 2 t) = 0 :=
      integral_bernoulliKernel_two_unit_nat 1
    rw [hb] at hu
    rw [hu] at e
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_zero] at e
    exact e
  refine ⟨hL, ?_⟩
  rw [hP]
  norm_num

end GoldbachCircleToolkit.EulerMaclaurinDemo
