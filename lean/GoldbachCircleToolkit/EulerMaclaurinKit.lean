/-
Copyright (c) 2026 contributors to goldbach-grh-circle-toolkit.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from three files of CGandGameEngineLearner/goldbach-proofs at commit 1e0dc60e
(Apache-2.0), all under lean/Conjectures/EmberEdisonNumberTheory/:

(1) OaiDickmanMertensInputs/PrimeNumberTheoremAnd/Erdos970/EulerMaclaurin.lean
    (the B1 family: B1, integral_deriv_mul_add_const, intervalIntegrable_deriv_mul_B1,
    integral_deriv_mul_floor_add_one, sum_eq_integral_add_integral_deriv).
    Its header says, verbatim:

    Adapted from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/c39a751132c88b6e8080b74c74023fd95b3d8be0/PrimeNumberTheoremAnd/Erdos970/EulerMaclaurin.lean
    Apache License 2.0.

(2) LixiangBombieriVinogradov/AnalyticNumberTheory/AnalyticTools/Summation/EulerMaclaurin.lean
    (the kernels and their properties, the real first-order formula and the integration by
    parts for the periodised Bernoulli kernels).  Its header says, verbatim:

    SPDX-License-Identifier: Apache-2.0
    Copyright lixiang90 and contributors.
    Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
    Source AnalyticNumberTheory.AnalyticTools.Summation.EulerMaclaurin (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
    Adapted for Goldbach Proofs.

(3) LixiangBombieriVinogradov/AnalyticNumberTheory/RiemannZeta/FunctionalEquation.lean
    (the complex first-order formula and the complex integration by parts with j = 1).
    Its header says, verbatim:

    SPDX-License-Identifier: Apache-2.0
    Copyright lixiang90 and contributors.
    Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
    Source AnalyticNumberTheory.RiemannZeta.FunctionalEquation (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
    Adapted for Goldbach Proofs.

The file docs/attribution.d/EulerMaclaurinKit.md says which statements and proofs come from where.
-/
import Mathlib

/-!
# First-order Euler–Maclaurin summation and periodised Bernoulli kernels

For a function on a real interval whose derivative exists and is continuous, the sum over the
integers of a half-open interval equals an integral, endpoint terms and an integral against a
period-one kernel.  Three shapes are provided.

* `B1 x = x - ⌊x⌋₊ - 1 / 2` with `sum_eq_integral_add_integral_deriv` and
  `integral_deriv_mul_floor_add_one`: nonnegative real endpoints, values in any `RCLike` field,
  the derivative taken with `deriv`.
* `sawtooth x = {x} - 1 / 2` with `euler_maclaurin_first_order_Ioc`, `_Icc` and `_Ioc_nat`:
  natural or nonnegative real endpoints, the derivative given through `HasDerivAt`.
* `euler_maclaurin_first_order_Ioc_complex`, `_Icc_complex` and
  `integral_bernoulliKernel_one_mul_eq_sub_complex`: the complex-valued forms used for Dirichlet
  polynomials.

The periodised Bernoulli kernels `bernoulliKernel k` satisfy an integration by parts,
`integral_bernoulliKernel_mul_eq_sub`, whose case `j = 1` in the complex-valued form is
`integral_bernoulliKernel_one_mul_eq_sub_complex`.

Generalisations written for this module say so in their docstrings: the `RCLike` forms of the
sawtooth formula (names ending in `_rclike`) and `hasDerivWithinAt_bernoulliKernel_Ioi`, the right
derivative of the periodised Bernoulli kernels.  The integration by parts is proved from the
latter with Mathlib's `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le`; upstream proves
that identity by an induction over unit intervals.

Closest statements already on `main` (text comparison against `main` at `4f2fd13`, highest score 0.60):
`GoldbachCircleToolkit.ContinuousParseval.integral_eChar_int_shift` (a unit-interval integral of a
character, next to `integral_sawtooth_unit`), `GoldbachCircleToolkit.FejerSpectralEnvelope.continuous_p`,
`TwistedGRH.continuous_S` and `MajorArcGRH.continuous_hth'` (continuity of other functions),
`GoldbachCircleToolkit.SelbergSieve.rem_abs_le_one` (an absolute bound for a sieve remainder),
`MajorArcGRH.intervalIntegrable_sum` (integrability of a finite sum),
`GoldbachCircleToolkit.PowerSumGrid.nearest_grid_point` and `TwistedGRH.hasDerivAt_S`.  They share
only the shape of a statement; none concerns Bernoulli kernels or Euler–Maclaurin summation.
-/

namespace GoldbachCircleToolkit.EulerMaclaurin

open MeasureTheory Set Filter
open scoped Interval Topology

section Kernels

/-- The first periodised Bernoulli polynomial, centred: `x ↦ {x} - 1 / 2`, where `{x}` is the
fractional part. -/
noncomputable def sawtooth (x : ℝ) : ℝ :=
  Int.fract x - 1 / 2

/-- The `k`-th Bernoulli polynomial, periodised with period one. -/
noncomputable def periodicBernoulli (k : ℕ) (x : ℝ) : ℝ :=
  bernoulliFun k (Int.fract x)

/-- The periodised Bernoulli polynomial divided by `k !`.  Away from the integers the derivative
of the `(j + 1)`-th kernel is the `j`-th kernel. -/
noncomputable def bernoulliKernel (k : ℕ) (x : ℝ) : ℝ :=
  periodicBernoulli k x / (Nat.factorial k : ℝ)

theorem sawtooth_periodic : Function.Periodic sawtooth 1 := by
  intro x
  have hfract : Int.fract (x + 1) = Int.fract x := by simp
  rw [sawtooth, hfract, sawtooth]

theorem sawtooth_abs_le (x : ℝ) : |sawtooth x| ≤ 1 / 2 := by
  rw [sawtooth, abs_le]
  constructor
  · linarith [Int.fract_nonneg x]
  · linarith [Int.fract_lt_one x]

@[simp]
theorem sawtooth_intCast (n : ℤ) : sawtooth (n : ℝ) = -1 / 2 := by
  simp only [sawtooth, Int.fract_intCast]
  ring

@[simp]
theorem sawtooth_natCast (n : ℕ) : sawtooth (n : ℝ) = -1 / 2 := by
  simpa only [Int.cast_natCast] using sawtooth_intCast (n : ℤ)

theorem sawtooth_eq_on_Ico {n : ℤ} {x : ℝ} (hx : x ∈ Set.Ico (n : ℝ) (n + 1)) :
    sawtooth x = x - n - 1 / 2 := by
  have hfl : ⌊x⌋ = n := Int.floor_eq_iff.mpr hx
  rw [sawtooth, Int.fract, hfl]

theorem periodicBernoulli_periodic (k : ℕ) : Function.Periodic (periodicBernoulli k) 1 := by
  intro x
  have h1 : (1 : ℝ) = ((1 : ℤ) : ℝ) := Int.cast_one.symm
  rw [periodicBernoulli, h1, Int.fract_add_intCast, periodicBernoulli]

theorem bernoulliKernel_periodic (k : ℕ) : Function.Periodic (bernoulliKernel k) 1 := by
  intro x
  simp only [bernoulliKernel, periodicBernoulli_periodic k x]

@[simp]
theorem periodicBernoulli_zero (x : ℝ) : periodicBernoulli 0 x = 1 := by
  simp [periodicBernoulli, bernoulliFun_zero]

@[simp]
theorem bernoulliKernel_zero (x : ℝ) : bernoulliKernel 0 x = 1 := by
  simp [bernoulliKernel]

@[simp]
theorem periodicBernoulli_one (x : ℝ) : periodicBernoulli 1 x = sawtooth x := by
  simp [periodicBernoulli, bernoulliFun_one, sawtooth]

@[simp]
theorem bernoulliKernel_one (x : ℝ) : bernoulliKernel 1 x = sawtooth x := by
  simp [bernoulliKernel]

theorem periodicBernoulli_two (x : ℝ) :
    periodicBernoulli 2 x = (Int.fract x) ^ 2 - Int.fract x + 1 / 6 := by
  simp only [periodicBernoulli, bernoulliFun_two, one_div]

theorem bernoulliKernel_two (x : ℝ) :
    bernoulliKernel 2 x = ((Int.fract x) ^ 2 - Int.fract x + 1 / 6) / 2 := by
  rw [bernoulliKernel, periodicBernoulli_two]
  norm_num [Nat.factorial]

theorem bernoulliKernel_two_abs_le (x : ℝ) : |bernoulliKernel 2 x| ≤ 1 / 12 := by
  rw [bernoulliKernel_two]
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  have hquad : (Int.fract x - 1 / 2) ^ 2 = (Int.fract x) ^ 2 - Int.fract x + 1 / 4 := by ring
  have hsq_nonneg : 0 ≤ (Int.fract x - 1 / 2) ^ 2 := sq_nonneg _
  have hsq_le : (Int.fract x - 1 / 2) ^ 2 ≤ 1 / 4 := by
    nlinarith
  have hlo : -(1 / 12 : ℝ) ≤ ((Int.fract x) ^ 2 - Int.fract x + 1 / 6) / 2 := by linarith
  have hhi : ((Int.fract x) ^ 2 - Int.fract x + 1 / 6) / 2 ≤ 1 / 12 := by linarith
  rw [abs_le]
  exact ⟨hlo, hhi⟩

@[simp]
theorem periodicBernoulli_intCast (k : ℕ) (n : ℤ) :
    periodicBernoulli k (n : ℝ) = (bernoulli k : ℝ) := by
  rw [periodicBernoulli, Int.fract_intCast, bernoulliFun_eval_zero]

@[simp]
theorem bernoulliKernel_intCast (k : ℕ) (n : ℤ) :
    bernoulliKernel k (n : ℝ) = (bernoulli k : ℝ) / (Nat.factorial k : ℝ) := by
  rw [bernoulliKernel, periodicBernoulli_intCast]

/-- New in this module: `bernoulliKernel_intCast` at a natural number. -/
@[simp]
theorem bernoulliKernel_natCast (k : ℕ) (n : ℕ) :
    bernoulliKernel k (n : ℝ) = (bernoulli k : ℝ) / (Nat.factorial k : ℝ) := by
  simpa only [Int.cast_natCast] using bernoulliKernel_intCast k (n : ℤ)

@[simp]
theorem bernoulliKernel_two_intCast (n : ℤ) : bernoulliKernel 2 (n : ℝ) = 1 / 12 := by
  rw [bernoulliKernel_two, Int.fract_intCast]
  norm_num

@[simp]
theorem bernoulliKernel_two_natCast (n : ℕ) : bernoulliKernel 2 (n : ℝ) = 1 / 12 := by
  simpa only [Int.cast_natCast] using bernoulliKernel_two_intCast (n : ℤ)

theorem periodicBernoulli_eq_periodizedBernoulli (k : ℕ) (x : ℝ) :
    periodicBernoulli k x = periodizedBernoulli k (x : UnitAddCircle) := by
  have hfrac : Int.fract x ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    exact ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hcoe : (x : UnitAddCircle) = ((Int.fract x : ℝ) : UnitAddCircle) := by
    have hper : Function.Periodic (fun y : ℝ => (y : UnitAddCircle)) 1 :=
      fun y => AddCircle.coe_add_period 1 y
    have hsplit : x = Int.fract x + (⌊x⌋ : ℤ) * 1 := by
      have h := Int.floor_add_fract x
      linarith
    nth_rw 1 [hsplit]
    exact hper.int_mul ⌊x⌋ (Int.fract x)
  rw [hcoe, periodizedBernoulli, AddCircle.liftIco_coe_apply hfrac, periodicBernoulli]

theorem continuous_periodicBernoulli {k : ℕ} (hk : k ≠ 1) :
    Continuous (periodicBernoulli k) := by
  have hfun : periodicBernoulli k = fun x : ℝ => periodizedBernoulli k (x : UnitAddCircle) :=
    funext (periodicBernoulli_eq_periodizedBernoulli k)
  rw [hfun]
  exact (periodizedBernoulli.continuous hk).comp (AddCircle.continuous_mk' 1)

theorem continuous_bernoulliKernel {k : ℕ} (hk : k ≠ 1) :
    Continuous (bernoulliKernel k) :=
  (continuous_periodicBernoulli hk).div_const _

/-- On a closed unit interval the `(k + 1)`-th kernel is the translated Bernoulli polynomial
(needed here for `1 ≤ k`, since the value at the right end point is taken by continuity). -/
theorem bernoulliKernel_eq_on_Icc {k : ℕ} (hk : 1 ≤ k) (n : ℤ) {t : ℝ}
    (ht : t ∈ Set.Icc (n : ℝ) (n + 1)) :
    bernoulliKernel (k + 1) t = bernoulliFun (k + 1) (t - n) / (Nat.factorial (k + 1) : ℝ) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hne1 : k + 1 ≠ 1 := by omega
    rw [bernoulliKernel, periodicBernoulli,
      show (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) by push_cast; rfl,
      Int.fract_intCast, Int.cast_add, Int.cast_one, add_sub_cancel_left,
      bernoulliFun_endpoints_eq_of_ne_one hne1]
  · have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨ht.1, hlt⟩
    rw [bernoulliKernel, periodicBernoulli, Int.fract, hfl]

theorem bernoulliKernel_eq_on_Ico (k : ℕ) (n : ℤ) {t : ℝ} (ht : t ∈ Set.Ico (n : ℝ) (n + 1)) :
    bernoulliKernel k t = bernoulliFun k (t - n) / (Nat.factorial k : ℝ) := by
  have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ht
  rw [bernoulliKernel, periodicBernoulli, Int.fract, hfl]

theorem bernoulliKernel_bounded (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |bernoulliKernel k x| ≤ M := by
  have hcompact : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hcont : ContinuousOn (fun y : ℝ => |bernoulliFun k y| / (Nat.factorial k : ℝ)) (Set.Icc 0 1) :=
    ((continuous_bernoulliFun k).abs.div_const _).continuousOn
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hcont
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  have hx : Int.fract x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hval : |bernoulliKernel k x| = |bernoulliFun k (Int.fract x)| / (Nat.factorial k : ℝ) := by
    rw [bernoulliKernel, periodicBernoulli, abs_div]
    nth_rw 2 [abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))]
  rw [hval]
  exact (hM (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)

theorem measurable_bernoulliKernel (k : ℕ) : Measurable (bernoulliKernel k) :=
  ((continuous_bernoulliFun k).measurable.comp measurable_fract).div_const _

theorem intervalIntegrable_bernoulliKernel_mul (k : ℕ) {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun t => bernoulliKernel k t * g t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  obtain ⟨M, _, hM⟩ := bernoulliKernel_bounded k
  have hbound : IntegrableOn (fun t => M * ‖g t‖) (Set.Icc a b) :=
    (hg.norm.integrableOn_Icc).const_mul M
  have hmeas_b : AEStronglyMeasurable (bernoulliKernel k) (volume.restrict (Set.Icc a b)) := by
    refine ((continuous_bernoulliFun k).div_const _).aestronglyMeasurable.comp_aemeasurable
      measurable_fract.aemeasurable
  refine Integrable.mono' hbound
    (hmeas_b.mul (hg.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM t) (abs_nonneg _)

/-- New in this module: the complex-valued form of `intervalIntegrable_bernoulliKernel_mul`. -/
theorem intervalIntegrable_bernoulliKernel_mul_complex (k : ℕ) {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun t => (bernoulliKernel k t : ℂ) * g t) volume a b := by
  obtain ⟨M, _, hM⟩ := bernoulliKernel_bounded k
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine Integrable.mono' (hg.norm.integrableOn_Icc.const_mul M) ?_ ?_
  · exact ((Complex.continuous_ofReal.aestronglyMeasurable.comp_measurable
      (measurable_bernoulliKernel k)).mul (hg.aestronglyMeasurable measurableSet_Icc))
  · filter_upwards with t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)

/-- New in this module: the sawtooth is integrable on every interval. -/
theorem intervalIntegrable_sawtooth {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable sawtooth volume a b := by
  simpa only [bernoulliKernel_one, mul_one] using
    intervalIntegrable_bernoulliKernel_mul 1 hab (g := fun _ => 1) continuousOn_const

/-- New in this module: the complex-valued sawtooth is integrable on every interval. -/
theorem intervalIntegrable_sawtooth_complex {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun t => (sawtooth t : ℂ)) volume a b := by
  simpa only [bernoulliKernel_one, mul_one] using
    intervalIntegrable_bernoulliKernel_mul_complex 1 hab (g := fun _ => 1) continuousOn_const

theorem integral_sawtooth_unit (n : ℤ) : ∫ t in (n : ℝ)..(n + 1), sawtooth t = 0 := by
  have hcongr : ∫ t in (n : ℝ)..(n + 1), sawtooth t =
      ∫ t in (n : ℝ)..(n + 1), (t - n - 1 / 2) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t ∂volume, t ≠ (n : ℝ) + 1 := ae_iff.mpr (by simp)
    filter_upwards [hne] with t ht_ne ht_mem
    rw [Set.uIoc_of_le (by linarith)] at ht_mem
    exact sawtooth_eq_on_Ico ⟨ht_mem.1.le, lt_of_le_of_ne ht_mem.2 ht_ne⟩
  rw [hcongr]
  have hd : ∀ t ∈ Set.uIcc (n : ℝ) (n + 1),
      HasDerivAt (fun u : ℝ => (u - n - 1 / 2) ^ 2 / 2) (t - n - 1 / 2) t := by
    intro t _
    convert ((((hasDerivAt_id' t).sub_const (n : ℝ)).sub_const (1 / 2 : ℝ)).pow 2).div_const 2
      using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- New in this module: `integral_sawtooth_unit` with a natural end point. -/
theorem integral_sawtooth_unit_nat (n : ℕ) : ∫ t in (n : ℝ)..(n + 1), sawtooth t = 0 := by
  have h := integral_sawtooth_unit (n : ℤ)
  rw [Int.cast_natCast n] at h
  exact h

end Kernels

section B1

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

/-- The first Bernoulli function written with the natural floor; it agrees with `sawtooth` on
`[0, ∞)` (`B1_eq_sawtooth`). -/
noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2

theorem aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
  unfold B1
  fun_prop

theorem abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  have h1 := Nat.floor_le (a := x) hx
  have h2 := Nat.lt_succ_floor x
  rw [Nat.cast_succ] at h2
  rw [abs_le]
  constructor <;> linarith

/-- New in this module: `B1` at a natural number. -/
theorem B1_natCast (n : ℕ) : B1 (n : ℝ) = -1 / 2 := by
  norm_num [B1]

/-- New in this module: on the nonnegative half-line the two kernels `B1` and `sawtooth` agree. -/
theorem B1_eq_sawtooth {x : ℝ} (hx : 0 ≤ x) : B1 x = sawtooth x := by
  have h1 : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx
  have h2 : x < ((⌊x⌋₊ : ℕ) : ℝ) + 1 := by
    have h := Nat.lt_succ_floor x
    rw [Nat.cast_succ] at h
    exact h
  have hf : ⌊x⌋ = ((⌊x⌋₊ : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast h1, by push_cast; exact h2⟩
  unfold B1 sawtooth
  rw [Int.fract, hf]
  push_cast
  ring

theorem integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b)
    (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp

theorem intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp)
    ((RCLike.continuous_ofReal (K := 𝕜)).comp_aestronglyMeasurable aestronglyMeasurable_B1)
    (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)

theorem integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a -
      (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
    _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) - deriv f t * B1 t) := by
      congr
      ext
      simp only [B1]
      push_cast
      ring
    _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
      exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop))
        (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
    _ = _ := by
      conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
      rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

/-- First-order Euler–Maclaurin formula for a function on `[a, b]` with nonnegative real end
points, in terms of `B1`.  Upstream statement and proof (Mathlib Abel summation plus
`integral_deriv_mul_floor_add_one`). -/
theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff
    (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, Finset.sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring

end B1

section FirstOrder

/-- New in this module, with a new proof: the sawtooth form of the first-order formula on
`[a, b]` with nonnegative real end points and values in any `RCLike` field.  It is read off
`sum_eq_integral_add_integral_deriv` through `B1_eq_sawtooth`. -/
theorem euler_maclaurin_first_order_Ioc_nat_rclike {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) {f f' : ℝ → 𝕜}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc a b)) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (n : ℝ) =
      (∫ t in a..b, f t) + (∫ t in a..b, sawtooth t * f' t) -
        (sawtooth b * f b - sawtooth a * f a) := by
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc a b) : deriv f t = f' t := (hf t ht).deriv
  have h_cont : ContinuousOn (deriv f) [[a, b]] := by
    rw [Set.uIcc_of_le hab]
    exact ContinuousOn.congr hf' (fun t ht => hderiv t ht)
  have h := sum_eq_integral_add_integral_deriv (𝕜 := 𝕜) ha hab
    (fun t ht => (hf t ht).differentiableAt) h_cont
  rw [h]
  have hi : (∫ t in a..b, deriv f t * B1 t) = ∫ t in a..b, sawtooth t * f' t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    rw [hderiv t ht, B1_eq_sawtooth (ha.trans ht.1)]
    exact mul_comm _ _
  rw [hi, B1_eq_sawtooth (ha.trans hab), B1_eq_sawtooth ha]
  ring

/-- New in this module: the sawtooth form of the first-order formula on `[M, N]` with natural end
points and values in any `RCLike` field. -/
theorem euler_maclaurin_first_order_Ioc_rclike {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ} (hMN : M ≤ N)
    {f f' : ℝ → 𝕜}
    (hf : ∀ t ∈ Set.Icc (M : ℝ) N, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (M : ℝ) N)) :
    ∑ n ∈ Finset.Ioc M N, f (n : ℝ) =
      (∫ t in (M : ℝ)..N, f t) + (f N - f M) / 2 + ∫ t in (M : ℝ)..N, sawtooth t * f' t := by
  have h := euler_maclaurin_first_order_Ioc_nat_rclike (a := (M : ℝ)) (b := (N : ℝ))
    (Nat.cast_nonneg M) (Nat.cast_le.mpr hMN) hf hf'
  rw [Nat.floor_natCast, Nat.floor_natCast, sawtooth_natCast, sawtooth_natCast] at h
  push_cast at h
  rw [h]
  ring

/-- New in this module: the closed-interval form of `euler_maclaurin_first_order_Ioc_rclike`. -/
theorem euler_maclaurin_first_order_Icc_rclike {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ} (hMN : M ≤ N)
    {f f' : ℝ → 𝕜}
    (hf : ∀ t ∈ Set.Icc (M : ℝ) N, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (M : ℝ) N)) :
    ∑ n ∈ Finset.Icc M N, f (n : ℝ) =
      (∫ t in (M : ℝ)..N, f t) + (f M + f N) / 2 +
        ∫ t in (M : ℝ)..N, sawtooth t * f' t := by
  rw [Finset.Icc_eq_cons_Ioc hMN, Finset.sum_cons,
    euler_maclaurin_first_order_Ioc_rclike hMN hf hf']
  ring

/-- First-order Euler–Maclaurin formula on `[a, b]` with nonnegative real end points.
Upstream statement; here a specialisation of `euler_maclaurin_first_order_Ioc_nat_rclike`
(upstream derives it from `euler_maclaurin_first_order_Ioc_int`, which is not restated). -/
theorem euler_maclaurin_first_order_Ioc_nat {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc a b)) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (n : ℝ) =
      (∫ t in a..b, f t) + (∫ t in a..b, sawtooth t * f' t) -
        (sawtooth b * f b - sawtooth a * f a) :=
  euler_maclaurin_first_order_Ioc_nat_rclike ha hab hf hf'

/-- First-order Euler–Maclaurin formula on `[M, N]` with natural end points.  Upstream statement;
here a specialisation of `euler_maclaurin_first_order_Ioc_rclike`. -/
theorem euler_maclaurin_first_order_Ioc {M N : ℕ} (hMN : M ≤ N) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (M : ℝ) N, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (M : ℝ) N)) :
    ∑ n ∈ Finset.Ioc M N, f (n : ℝ) =
      (∫ t in (M : ℝ)..N, f t) + (f N - f M) / 2 + ∫ t in (M : ℝ)..N, sawtooth t * f' t :=
  euler_maclaurin_first_order_Ioc_rclike hMN hf hf'

/-- First-order Euler–Maclaurin formula on `[M, N]` with natural end points, closed form.
Upstream statement; here a specialisation of `euler_maclaurin_first_order_Icc_rclike`. -/
theorem euler_maclaurin_first_order_Icc {M N : ℕ} (hMN : M ≤ N) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (M : ℝ) N, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (M : ℝ) N)) :
    ∑ n ∈ Finset.Icc M N, f (n : ℝ) =
      (∫ t in (M : ℝ)..N, f t) + (f M + f N) / 2 +
        ∫ t in (M : ℝ)..N, sawtooth t * f' t :=
  euler_maclaurin_first_order_Icc_rclike hMN hf hf'

/-- Complex-valued first-order Euler–Maclaurin formula on `[M, N]`, closed form.  Upstream
statement; upstream derives the half-open form from it, here both are the case `ℂ` of the
`RCLike` forms above. -/
theorem euler_maclaurin_first_order_Icc_complex {M N : ℕ} (hMN : M ≤ N) {f f' : ℝ → ℂ}
    (hf : ∀ t ∈ Set.Icc (M : ℝ) N, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (M : ℝ) N)) :
    ∑ n ∈ Finset.Icc M N, f (n : ℝ) =
      (∫ t in (M : ℝ)..N, f t) + (f M + f N) / 2 +
        ∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * f' t :=
  euler_maclaurin_first_order_Icc_rclike hMN hf hf'

/-- Complex-valued first-order Euler–Maclaurin formula on `[M, N]`, half-open form.  Upstream
statement; upstream proves it from the closed form by splitting real and imaginary parts, here
it is the case `ℂ` of `euler_maclaurin_first_order_Ioc_rclike`. -/
theorem euler_maclaurin_first_order_Ioc_complex {M N : ℕ} (hMN : M ≤ N) {f f' : ℝ → ℂ}
    (hf : ∀ t ∈ Set.Icc (M : ℝ) N, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (M : ℝ) N)) :
    ∑ n ∈ Finset.Ioc M N, f (n : ℝ) =
      (∫ t in (M : ℝ)..N, f t) + (f N - f M) / 2 +
        ∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * f' t :=
  euler_maclaurin_first_order_Ioc_rclike hMN hf hf'

end FirstOrder

section IntegrationByParts

/-- The derivative of the translated Bernoulli polynomial: the `(j + 1)`-th polynomial over
`(j + 1)!` differentiates to the `j`-th over `j!`.  This is the derivative computation in the
proof of upstream's `integral_bernoulliKernel_mul_eq_sub_subinterval`, isolated. -/
theorem hasDerivAt_bernoulliFun_shift (j : ℕ) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => bernoulliFun (j + 1) (y - n) / (Nat.factorial (j + 1) : ℝ))
      (bernoulliFun j (t - n) / (Nat.factorial j : ℝ)) t := by
  have hcomp : HasDerivAt (fun y : ℝ => bernoulliFun (j + 1) (y - n))
      (((j + 1 : ℕ) : ℝ) * bernoulliFun j (t - n)) t := by
    have h1 := hasDerivAt_bernoulliFun (j + 1) (t - n)
    have h2 : HasDerivAt (fun y : ℝ => y - (n : ℝ)) 1 t := (hasDerivAt_id' t).sub_const _
    have hc := h1.comp t h2
    simpa only [Function.comp_def, Nat.add_sub_cancel, mul_one] using hc
  convert hcomp.div_const (Nat.factorial (j + 1) : ℝ) using 1
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hj1]

/-- New in this module: the `(j + 1)`-th kernel has the `j`-th kernel as a right derivative at
every point (`j ≥ 1` is needed for the value at the point itself). -/
theorem hasDerivWithinAt_bernoulliKernel_Ioi (j : ℕ) (hj : 1 ≤ j) (x : ℝ) :
    HasDerivWithinAt (bernoulliKernel (j + 1)) (bernoulliKernel j x) (Set.Ioi x) x := by
  have hxn : ⌊x⌋ ≤ x := Int.floor_le x
  have hx1 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have hco : x ∈ Set.Ico (⌊x⌋ : ℝ) (⌊x⌋ + 1) := ⟨hxn, hx1⟩
  have hu := hasDerivAt_bernoulliFun_shift j ⌊x⌋ x
  have hmem : Set.Ioo x ((⌊x⌋ : ℝ) + 1) ∈ 𝓝[Set.Ioi x] x := by
    rw [Metric.mem_nhdsWithin_iff]
    refine ⟨((⌊x⌋ : ℝ) + 1) - x, sub_pos.mpr hx1, fun y hy => ⟨hy.2, ?_⟩⟩
    have hdy : dist y x < ((⌊x⌋ : ℝ) + 1) - x := Metric.mem_ball.mp hy.1
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.2)] at hdy
    linarith
  have heq : bernoulliKernel (j + 1) =ᶠ[𝓝[Set.Ioi x] x]
      (fun y : ℝ => bernoulliFun (j + 1) (y - ⌊x⌋) / (Nat.factorial (j + 1) : ℝ)) := by
    filter_upwards [hmem] with y hy
    exact bernoulliKernel_eq_on_Ico (j + 1) ⌊x⌋ ⟨hxn.trans_lt hy.1 |>.le, hy.2⟩
  have hval : bernoulliKernel (j + 1) x = bernoulliFun (j + 1) (x - ⌊x⌋) / (Nat.factorial (j + 1) : ℝ) :=
    bernoulliKernel_eq_on_Icc hj ⌊x⌋ ⟨hxn, hx1.le⟩
  have h := hu.hasDerivWithinAt.congr_of_eventuallyEq heq hval
  rw [bernoulliKernel_eq_on_Ico j ⌊x⌋ hco]
  exact h

/-- Integration by parts for the periodised Bernoulli kernels on any real interval.
Upstream statement; the proof here is new: Mathlib's `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le`
applied to `bernoulliKernel (j + 1) • g`, whose right derivative is
`hasDerivWithinAt_bernoulliKernel_Ioi` (upstream inducts over unit intervals). -/
theorem integral_bernoulliKernel_mul_eq_sub (j : ℕ) (hj : 1 ≤ j) {a b : ℝ} (hab : a ≤ b)
    {g g' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Set.Icc a b)) :
    ∫ t in a..b, bernoulliKernel j t * g t =
      (bernoulliKernel (j + 1) b * g b - bernoulliKernel (j + 1) a * g a) -
        ∫ t in a..b, bernoulliKernel (j + 1) t * g' t := by
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hF : ContinuousOn (fun t => bernoulliKernel (j + 1) t * g t) (Set.Icc a b) :=
    (continuous_bernoulliKernel (by omega)).continuousOn.mul hg_cont
  have hderiv : ∀ x ∈ Set.Ioo a b,
      HasDerivWithinAt (fun t => bernoulliKernel (j + 1) t * g t)
        (bernoulliKernel j x * g x + bernoulliKernel (j + 1) x * g' x) (Set.Ioi x) x :=
    fun x hx =>
      (hasDerivWithinAt_bernoulliKernel_Ioi j hj x).mul
        (hg x (Set.mem_Icc_of_Ioo hx)).hasDerivWithinAt
  have hint : IntervalIntegrable
      (fun x => bernoulliKernel j x * g x + bernoulliKernel (j + 1) x * g' x) volume a b :=
    (intervalIntegrable_bernoulliKernel_mul j hab hg_cont).add
      (intervalIntegrable_bernoulliKernel_mul (j + 1) hab hg')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hF hderiv hint
  rw [intervalIntegral.integral_add (intervalIntegrable_bernoulliKernel_mul j hab hg_cont)
    (intervalIntegrable_bernoulliKernel_mul (j + 1) hab hg')] at hftc
  linarith

/-- New in this module: the complex-valued integration by parts for the periodised Bernoulli
kernels on any real interval (the same Mathlib lemma, applied with `E = ℂ`). -/
theorem integral_bernoulliKernel_mul_eq_sub_complex (j : ℕ) (hj : 1 ≤ j) {a b : ℝ} (hab : a ≤ b)
    {g g' : ℝ → ℂ}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Set.Icc a b)) :
    ∫ t in a..b, (bernoulliKernel j t : ℂ) * g t =
      ((bernoulliKernel (j + 1) b : ℂ) * g b - (bernoulliKernel (j + 1) a : ℂ) * g a) -
        ∫ t in a..b, (bernoulliKernel (j + 1) t : ℂ) * g' t := by
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hF : ContinuousOn (fun t => (bernoulliKernel (j + 1) t : ℂ) * g t) (Set.Icc a b) :=
    (Complex.continuous_ofReal.comp (continuous_bernoulliKernel (by omega))).continuousOn.mul
      hg_cont
  have hderiv : ∀ x ∈ Set.Ioo a b,
      HasDerivWithinAt (fun t => (bernoulliKernel (j + 1) t : ℂ) * g t)
        ((bernoulliKernel j x : ℂ) * g x + (bernoulliKernel (j + 1) x : ℂ) * g' x)
        (Set.Ioi x) x := by
    intro x hx
    have h1 : HasDerivWithinAt (fun t => (bernoulliKernel (j + 1) t : ℂ)) (bernoulliKernel j x)
        (Set.Ioi x) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt x
        (hasDerivWithinAt_bernoulliKernel_Ioi j hj x)
    exact h1.mul (hg x (Set.mem_Icc_of_Ioo hx)).hasDerivWithinAt
  have hint : IntervalIntegrable
      (fun x => (bernoulliKernel j x : ℂ) * g x + (bernoulliKernel (j + 1) x : ℂ) * g' x)
      volume a b :=
    (intervalIntegrable_bernoulliKernel_mul_complex j hab hg_cont).add
      (intervalIntegrable_bernoulliKernel_mul_complex (j + 1) hab hg')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hF hderiv hint
  rw [intervalIntegral.integral_add (intervalIntegrable_bernoulliKernel_mul_complex j hab hg_cont)
    (intervalIntegrable_bernoulliKernel_mul_complex (j + 1) hab hg')] at hftc
  linear_combination hftc

/-- Complex-valued integration by parts from the sawtooth to the second periodised Bernoulli
polynomial, on `[M, N]` with natural end points.  Upstream statement; here the case `j = 1` of
`integral_bernoulliKernel_mul_eq_sub_complex` (upstream splits real and imaginary parts of the
real-valued identity). -/
theorem integral_bernoulliKernel_one_mul_eq_sub_complex {M N : ℕ} (hMN : M ≤ N) {g g' : ℝ → ℂ}
    (hg : ∀ t ∈ Set.Icc (M : ℝ) N, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Set.Icc (M : ℝ) N)) :
    ∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * g t =
      ((1 / 12 : ℂ) * g N - (1 / 12 : ℂ) * g M) - ∫ t in (M : ℝ)..N, (bernoulliKernel 2 t : ℂ) * g' t := by
  have h := integral_bernoulliKernel_mul_eq_sub_complex 1 le_rfl (Nat.cast_le.mpr hMN) hg hg'
  simp only [bernoulliKernel_one, Nat.reduceAdd, bernoulliKernel_two_natCast] at h
  have hc : ((1 / 12 : ℝ) : ℂ) = (1 / 12 : ℂ) := by norm_num
  rw [hc] at h
  exact h

/-- The second periodised Bernoulli polynomial has zero mean over every unit interval. -/
theorem integral_bernoulliKernel_two_unit (n : ℤ) :
    ∫ t in (n : ℝ)..((n + 1 : ℤ) : ℝ), bernoulliKernel 2 t = 0 := by
  have h := integral_bernoulliKernel_mul_eq_sub 2 (by decide) (a := (n : ℝ))
    (b := ((n + 1 : ℤ) : ℝ)) (Int.cast_le.mpr (Int.le_add_one le_rfl)) (g := fun _ => 1)
    (g' := fun _ => 0) (fun t _ => hasDerivAt_const t (1 : ℝ)) continuousOn_const
  simp only [mul_one, mul_zero, intervalIntegral.integral_zero, bernoulliKernel_intCast] at h
  linarith

/-- New in this module: `integral_bernoulliKernel_two_unit` with a natural end point, read off
the integration by parts directly (the third kernel is periodic, so the boundary terms cancel). -/
theorem integral_bernoulliKernel_two_unit_nat (n : ℕ) :
    ∫ t in (n : ℝ)..(n + 1), bernoulliKernel 2 t = 0 := by
  have h := integral_bernoulliKernel_mul_eq_sub 2 (by decide) (a := (n : ℝ)) (b := (n : ℝ) + 1)
    (le_add_of_nonneg_right zero_le_one) (g := fun _ => 1) (g' := fun _ => 0)
    (fun t _ => hasDerivAt_const t (1 : ℝ)) continuousOn_const
  simp only [mul_one, mul_zero, intervalIntegral.integral_zero] at h
  rw [bernoulliKernel_periodic (2 + 1) ((n : ℝ)), bernoulliKernel_natCast] at h
  linarith

end IntegrationByParts

end GoldbachCircleToolkit.EulerMaclaurin
