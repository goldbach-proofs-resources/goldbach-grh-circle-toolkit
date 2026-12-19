/-
Copyright (c) 2026 The Goldbach Circle Toolkit contributors. Apache-2.0 license. -/
import Mathlib
import GoldbachCircleToolkit.DivisorMultiplicityFactorKit
import GoldbachCircleToolkit.ZeroFreeLogDerivBoundKit

/-!
# Quantitative partial fractions for the logarithmic derivative on the unit disk

A function `f` that is analytic on the closed unit disk, satisfies `f 0 = 1` and is bounded by
`B` on the circle of radius `24/25` has finitely many zeros in the closed disk of radius
`22/25`.  Writing those zeros with multiplicity as `Z`, the logarithmic derivative of `f`
decomposes into the principal parts `∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ)` plus a remainder that is
controlled by an explicit constant.  On the smaller disk `‖z‖ ≤ 83/100` and away from the
zeros,

  `‖logDeriv f z - ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ)‖ ≤ 79344 * Real.log B`.

The zero count is also controlled, `∑ ρ ∈ Z, (m ρ : ℝ) ≤ Real.log B / Real.log (12 / 11)`,
which is the disk version of Jensen's formula at the radii `12 / 11`.

## Structure of the argument

The proof factors `f` as a divisor polynomial times a cofactor `g` that is analytic and nowhere
zero on the closed disk of radius `22/25` (`exists_divisorPoly_factor`).  Jensen's bound
(`jensen_diskDivisor_bound`) bounds the total multiplicity `S`.  Comparing `f` and the divisor
polynomial on the circle of radius `24/25` bounds `g` there by `B * (25 / 2) ^ S`, and the
maximum principle upgrades this to the closed disk.  At the centre `f 0 = 1` gives
`1 / ‖g 0‖ = ∏ ρ ∈ Z, ‖ρ‖ ^ m ρ ≤ (22 / 25) ^ S`, hence

  `‖g‖ / ‖g 0‖ ≤ B * ((25 / 2) * (22 / 25)) ^ S = B * 11 ^ S`.

The multiplicity bound turns the exponent into `Real.log 11 ≤ 28 * Real.log (12 / 11)`, so
`Real.log (M / ‖g 0‖) ≤ 29 * Real.log B`.  The quantitative zero-free bound of the companion
module, `norm_logDeriv_le_of_zeroFree`, then supplies the factor `2736`, and `2736 * 29 = 79344`.

## Main declarations

* `logDeriv_partial_fraction_unit_quantitative`: the decomposition with constant `79344`.
* `logDeriv_partial_fraction_unit`: the same statement with the constant `130200`, the value
  used by the hand-written sources this kit was distilled from.

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib plus two repository modules.
-/

noncomputable section

open Complex Metric Set Filter
open scoped BigOperators

open GoldbachCircleToolkit.DivisorMultiplicityFactor
open GoldbachCircleToolkit.ZeroFreeLogDerivBound

namespace GoldbachCircleToolkit.AnalyticDiskDivisor

/-- **Quantitative partial-fraction expansion of `f'/f` on the unit disk**:
if `f` is analytic on the closed unit disk, `f 0 = 1`, and `‖f‖ ≤ B` on the circle of radius
`24/25` with `2 ≤ B`, then the zeros of `f` in the closed disk of radius `22/25`, counted with
multiplicity, are finite; their total multiplicity is at most `Real.log B / Real.log (12 / 11)`;
and for `‖z‖ ≤ 83/100` with `f z ≠ 0` the remainder of the partial-fraction expansion is at most
`79344 * Real.log B`. -/
theorem logDeriv_partial_fraction_unit_quantitative {f : ℂ → ℂ} {B : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf0 : f 0 = 1)
    (hB : 2 ≤ B)
    (hfB : ∀ w ∈ Metric.sphere (0 : ℂ) (24 / 25), ‖f w‖ ≤ B) :
    ∃ Z : Finset ℂ,
      (↑Z : Set ℂ) = {ρ ∈ Metric.closedBall (0 : ℂ) (22 / 25) | f ρ = 0} ∧
      ((∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤ Real.log B / Real.log (12 / 11)) ∧
      ∀ z : ℂ, ‖z‖ ≤ 83 / 100 → f z ≠ 0 →
        ‖logDeriv f z - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖
          ≤ 79344 * Real.log B := by
  have hB0 : 0 < B := by linarith
  have hLpos : 0 < Real.log (12 / 11 : ℝ) := Real.log_pos (by norm_num)
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self (by norm_num)
  -- Step 1: factor out the zeros in the closed disk of radius `22/25`.
  obtain ⟨Z, g, hZset, hgan, hgZ, hfac⟩ :=
    exists_divisorPoly_factor (c := (0 : ℂ)) (r := 22 / 25) (R := 1) (f := f)
      (by norm_num) (by norm_num) (hf.mono Metric.ball_subset_closedBall)
      ⟨0, h0ball, by rw [hf0]; exact one_ne_zero⟩
  have hZsub : ∀ ρ ∈ Z, ρ ∈ Metric.closedBall (0 : ℂ) (22 / 25) := by
    intro ρ hρ
    have hmem : ρ ∈ (Z : Set ℂ) := by simpa using hρ
    rw [hZset] at hmem
    exact hmem.1
  have hZnorm : ∀ ρ ∈ Z, ‖ρ‖ ≤ 22 / 25 := by
    intro ρ hρ
    simpa [Metric.mem_closedBall, dist_zero_right] using hZsub ρ hρ
  -- Step 2: the cofactor does not vanish on that closed disk.
  have hgne : ∀ z ∈ Metric.closedBall (0 : ℂ) (22 / 25), g z ≠ 0 := by
    intro z hz hgz
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball (by norm_num) hz
    have hfz : f z = 0 := by rw [hfac z hz1, hgz, mul_zero]
    have hmem : z ∈ (Z : Set ℂ) := by
      rw [hZset]
      exact ⟨hz, hfz⟩
    exact hgZ z (by simpa using hmem) hgz
  -- Step 3: Jensen at the radii `22/25 < 24/25`.
  have hdcJ : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) (24 / 25)) := by
    refine DifferentiableOn.diffContOnCl (s := Metric.ball (0 : ℂ) (24 / 25)) ?_
    rw [closure_ball (0 : ℂ) (by norm_num : (24 : ℝ) / 25 ≠ 0)]
    exact hgan.differentiableOn.mono (Metric.closedBall_subset_ball (by norm_num))
  have hfacJ : ∀ z ∈ Metric.closedBall (0 : ℂ) (24 / 25),
      f z = divisorPoly Z (fun ρ => analyticOrderNatAt f ρ) z * g z := by
    intro z hz
    simpa only [divisorPoly] using hfac z (Metric.closedBall_subset_ball (by norm_num) hz)
  have hJ := jensen_diskDivisor_bound (c := (0 : ℂ)) (r := 22 / 25) (R := 24 / 25) (M := B)
    (f := f) (g := g) (Z := Z) (m := fun ρ => analyticOrderNatAt f ρ)
    (by norm_num) (by norm_num) hB0 (by rw [hf0]; exact one_ne_zero) hdcJ hZsub hfacJ hfB
  have hJ' : (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) * Real.log (12 / 11) ≤ Real.log B := by
    have h1 : ((24 : ℝ) / 25) / (22 / 25) = 12 / 11 := by norm_num
    have h2 : ‖f (0 : ℂ)‖ = 1 := by rw [hf0]; simp
    simpa [h1, h2] using hJ
  refine ⟨Z, hZset, (le_div_iff₀ hLpos).mpr hJ', ?_⟩
  -- Step 4: the cofactor bounds and their total multiplicity.
  set S : ℕ := ∑ ρ ∈ Z, analyticOrderNatAt f ρ with hSdef
  set M : ℝ := B * (25 / 2 : ℝ) ^ S with hMdef
  have hM0 : 0 < M := by
    rw [hMdef]
    exact mul_pos hB0 (pow_pos (by norm_num) S)
  have hPsphere : ∀ z ∈ Metric.sphere (0 : ℂ) (24 / 25),
      (2 / 25 : ℝ) ^ S ≤ ‖divisorPoly Z (fun ρ => analyticOrderNatAt f ρ) z‖ := by
    intro z hz
    have hzn : ‖z‖ = 24 / 25 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hprod : ‖divisorPoly Z (fun ρ => analyticOrderNatAt f ρ) z‖
        = ∏ ρ ∈ Z, ‖z - ρ‖ ^ analyticOrderNatAt f ρ := by
      rw [divisorPoly, norm_prod]
      exact Finset.prod_congr rfl fun ρ _ => by rw [norm_pow]
    rw [hprod, hSdef, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun ρ _ => by positivity) fun ρ hρ => ?_
    have h1 : ‖z‖ - ‖ρ‖ ≤ ‖z - ρ‖ := norm_sub_norm_le z ρ
    have h2 : ‖ρ‖ ≤ 22 / 25 := hZnorm ρ hρ
    rw [hzn] at h1
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hgsphere : ∀ z ∈ Metric.sphere (0 : ℂ) (24 / 25), ‖g z‖ ≤ M := by
    intro z hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 :=
      Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num)) hz
    have hfz : ‖f z‖ = ‖divisorPoly Z (fun ρ => analyticOrderNatAt f ρ) z‖ * ‖g z‖ := by
      simp only [hfac z hz1, norm_mul, divisorPoly]
    have hPz : (2 / 25 : ℝ) ^ S ≤ ‖divisorPoly Z (fun ρ => analyticOrderNatAt f ρ) z‖ :=
      hPsphere z hz
    have hkey : ‖g z‖ * ‖divisorPoly Z (fun ρ => analyticOrderNatAt f ρ) z‖ ≤ B := by
      rw [mul_comm, ← hfz]
      exact hfB z hz
    have hle : ‖g z‖ ≤ B / (2 / 25 : ℝ) ^ S := by
      rw [le_div_iff₀ (pow_pos (by norm_num) S)]
      calc ‖g z‖ * (2 / 25 : ℝ) ^ S
          ≤ ‖g z‖ * ‖divisorPoly Z (fun ρ => analyticOrderNatAt f ρ) z‖ :=
            mul_le_mul_of_nonneg_left hPz (norm_nonneg _)
        _ ≤ B := hkey
    have hpow : B / (2 / 25 : ℝ) ^ S = B * (25 / 2 : ℝ) ^ S := by
      rw [div_eq_mul_inv, ← inv_pow]
      congr 1
      norm_num
    rw [hMdef, ← hpow]
    exact hle
  have hgclosed : ∀ z ∈ Metric.closedBall (0 : ℂ) (24 / 25), ‖g z‖ ≤ M := by
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := g)
      (U := Metric.ball (0 : ℂ) (24 / 25)) Metric.isBounded_ball hdcJ ?_ ?_
    · intro w hw
      rw [frontier_ball (0 : ℂ) (by norm_num : (24 : ℝ) / 25 ≠ 0)] at hw
      exact hgsphere w hw
    · rw [closure_ball (0 : ℂ) (by norm_num : (24 : ℝ) / 25 ≠ 0)]
      exact hz
  -- Step 5: `f 0 = 1` evaluates the modulus of the cofactor at the centre.
  have hP0norm : ‖divisorPoly Z (fun ρ => analyticOrderNatAt f ρ) (0 : ℂ)‖
      = ∏ ρ ∈ Z, ‖ρ‖ ^ analyticOrderNatAt f ρ := by
    rw [divisorPoly, norm_prod]
    refine Finset.prod_congr rfl fun ρ _ => ?_
    rw [norm_pow, show (0 : ℂ) - ρ = -ρ by ring, norm_neg]
  have hone : (1 : ℂ) = divisorPoly Z (fun ρ => analyticOrderNatAt f ρ) (0 : ℂ) * g 0 := by
    rw [← hf0]
    simpa only [divisorPoly] using hfac 0 h0ball
  have hnorm : (1 : ℝ) = ‖divisorPoly Z (fun ρ => analyticOrderNatAt f ρ) (0 : ℂ)‖ * ‖g 0‖ := by
    have h := congrArg (fun w : ℂ => ‖w‖) hone
    simpa [norm_mul] using h
  have hnorm0 : ‖g (0 : ℂ)‖ = (∏ ρ ∈ Z, ‖ρ‖ ^ analyticOrderNatAt f ρ)⁻¹ := by
    rw [hP0norm] at hnorm
    exact eq_inv_of_mul_eq_one_right hnorm.symm
  -- Step 6: `‖g‖ / ‖g 0‖ ≤ B * 11 ^ S` on the closed disk of radius `22/25`.
  have hPle : ∏ ρ ∈ Z, ‖ρ‖ ^ analyticOrderNatAt f ρ ≤ (22 / 25 : ℝ) ^ S := by
    rw [hSdef, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun ρ _ => by positivity) fun ρ hρ =>
      pow_le_pow_left₀ (norm_nonneg _) (hZnorm ρ hρ) _
  have hratio : M / ‖g (0 : ℂ)‖ ≤ B * 11 ^ S := by
    rw [hMdef, hnorm0, div_inv_eq_mul]
    have hstep : B * (25 / 2 : ℝ) ^ S * (∏ ρ ∈ Z, ‖ρ‖ ^ analyticOrderNatAt f ρ)
        ≤ B * (25 / 2 : ℝ) ^ S * (22 / 25 : ℝ) ^ S :=
      mul_le_mul_of_nonneg_left hPle (mul_nonneg hB0.le (pow_nonneg (by norm_num) S))
    refine hstep.trans (le_of_eq ?_)
    have h11 : B * (25 / 2 : ℝ) ^ S * (22 / 25 : ℝ) ^ S = B * 11 ^ S := by
      rw [mul_assoc, ← mul_pow, show (25 / 2 : ℝ) * (22 / 25) = 11 by norm_num]
    exact h11
  -- Step 7: the exponent `29` and the zero-free disk bound of the companion module.
  have hg0ne : g (0 : ℂ) ≠ 0 := hgne 0 (Metric.mem_closedBall_self (by norm_num))
  have hratio_pos : 0 < M / ‖g (0 : ℂ)‖ :=
    div_pos hM0 (norm_pos_iff.mpr hg0ne)
  have h29 : Real.log (M / ‖g (0 : ℂ)‖) ≤ 29 * Real.log B := by
    have h1 : Real.log (M / ‖g (0 : ℂ)‖) ≤ Real.log (B * 11 ^ S) :=
      Real.log_le_log hratio_pos hratio
    have h2 : Real.log (B * 11 ^ S) = Real.log B + (S : ℝ) * Real.log 11 := by
      rw [Real.log_mul hB0.ne' (pow_ne_zero _ (by norm_num : (11 : ℝ) ≠ 0)), Real.log_pow]
    have h3 : Real.log 11 ≤ 28 * Real.log (12 / 11) := by
      have h : (11 : ℝ) ≤ (12 / 11) ^ 28 := by norm_num
      have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 11) h
      rwa [Real.log_pow] at hlog
    have hJ'' : (S : ℝ) * Real.log (12 / 11) ≤ Real.log B := by
      simpa [hSdef] using hJ'
    have h4 : (S : ℝ) * Real.log 11 ≤ 28 * Real.log B := by
      calc (S : ℝ) * Real.log 11
          ≤ (S : ℝ) * (28 * Real.log (12 / 11)) :=
            mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg S)
        _ = 28 * ((S : ℝ) * Real.log (12 / 11)) := by ring
        _ ≤ 28 * Real.log B := mul_le_mul_of_nonneg_left hJ'' (by norm_num)
    calc Real.log (M / ‖g (0 : ℂ)‖) ≤ Real.log (B * 11 ^ S) := h1
      _ = Real.log B + (S : ℝ) * Real.log 11 := h2
      _ ≤ Real.log B + 28 * Real.log B := by linarith
      _ = 29 * Real.log B := by ring
  have hgbound : ∀ z ∈ Metric.closedBall (0 : ℂ) (22 / 25), ‖g z‖ ≤ M :=
    fun z hz => hgclosed z (Metric.closedBall_subset_closedBall (by norm_num) hz)
  have hmain : ∀ z : ℂ, ‖z‖ ≤ 83 / 100 → ‖logDeriv g z‖ ≤ 79344 * Real.log B := by
    intro z hz
    have h := norm_logDeriv_le_of_zeroFree (g := g) (M := M) hM0 hgan hgne hgbound hz
    calc ‖logDeriv g z‖ ≤ 2736 * Real.log (M / ‖g (0 : ℂ)‖) := h
      _ ≤ 2736 * (29 * Real.log B) := mul_le_mul_of_nonneg_left h29 (by norm_num)
      _ = 79344 * Real.log B := by ring
  -- Step 8: assemble the partial fraction expansion at a point away from the zeros.
  intro z hzr hfz
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hzZ : z ∉ Z := by
    intro hzmem
    have hmem : z ∈ (Z : Set ℂ) := by simpa using hzmem
    rw [hZset] at hmem
    exact hfz hmem.2
  have hzmem22 : z ∈ Metric.closedBall (0 : ℂ) (22 / 25) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hgz : g z ≠ 0 := hgne z hzmem22
  have hsplit : logDeriv f z =
      (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)) + logDeriv g z := by
    have hopen : Metric.ball (0 : ℂ) 1 ∈ nhds z := Metric.isOpen_ball.mem_nhds hz1
    have hev : f =ᶠ[nhds z] (divisorPoly Z (fun ρ => analyticOrderNatAt f ρ) * g) :=
      Filter.eventuallyEq_of_mem hopen fun w hw => by
        show f w = divisorPoly Z (fun ρ => analyticOrderNatAt f ρ) w * g w
        simpa only [divisorPoly] using hfac w hw
    have hlog_eq : logDeriv f z =
        logDeriv (divisorPoly Z (fun ρ => analyticOrderNatAt f ρ) * g) z := by
      simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    rw [hlog_eq,
      logDeriv_mul z (divisorPoly_ne_zero_of_not_mem hzZ) hgz
        (divisorPoly_differentiable Z _ z) ((hgan z hz1).differentiableAt),
      logDeriv_divisorPoly hzZ]
  calc ‖logDeriv f z - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖
      = ‖logDeriv g z‖ := by rw [hsplit, add_sub_cancel_left]
    _ ≤ 79344 * Real.log B := hmain z hzr

/-- **Partial-fraction expansion with the constant of the hand-written sources**:
the statement of `logDeriv_partial_fraction_unit_quantitative` with `130200` in place of
`79344`.  The wrapper only weakens the numerical constant, since `79344 ≤ 130200`. -/
theorem logDeriv_partial_fraction_unit {f : ℂ → ℂ} {B : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf0 : f 0 = 1)
    (hB : 2 ≤ B)
    (hfB : ∀ w ∈ Metric.sphere (0 : ℂ) (24 / 25), ‖f w‖ ≤ B) :
    ∃ Z : Finset ℂ,
      (↑Z : Set ℂ) = {ρ ∈ Metric.closedBall (0 : ℂ) (22 / 25) | f ρ = 0} ∧
      ((∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤ Real.log B / Real.log (12 / 11)) ∧
      ∀ z : ℂ, ‖z‖ ≤ 83 / 100 → f z ≠ 0 →
        ‖logDeriv f z - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖
          ≤ 130200 * Real.log B := by
  obtain ⟨Z, hZset, hmass, hrem⟩ :=
    logDeriv_partial_fraction_unit_quantitative hf hf0 hB hfB
  refine ⟨Z, hZset, hmass, fun z hz hfz => ?_⟩
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  exact (hrem z hz hfz).trans (mul_le_mul_of_nonneg_right (by norm_num) hlogB)

end GoldbachCircleToolkit.AnalyticDiskDivisor
