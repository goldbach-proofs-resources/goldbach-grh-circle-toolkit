import GoldbachCircleToolkit.QuantitativeLogDerivPartialFractionKit

/-!
# Examples for `QuantitativeLogDerivPartialFractionKit`

The statements below exercise the two public theorems of
`GoldbachCircleToolkit.QuantitativeLogDerivPartialFractionKit` and record the arithmetic facts
that pin its constant:

* the general form, with `79344` displayed as `2736 * 29`;
* the minimal case `B = 2`, where the hypothesis `2 ≤ B` is attained;
* the equality `4 * (22/25 + 83/100) / (22/25 - 83/100) ^ 2 * 29 = 79344`, which shows that the
  constant is the exact Borel-Carathéodory coefficient times the integer `29` and not a rounding
  of it;
* the inequality `Real.log 11 ≤ 28 * Real.log (12 / 11)`, the arithmetic content of the
  exponent `29`;
* the degeneration to the zero-free bound of `ZeroFreeLogDerivBoundKit` when `f` has no zeros in
  the closed disk of radius `22/25`, where the partial-fraction sum disappears;
* the `130200` form, which is the constant of the hand-written sources.

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib plus one repository module.
-/

noncomputable section

open Complex Metric Set Filter
open scoped BigOperators

namespace GoldbachCircleToolkitExamples.QuantitativeLogDerivPartialFraction

open GoldbachCircleToolkit.AnalyticDiskDivisor

/-- The general statement, with the constant `79344` factored as `2736 * 29`. -/
theorem partial_fraction_unit_quantitative_factorised {f : ℂ → ℂ} {B : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf0 : f 0 = 1)
    (hB : 2 ≤ B)
    (hfB : ∀ w ∈ Metric.sphere (0 : ℂ) (24 / 25), ‖f w‖ ≤ B) :
    ∃ Z : Finset ℂ,
      (↑Z : Set ℂ) = {ρ ∈ Metric.closedBall (0 : ℂ) (22 / 25) | f ρ = 0} ∧
      ((∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤ Real.log B / Real.log (12 / 11)) ∧
      ∀ z : ℂ, ‖z‖ ≤ 83 / 100 → f z ≠ 0 →
        ‖logDeriv f z - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖
          ≤ (2736 * 29) * Real.log B := by
  obtain ⟨Z, hZset, hmass, hrem⟩ :=
    logDeriv_partial_fraction_unit_quantitative hf hf0 hB hfB
  refine ⟨Z, hZset, hmass, fun z hz hfz => ?_⟩
  have h := hrem z hz hfz
  rwa [show (79344 : ℝ) = 2736 * 29 by norm_num] at h

/-- The minimal case `B = 2`: the hypothesis `2 ≤ B` is attained, and the bound reads
`79344 * Real.log 2`. -/
theorem partial_fraction_unit_quantitative_two {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf0 : f 0 = 1)
    (hfB : ∀ w ∈ Metric.sphere (0 : ℂ) (24 / 25), ‖f w‖ ≤ 2) :
    ∃ Z : Finset ℂ,
      (↑Z : Set ℂ) = {ρ ∈ Metric.closedBall (0 : ℂ) (22 / 25) | f ρ = 0} ∧
      ((∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤ Real.log 2 / Real.log (12 / 11)) ∧
      ∀ z : ℂ, ‖z‖ ≤ 83 / 100 → f z ≠ 0 →
        ‖logDeriv f z - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖
          ≤ 79344 * Real.log 2 :=
  logDeriv_partial_fraction_unit_quantitative hf hf0 (by norm_num) hfB

/-- The constant is attained, not rounded: the Borel-Carathéodory factor at the radii `22/25` and
`83/100` times the integer `29` is exactly `79344`. -/
theorem constant_attained :
    (4 * (22 / 25 + 83 / 100) / (22 / 25 - 83 / 100) ^ 2) * 29 = (79344 : ℝ) := by
  norm_num

/-- The arithmetic content of the exponent `29`: `Real.log 11 ≤ 28 * Real.log (12 / 11)`, which is
`11 ^ 29 ≤ 12 ^ 28` after exponentiating. -/
theorem log_eleven_le_twenty_eight :
    Real.log 11 ≤ 28 * Real.log (12 / 11 : ℝ) := by
  have h : (11 : ℝ) ≤ (12 / 11 : ℝ) ^ 28 := by norm_num
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 11) h
  rwa [Real.log_pow] at hlog

/-- Degeneration to the zero-free bound of `ZeroFreeLogDerivBoundKit`: if `f` has no zero in the
closed disk of radius `22/25`, the zero set is empty, the partial-fraction sum vanishes, and the
conclusion is exactly the zero-free bound `‖logDeriv f z‖ ≤ 79344 * Real.log B`. -/
theorem zeroFree_bound_of_no_zeros {f : ℂ → ℂ} {B : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf0 : f 0 = 1)
    (hB : 2 ≤ B)
    (hfB : ∀ w ∈ Metric.sphere (0 : ℂ) (24 / 25), ‖f w‖ ≤ B)
    (hno : ∀ w ∈ Metric.closedBall (0 : ℂ) (22 / 25), f w ≠ 0) :
    ∀ z : ℂ, ‖z‖ ≤ 83 / 100 → ‖logDeriv f z‖ ≤ 79344 * Real.log B := by
  obtain ⟨Z, hZset, -, hrem⟩ :=
    logDeriv_partial_fraction_unit_quantitative hf hf0 hB hfB
  have hZempty : Z = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ρ hρ
    have hmem : ρ ∈ (Z : Set ℂ) := by simpa using hρ
    rw [hZset] at hmem
    exact hno ρ hmem.1 hmem.2
  intro z hz
  have hfz : f z ≠ 0 := by
    refine hno z ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have h := hrem z hz hfz
  simpa [hZempty] using h

/-- The `130200` form: the statement with the constant of the hand-written sources, obtained from
the `79344` form by monotonicity of multiplication by the non-negative number `Real.log B`. -/
theorem upstream_constant_130200 {f : ℂ → ℂ} {B : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf0 : f 0 = 1)
    (hB : 2 ≤ B)
    (hfB : ∀ w ∈ Metric.sphere (0 : ℂ) (24 / 25), ‖f w‖ ≤ B) :
    ∃ Z : Finset ℂ,
      (↑Z : Set ℂ) = {ρ ∈ Metric.closedBall (0 : ℂ) (22 / 25) | f ρ = 0} ∧
      ((∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤ Real.log B / Real.log (12 / 11)) ∧
      ∀ z : ℂ, ‖z‖ ≤ 83 / 100 → f z ≠ 0 →
        ‖logDeriv f z - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖
          ≤ 130200 * Real.log B :=
  logDeriv_partial_fraction_unit hf hf0 hB hfB

end GoldbachCircleToolkitExamples.QuantitativeLogDerivPartialFraction
