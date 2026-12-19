/-
Worked numerical instances for `GoldbachCircleToolkit.PhasePerturbation`: one concrete
instance per public theorem of `PhasePerturbationBudgetKit`.  Every statement is a Lean
theorem checked by the kernel.
-/
import GoldbachCircleToolkit.PhasePerturbationBudgetKit

open GoldbachCircleToolkit.PhasePerturbation

namespace GoldbachCircleToolkitExamples

/-- At `0` the unit-speed phase takes the value `1`. -/
theorem phaseZeroDemo : phase (0 : ℝ) = 1 := by
  simp [phase]

/-- `sum_phase_error` at `s = {0}`, coefficients `2` and `1`, and phases `0` and `0`. -/
theorem sumPhaseErrorDemo :
    ‖((2 : ℂ) * phase (0 : ℝ)) - ((1 : ℂ) * phase (0 : ℝ))‖ ≤ 1 := by
  have h := sum_phase_error (α := ℕ) ({0} : Finset ℕ) (fun _ => (2 : ℂ)) (fun _ => (1 : ℂ))
    (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ))
  simp only [Finset.sum_singleton] at h
  norm_num at h ⊢
  exact h

/-- `weighted_phase_shift` at `s = {0}`, `a = 1`, `θ = 1/2`, `η = 0`, `ε = 1/2`, `M = 1`. -/
theorem weightedPhaseShiftDemo :
    ‖phase ((1 / 2 : ℝ)) - phase (0 : ℝ)‖ ≤ (1 / 2 : ℝ) := by
  have h := weighted_phase_shift (α := ℕ) ({0} : Finset ℕ) (fun _ => (1 : ℂ))
    (fun _ => ((1 / 2 : ℝ))) (fun _ => (0 : ℝ)) (1 / 2 : ℝ) (1 : ℝ)
    (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- `weighted_phase_taylor` at `s = {0}`, `a = 1`, `θ = 1`, `M = 1`. -/
theorem weightedPhaseTaylorDemo :
    ‖phase (1 : ℝ) - ∑ m ∈ Finset.range 10,
        (Complex.I * ((1 : ℝ) : ℂ))^m / (m.factorial : ℂ)‖ ≤ 8e-6 := by
  have h := weighted_phase_taylor (α := ℕ) ({0} : Finset ℕ) (fun _ => (1 : ℂ))
    (fun _ => (1 : ℝ)) (1 : ℝ) (by norm_num) (by norm_num)
  simpa using h

/-- `exp_tail_factorial` at `x = 1`, `n = 10`. -/
theorem expTailFactorialDemo :
    ‖Complex.exp (1 : ℂ) - ∑ m ∈ Finset.range 10, (1 : ℂ)^m / (m.factorial : ℂ)‖ ≤
      ((1 : ℝ) / ((10 : ℕ).factorial : ℝ)) * Real.exp (1 : ℝ) := by
  have h := exp_tail_factorial (1 : ℂ) 10
  simpa using h

/-- `tenth_degree_phase_budget` at `x = 1`. -/
theorem tenthDegreePhaseBudgetDemo :
    ‖phase (1 : ℝ) - ∑ m ∈ Finset.range 10,
        (Complex.I * ((1 : ℝ) : ℂ))^m / (m.factorial : ℂ)‖ ≤ 8e-6 := by
  exact tenth_degree_phase_budget (x := (1 : ℝ)) (by norm_num)

/-- `chirp_convolution` at `n = 4`, `j = 1`, `m = 2`. -/
theorem chirpConvolutionDemo :
    phase (Real.pi * (1 : ℝ)^2 / 4) *
        (phase (Real.pi * (2 : ℝ)^2 / 4) *
          phase (-Real.pi * ((1 : ℝ) - 2)^2 / 4)) =
      phase (2 * Real.pi * (1 : ℝ) * 2 / 4) := by
  exact chirp_convolution (4 : ℝ) (by norm_num) (1 : ℝ) (2 : ℝ)

/-- `chirp_even_period` at `k = 1`, `n = 2`. -/
theorem chirpEvenPeriodDemo :
    phase (Real.pi * ((1 + 2 : ℤ) : ℝ)^2 / (2 : ℝ)) =
      phase (Real.pi * (1 : ℝ)^2 / (2 : ℝ)) := by
  exact chirp_even_period (1 : ℤ) 2 (by norm_num) (by norm_num)

/-- `binned_phase_split` at `γ = 3`, `center = 1`, `u = 2`, `ω = 1`. -/
theorem binnedPhaseSplitDemo :
    phase ((3 : ℝ) * ((1 : ℝ) + 2)) =
      phase ((3 : ℝ) * 1) * (phase ((1 : ℝ) * 2) * phase (((3 : ℝ) - 1) * 2)) := by
  exact binned_phase_split (3 : ℝ) (1 : ℝ) (2 : ℝ) (1 : ℝ)

end GoldbachCircleToolkitExamples
