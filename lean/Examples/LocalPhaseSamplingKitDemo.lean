/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.LocalPhaseSamplingKit

namespace GoldbachCircleToolkit.LocalPhaseSampling
open PhasePerturbation (phase)
open Finset

/-- For a single angular frequency the rotated comparison is exact for
every displacement, even with repeated indices and arbitrary coefficients. -/
theorem constantFrequencyDemo {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a x h : ℝ) :
    (∑ k ∈ s, c k * phase (a * (x + h))) =
      phase (a * h) * (∑ k ∈ s, c k * phase (a * x)) := by
  have hb := step_difference s c (fun _ => a) a x h
  simp only [sub_self, zero_mul, zero_pow (by decide : 2 ≠ 0), sum_const_zero, mul_zero] at hb
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))))

end GoldbachCircleToolkit.LocalPhaseSampling
