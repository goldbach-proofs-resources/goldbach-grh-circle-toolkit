/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 dhw1225.

Original Lean development by dhw1225 with OpenAI GPT-6 in Codex.
-/
import GoldbachCircleToolkit.TriangularSamplingKit

namespace GoldbachCircleToolkit.TriangularSamplingDemo

open Finset TriangularSampling
open scoped Classical BigOperators

/-- A target with at least half the first-trial mass must contain many points.
In one fixed direction, the two trials hit it with probability at least 257/512. -/
theorem largeTargetDemo (n : ℕ) (A : Finset GridPoint)
    (h : 1 / 2 ≤ ∑ p ∈ triangle n ∩ A, firstWeight n p) :
    ((n : ℝ) + 1)^2 ≤ 8 * ((triangle n ∩ A).card : ℝ) ∧
      ∃ i, 257 / 512 ≤ directional n (fun p => if p ∈ A then 1 else 0) i := by
  let f (p : GridPoint) : ℝ := if p ∈ A then 1 else 0
  have hf (p : GridPoint) (_ : p ∈ triangle n) : f p ∈ Set.Icc (0 : ℝ) 1 := by
    unfold f
    split <;> simp
  have hm : 1 / 2 ≤ firstMean n f := by
    unfold f
    rw [firstMean_indicator]
    exact h
  constructor
  · have he : (∑ p ∈ triangle n, f p) = ((triangle n ∩ A).card : ℝ) := by
      simp only [f, ← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one]
    have hb := mean_sq_le hf
    rw [he] at hb
    linarith only [hb, mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hm 2) (sq_nonneg ((n : ℝ) + 1))]
  · obtain ⟨i, hi⟩ := exists_direction hf
    refine ⟨i, le_trans ?_ hi⟩
    linarith only [hm, mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg (firstMean n f - 3/4))]

end GoldbachCircleToolkit.TriangularSamplingDemo
