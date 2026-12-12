/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import GoldbachCircleToolkit.OneSidedAbelKit

namespace GoldbachCircleToolkitExamples.OneSidedAbel

open Finset GoldbachCircleToolkit.OneSidedAbel

/-- Subtract a comparison sequence before applying the harmonic estimate. -/
theorem harmonicComparisonDemo (a b : ℕ → ℝ) {m n : ℕ} (h : m < n)
    (le : ∀ t ∈ Ioc m n, ∑ i ∈ Ioc m t, a i ≤ ∑ i ∈ Ioc m t, b i) :
    ∑ i ∈ Ioc m n, (i : ℝ)⁻¹ * a i ≤ ∑ i ∈ Ioc m n, (i : ℝ)⁻¹ * b i := by
  have hdiff : ∀ t ∈ Ioc m n, ∑ i ∈ Ioc m t, (a i - b i) ≤ 0 := by
    intro t ht
    rw [sum_sub_distrib]
    exact sub_nonpos.mpr (le t ht)
  simpa only [mul_sub, sum_sub_distrib, mul_zero, sub_nonpos] using harmonic_tail_le h hdiff

end GoldbachCircleToolkitExamples.OneSidedAbel
