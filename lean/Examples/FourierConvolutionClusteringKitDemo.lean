/-
Copyright (c) 2026 Rongjun-ANU. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.FourierConvolutionClusteringKit

open GoldbachCircleToolkit.FourierConvolutionClustering

namespace GoldbachCircleToolkitExamples

/-- Support length 4096 with seven consecutive convolution coefficients at most -256. -/
theorem fourierConvolutionClusteringDemo :
    ∃ u W : ℕ → ℝ,
      (∀ n, |u n| ≤ 1 ∧ 0 ≤ W n ∧ W n ≤ 1) ∧
      (∀ n ≥ 4096, u n = 0 ∧ W n = 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → Complex.normSq (polynomial 4096 u z) ≤ 262144) ∧
      (∀ s : ℕ, s ≤ 6 → linearConvolution (4095 + s) u W ≤ -256) := by
  obtain ⟨u, W, hbounded, hsupp, hfourier, hconv⟩ :=
    clustering_example_unit_constant 6 (by decide)
  refine ⟨u, W, hbounded, ?_, ?_, ?_⟩
  · intro n hn
    apply hsupp n
    norm_num
    exact hn
  · intro z hz
    have hf := hfourier z hz
    norm_num at hf
    exact hf
  · intro s hs
    have hsmall : 10 * s ≤ (2 : ℕ) ^ 6 := by
      norm_num
      omega
    have h := hconv s hsmall
    norm_num at h
    exact h

end GoldbachCircleToolkitExamples
