/-
Copyright (c) 2026 zhaojianqing93. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.BochnerFejerLocalRigidityKit

open GoldbachCircleToolkit.BochnerFejerLocalRigidity

namespace GoldbachCircleToolkitExamples

/-- Normalized quartic Fejér kernel satisfies `(H * distInt θ)^(-8)` off-diagonal decay. -/
theorem bochnerFejerDemo_quarticDecay {H : ℕ} (hH : 1 ≤ H) {θ : ℝ}
    (hθ : 0 < GoldbachCircleToolkit.distInt θ) :
    fejerNormQuarticKernel H θ ≤ ((H : ℝ) * GoldbachCircleToolkit.distInt θ) ^ (-8 : ℤ) :=
  fejerNormQuarticKernel_le_zpow_neg_eight hH hθ

/-- Bochner shift-maximization holds for any non-negative sequence and the quartic Fejér kernel. -/
theorem bochnerFejerDemo_shiftMax (H N : ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (α : ℝ) :
    (∫ θ : ℝ in (0 : ℝ)..1,
        ‖trigSumNat N f (θ - α)‖ ^ 2 *
          trigCosPoly (4 * (H : ℤ)) (fejerNormQuarticWeight H) θ) ≤
      ∫ θ : ℝ in (0 : ℝ)..1,
        ‖trigSumNat N f θ‖ ^ 2 *
          trigCosPoly (4 * (H : ℤ)) (fejerNormQuarticWeight H) θ :=
  bochner_shift_energy_le N hf (4 * (H : ℤ))
    (fejerNormQuarticWeight_nonneg H) (fejerNormQuarticWeight_even H) α

/-- Local window L² energy bound from an inner neighbourhood energy estimate. -/
theorem bochnerFejerDemo_windowEnergy {H : ℕ} (hH : 1 ≤ H) {Q : ℝ} (hQ : 2 ≤ Q)
    (N : ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {B_inner : ℝ}
    (hinner : (∫ θ : ℝ in (-1 / Q)..(1 / Q), ‖trigSumNat N f θ‖ ^ 2) ≤ B_inner)
    (α : ℝ) :
    (∫ θ : ℝ in (α - 1 / (2 * (H : ℝ)))..(α + 1 / (2 * (H : ℝ))), ‖trigSumNat N f θ‖ ^ 2) ≤
      (Real.pi ^ 8 / 256) *
        (B_inner + (1 / (256 * ((H : ℝ) / Q) ^ 8)) * (∑ n ∈ Finset.Ico 0 N, (f n) ^ 2)) :=
  bochner_autocorr_window_energy_le_of_inner_bound hH hQ N hf hinner α

end GoldbachCircleToolkitExamples
