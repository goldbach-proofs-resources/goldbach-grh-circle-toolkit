import GoldbachCircleToolkit.NormalPowerInterpolationKit

/-!
Power interpolation examples by allezgavin with OpenAI Codex, Apache-2.0.
-/

namespace GoldbachCircleToolkit.NormalPowerInterpolationKit

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] {T : E →L[𝕜] E}

/-- An orbit that reaches zero must do so at the first step. -/
theorem zeroOrbitDemo (hT : IsStarNormal T) (x : E) {n : ℕ} (hn : 0 < n)
    (he : (T ^ n) x = 0) : T x = 0 := by
  have h := norm_pow_interpolation hT x (m := 1) hn
  rw [he, norm_zero, pow_one, pow_one, mul_zero] at h
  exact norm_eq_zero.mp (le_antisymm (le_of_not_gt fun hp => h.not_gt (pow_pos hp n))
    (norm_nonneg _))

/-- Bound an intermediate power averaged over a finite family with one common
scale. This uses just two endpoint sums even if the larger term varies with x. -/
theorem sumOrbitDemo (hT : IsStarNormal T) {ι : Type*} (s : Finset ι) (f : ι → E)
    {m n : ℕ} (hm : m ≤ n) {R : ℝ} (hR : 0 < R) :
    (∑ i ∈ s, ‖(T ^ m) (f i)‖) ≤
      (∑ i ∈ s, ‖f i‖) * R ^ m + (∑ i ∈ s, ‖(T ^ n) (f i)‖) / R ^ (n - m) := by
  rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => (norm_pow_le_max hT (f i) hm hR).trans ?_
  exact max_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_left (by positivity))

end GoldbachCircleToolkit.NormalPowerInterpolationKit
