import GoldbachCircleToolkit.ExplicitChebyshevMertensKit

open GoldbachCircleToolkit

/-- The separated prime-power bound is available directly in Mathlib's notation. -/
example {x : ℝ} (hx : 2 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ Real.log 4 * Real.sqrt x +
      Real.log 4 * (x ^ (1 / 3 : ℝ) + x ^ (1 / 4 : ℝ) +
        (Real.log x / Real.log 2) * x ^ (1 / 5 : ℝ)) := by
  rw [← chebPsiSum_eq_chebyshev, ← chebThetaSum_eq_chebyshev]
  exact (chebyshev_psi_sub_theta_le_min hx).trans (add_le_add_right (min_le_right _ _) _)
