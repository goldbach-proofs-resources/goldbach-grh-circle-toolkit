import GoldbachCircleToolkit.RowCutoffBudgetKit

namespace GoldbachCircleToolkit.Examples.RowCutoffBudget
open GoldbachCircleToolkit.RowCutoffBudget

/-- Rounding respects the complete cost, including its row factor. -/
theorem finite_numeric_budget : cutoff 60 2 3 1 108 = 10 := by
  norm_num [cutoff]

/-- The square-root endpoint keeps the explicit logarithmic loss in its row range. -/
theorem square_root_critical_range (N R lambda H A : ℝ)
    (hN : 0 < N) (hR : 0 < R) (hlambda : 0 < lambda) (hH : 0 < H)
    (hratio : (A * N ^ (11 / 20 : ℝ)) * lambda ≤ 6 * N)
    (hrow : R ≤ A * N ^ (1 / 20 : ℝ) / (6 * H ^ 108)) :
    ⌊N ^ (1 / 2 : ℝ)⌋₊ ≤ cutoff N R lambda H 108 := by
  apply critical_power_coverage N R lambda H A 6 (11 / 20) (1 / 2) 108
    hN hR hlambda hH (by norm_num) hratio
  simpa only [show (11 / 20 : ℝ) - 1 / 2 = 1 / 20 by norm_num] using hrow

/-- An input loss of 56 and a target loss of 52 require a cutoff loss of 108. -/
theorem moment_budget (N R lambda H mass : ℝ)
    (hN : 0 ≤ N) (hR : 0 < R) (hlambda : 0 < lambda) (hH : 0 < H)
    (hmass : mass ≤ 9 * (cutoff N R lambda H 108 : ℝ) * N * lambda * H ^ 56) :
    mass * R * H ^ 52 ≤ 9 * N ^ 2 := by
  exact mass_scaled_le N R lambda H 9 mass 56 52 hN hR hlambda hH (by norm_num) hmass

end GoldbachCircleToolkit.Examples.RowCutoffBudget
