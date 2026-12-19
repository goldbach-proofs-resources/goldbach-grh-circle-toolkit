import GoldbachCircleToolkit.DIProposition3RowSumEpsilonKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit
open GoldbachCircleToolkit.DIProposition3RowSumEpsilon
open scoped BigOperators

/-- Worked example for `one_add_log_floor_le_rpow`: the logarithmic factor of
the row-sum constant is bounded by `(1 + 1/δ) · N^δ` for `1 ≤ N` and `δ > 0`. -/
theorem one_add_log_floor_le_rpow_demo {N δ : ℝ} (hN : 1 ≤ N) (hδ : 0 < δ) :
    1 + Real.log ((Nat.floor N : ℕ) : ℝ) ≤ (1 + 1 / δ) * N ^ δ :=
  one_add_log_floor_le_rpow hN hδ

/-- Worked example for `dyadic_row_sum_le_rpow`: the row-sum intermediate on the
dyadic block with the constant absorbed into `C · N^ε`, where `C > 0` depends
only on `ε`. -/
theorem dyadic_row_sum_le_rpow_demo {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℝ), 1 ≤ N → ∀ (b : ℕ → ℂ) (c : ℕ), 1 ≤ c → (c : ℝ) ≤ N →
        ∑ m₁ ∈ DIHybridLargeSieve.dyadicIndices N,
            ∑ m₂ ∈ (DIHybridLargeSieve.dyadicIndices N).erase m₁,
              ‖b m₁‖ * ‖b m₂‖ *
                ((Nat.gcd ((m₁ - m₂) + (m₂ - m₁)) c : ℝ) /
                  (((m₁ - m₂) + (m₂ - m₁) : ℕ) : ℝ)) ≤
          C * N ^ ε * DIProposition3.proposition3CoefficientEnergy N b :=
  dyadic_row_sum_le_rpow hε

end GoldbachCircleToolkitExamples
