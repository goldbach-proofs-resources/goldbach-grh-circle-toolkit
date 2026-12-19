import GoldbachCircleToolkit.PrimeReciprocalBoundsKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit

/-- The dyadic block `(4, 8]` carries prime reciprocal mass at most `2 log 4 / (2 log 2)`. -/
theorem primeReciprocalBlockDemo :
    ∑ p ∈ (Finset.Ioc ((2 : ℕ) ^ 2) ((2 : ℕ) ^ 3)).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)
      ≤ (2 * Real.log 4) / ((2 : ℝ) * Real.log 2) :=
  PrimeReciprocalBounds.block_le (by norm_num)

/-- The block bound in indicator-weight form at `n = 1`. -/
theorem primeReciprocalBlockWeightDemo :
    ∑ p ∈ Finset.Ioc ((2 : ℕ) ^ 1) ((2 : ℕ) ^ 2), PrimeReciprocalBounds.primeWeight p
      ≤ (2 * Real.log 4) / ((1 : ℝ) * Real.log 2) :=
  PrimeReciprocalBounds.block_weight_le (by norm_num)

/-- The truncated prime reciprocal sum up to `10` is at most `1 + log 11`. -/
theorem primeReciprocalLogDemo :
    PrimeReciprocalBounds.primeRecipUpTo 10 ≤ 1 + Real.log ((10 : ℝ) + 1) :=
  PrimeReciprocalBounds.primeRecipUpTo_le_log_add_one 10

end GoldbachCircleToolkitExamples
