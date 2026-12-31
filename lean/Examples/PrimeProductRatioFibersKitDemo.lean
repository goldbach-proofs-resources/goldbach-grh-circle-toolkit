import GoldbachCircleToolkit.PrimeProductRatioFibersKit

open Finset GoldbachCircleToolkit.PrimeProductRatioFibers
open scoped Classical

namespace GoldbachCircleToolkit.Examples.PrimeProductRatioFibersDemo

/-- The same integer cap gives different divisor counts in different bands. -/
theorem three_thresholds (S : Finset (Fin 3 → ℕ))
    (hS : ∀ f ∈ S, ∀ i, (f i).Prime ∧ (![2, 3, 5] : Fin 3 → ℝ) i ≤ (f i : ℝ)) :
    (S.filter (fun f : Fin 3 → ℕ => ratioBand 1 1 30 (∏ i, f i))).card ≤ 240 := by
  classical
  have h := card_ratioBand_le S 30 1 1 (![2, 3, 5] : Fin 3 → ℝ) (![5, 4, 3] : Fin 3 → ℕ)
    (by decide) (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num) hS
  simpa [Fin.prod_univ_three] using h

end GoldbachCircleToolkit.Examples.PrimeProductRatioFibersDemo
