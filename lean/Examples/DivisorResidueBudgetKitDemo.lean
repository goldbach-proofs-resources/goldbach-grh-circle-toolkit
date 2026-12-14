/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import GoldbachCircleToolkit.DivisorResidueBudgetKit

/-!
# Examples for DivisorResidueBudgetKit

Concrete instantiations of the `σ₁(q)/q` linear bound, `τ(q)/q` harmonic-square bound,
and prime-modulus residue-class divisor budget.
-/

open GoldbachCircleToolkit.DivisorResidueBudget

namespace GoldbachCircleToolkit.DivisorResidueBudgetDemo

/-- Concrete linear bound `∑_{q=1}^{10} σ₁(q) / q ≤ 20`. -/
theorem sigmaOneAverageTenDemo :
    (∑ q ∈ Finset.Icc (1 : ℕ) 10, (∑ d ∈ q.divisors, (d : ℝ)) / (q : ℝ)) ≤ 2 * (10 : ℝ) :=
  sigma_one_average_le_two_mul 10

/-- Prime-modulus double-sum budget for the Kluyver divisor–Möbius expansion at `Q = 4`,
prime modulus `s = 5`. -/
theorem kluyverPrimeModulusBudgetDemo (K a : ℕ) :
    (∑ q ∈ Finset.Icc 1 4,
      (∑ k ∈ (Finset.Icc 1 K).filter (fun k => k % 5 = a % 5),
        |∑ d ∈ q.divisors,
          (if d ∣ k then (d : ℝ) else 0) * (ArithmeticFunction.moebius (q / d) : ℝ)|) / (q : ℝ)) ≤
      ((K : ℝ) / (5 : ℝ)) * harmonicCutoff 4 ^ 2 + 2 * (4 : ℝ) := by
  refine summed_residue_budget_prime_modulus 4 5 K a
    (fun q k => ∑ d ∈ q.divisors,
      (if d ∣ k then (d : ℝ) else 0) * (ArithmeticFunction.moebius (q / d) : ℝ))
    (by decide) (by omega) ?_
  intro q _ k _
  exact abs_divisor_moebius_sum_le q k

end GoldbachCircleToolkit.DivisorResidueBudgetDemo
