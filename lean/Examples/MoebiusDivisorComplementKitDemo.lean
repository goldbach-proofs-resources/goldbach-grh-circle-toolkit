import GoldbachCircleToolkit.MoebiusDivisorComplementKit

namespace GoldbachCircleToolkit.MoebiusDivisorComplement.Examples
open Finset
open scoped Classical

-- A nonsquarefree input still has a nonzero radical parity factor.
theorem radical_twelve : radical 12 = 6 := by norm_num [radical, Nat.primeFactors]

theorem complex_tail_twelve (f : ℕ → ℂ) :
    (∑ d ∈ (12 : ℕ).divisors.filter (fun d => 4 < d),
      (ArithmeticFunction.moebius d : ℂ) * f d) =
      (ArithmeticFunction.moebius (radical 12) : ℂ) *
        ∑ k ∈ (radical 12).divisors.filter (fun k => k * 5 ≤ radical 12),
          (ArithmeticFunction.moebius k : ℂ) * f (radical 12 / k) := by
  exact sum_moebius_tail_complement 12 4 (by decide) f

end GoldbachCircleToolkit.MoebiusDivisorComplement.Examples
