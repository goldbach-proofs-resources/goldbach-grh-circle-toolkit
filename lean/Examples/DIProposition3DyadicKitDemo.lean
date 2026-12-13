import GoldbachCircleToolkit.DIProposition3DyadicKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit
open GoldbachCircleToolkit.DIProposition3Dyadic
open scoped BigOperators

/-- Worked example for `dyadicIndices_mem`: membership in the dyadic index set
gives the defining inequalities `N < n` and `n ≤ 2N`. -/
theorem dyadicIndices_mem_demo {N : ℝ} {n : ℕ}
    (hn : n ∈ DIHybridLargeSieve.dyadicIndices N) :
    N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N :=
  dyadicIndices_mem hn

/-- Worked example for `dyadicIndices_sub_le_floor`: two elements of the dyadic
index set, taken in increasing order, differ by at most `Nat.floor N`. -/
theorem dyadicIndices_sub_le_floor_demo {N : ℝ} {x y : ℕ}
    (hx : x ∈ DIHybridLargeSieve.dyadicIndices N)
    (hy : y ∈ DIHybridLargeSieve.dyadicIndices N) (hxy : x < y) :
    y - x ≤ Nat.floor N :=
  dyadicIndices_sub_le_floor hx hy hxy

/-- Worked example for `dyadic_row_sum_le`: the row-sum intermediate on the
dyadic block, with the explicit constant
`2 · c.divisors.card · (1 + log ⌊N⌋)` and the coefficient energy on the right. -/
theorem dyadic_row_sum_le_demo (N : ℝ) (b : ℕ → ℂ) (c : ℕ) (hc : 1 ≤ c) :
    ∑ m₁ ∈ DIHybridLargeSieve.dyadicIndices N,
        ∑ m₂ ∈ (DIHybridLargeSieve.dyadicIndices N).erase m₁,
          ‖b m₁‖ * ‖b m₂‖ *
            ((Nat.gcd ((m₁ - m₂) + (m₂ - m₁)) c : ℝ) /
              (((m₁ - m₂) + (m₂ - m₁) : ℕ) : ℝ)) ≤
      2 * ((c.divisors.card : ℝ) * (1 + Real.log ((Nat.floor N : ℕ) : ℝ))) *
        DIProposition3.proposition3CoefficientEnergy N b :=
  dyadic_row_sum_le N b c hc

end GoldbachCircleToolkitExamples
