import GoldbachCircleToolkit.ReflectedPrefixBudgetBridge

open scoped BigOperators
open GoldbachCircleToolkit.ReflectedPrefixBudgetBridge

namespace GoldbachCircleToolkitExamples

/-- The bridge lemma carries over to the prime-layer mass scale: a reflected prefix bound
in the mass scale of the same even integer keeps every admissible unweighted Möbius window at d = t = 1
inside that budget.  This is the interface a statement measured against the singular
series would use. -/
theorem muChannelInsideMassBudgetDemo (c : ℝ)
    (hBpos : ∀ N : ℕ, 0 ≤ massBudget c N)
    (hpref : ∀ N : ℕ, 4 ≤ N → Even N →
      ∀ y q r : ℕ, y ≤ N → 0 < q → (q : ℝ) ≤ Real.log ((N : ℝ)+2) → r < q →
        |∑ p ∈ (Finset.range N).filter Nat.Prime |>.filter
              (fun p => p ≤ y ∧ Nat.mod p q = r), (ArithmeticFunction.moebius (N - p) : ℝ)|
          ≤ massBudget c N / 2) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      ∀ (l u q r : ℕ), l ≤ u → u ≤ N → 0 < q → (q : ℝ) ≤ Real.log ((N : ℝ) + 2) → r < q →
        |∑ p ∈ ((Finset.range N).filter Nat.Prime).filter
              (fun p => l ≤ p ∧ p ≤ u ∧ Nat.mod p q = r),
            (ArithmeticFunction.moebius (N - p) : ℝ)| ≤ massBudget c N := by
  exact mu_channel_inside_mass_budget c hBpos hpref

end GoldbachCircleToolkitExamples
