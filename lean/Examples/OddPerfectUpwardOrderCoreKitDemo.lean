import GoldbachCircleToolkit.OddPerfectUpwardOrderCoreKit

/-!
End-to-end demo for `OddPerfectUpwardOrderCoreKit`: exercises the unconditional finite 30-row
exclusion certificate `LocalBalance.exclude_witnesses`, the unconditional S={3,5} packing finite
bound `UpwardOrder.MD.bound_three_five`, and the `EffectiveAbc`-conditional order-3 deep-drop
barrier `UpwardOrder.Abc.deep_prime_drop`.
-/

namespace GoldbachCircleToolkitExamples.OddPerfectUpwardOrderCore

open GoldbachCircleToolkit.OddPerfectUpwardOrder

/-- No perfect number can satisfy the 30 explicit witness prime-power length conditions. -/
theorem oddPerfectExcludeWitnessesDemo {n : ℕ} (hn : n.Perfect)
    (hs : ∀ p ∈ LocalBalance.witnesses,
      p ∈ n.primeFactors ∧ LocalBalance.len p ∣ n.factorization p + 1) : False :=
  LocalBalance.exclude_witnesses hn hs

/-- End-to-end interface check for the S={3,5} unconditional packing finite bound. -/
theorem oddPerfectBoundThreeFiveDemo {n : ℕ} (D : ℕ) (hodd : Odd n) (hn : n.Perfect) :
    ∃ V f, UpwardOrder.MD.Packing n V f ∧
      (UpwardOrder.MD.marks n D V f).card = UpwardOrder.MD.maxMarks n D ∧
      (UpwardOrder.MD.maxMarks n D : ℝ) ≤
        UpwardOrder.MD.tiny 225 + 3 + 3 * (UpwardOrder.MD.largeRows n {3, 5} V f).card +
          340 * UpwardOrder.MD.drops n {3, 5} V f :=
  UpwardOrder.MD.bound_three_five D hodd hn

/-- Concrete verification of `LocalBalance.forced_abundant`. -/
theorem oddPerfectForcedAbundantDemo :
    2 * LocalBalance.forced.prod < ArithmeticFunction.sigma 1 LocalBalance.forced.prod :=
  LocalBalance.forced_abundant

/-- Interface check for the `EffectiveAbc`-conditional order-3 deep-drop barrier. -/
theorem oddPerfectDeepPrimeDropDemo (abc : UpwardOrder.Abc.EffectiveAbc) (B K : ℕ) :
    ∃ y : ℕ, y.Prime ∧ B < y ∧
      ∀ N : ℕ, ∃ x : ℕ, x.Prime ∧ N < x ∧ y ^ (K + 2) < x ∧ UpwardOrder.deg x y = 3 ∧
        y ∣ UpwardOrder.MD.cubic x ∧ UpwardOrder.MD.heavy {3, 5} x y ∧
        499 * UpwardOrder.MD.L x < 1000 * UpwardOrder.MD.L (UpwardOrder.MD.residual {3, 5} x y) :=
  UpwardOrder.Abc.deep_prime_drop abc (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide) B K

end GoldbachCircleToolkitExamples.OddPerfectUpwardOrderCore
