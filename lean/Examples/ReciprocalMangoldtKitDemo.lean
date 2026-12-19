import GoldbachCircleToolkit.ReciprocalMangoldtKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.ReciprocalMangoldtKit
open Finset ArithmeticFunction
open scoped ArithmeticFunction

/-- The whole interval includes the prime power 4, the composite 6 and the upper endpoint 7. -/
theorem reciprocalMangoldtDemo :
    (∑ n ∈ Ioc 3 7, Λ n) = Real.log 70 := by
  have h : ∀ n ∈ Ioc (3 : ℕ) 7, 3 < n ∧ n ≤ 2 * 3 + 1 :=
    fun _ hn => mem_Ioc.mp hn
  rw [← log_den_lcm_mul_reciprocals (by decide : 0 < 3) (Ioc 3 7) h]
  have d : (∑ n ∈ Ioc (3 : ℕ) 7, (Nat.lcmUpto 3 : ℚ) / n).den = 70 := by
    have l : Nat.lcmUpto 3 = 6 := by
      rw [Nat.lcmUpto, show Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
      norm_num [Finset.lcm_insert]
      change Nat.lcm 2 3 = 6
      decide
    rw [l, show Ioc 3 7 = ({4, 5, 6, 7} : Finset ℕ) by decide]
    norm_num
  rw [d]
  norm_num

end GoldbachCircleToolkitExamples
