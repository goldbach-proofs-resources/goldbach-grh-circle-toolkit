import GoldbachCircleToolkit.AbundancyKit

/-!
End-to-end demo for `AbundancyKit`: the bridge to Mathlib's `Nat.abundancyIndex`, the
abundancy-index characterisations of perfect / abundant / deficient numbers on concrete
examples, multiplicativity on a coprime pair, the prime-power closed form, and the
divisibility monotonicity.

The concrete divisor sums are discharged with `decide` (kernel evaluation on `Finset.sum`
over `Nat.divisors`); the rational arithmetic on top is discharged with `norm_num`, because
kernel reduction of the normalised `ℚ` operations is not `decide`-friendly.
-/

namespace GoldbachCircleToolkitExamples.Abundancy

open GoldbachCircleToolkit.AbundancyKit

/-- `σ(12) = 1 + 2 + 3 + 4 + 6 + 12 = 28`. -/
theorem sumDivisorsTwelve : GoldbachCircleToolkit.SigmaKit.sumDivisors 12 = 28 := by
  decide

/-- `σ(6) = 1 + 2 + 3 + 6 = 12`. -/
theorem sumDivisorsSix : GoldbachCircleToolkit.SigmaKit.sumDivisors 6 = 12 := by
  decide

/-- `σ(2) = 1 + 2 = 3`. -/
theorem sumDivisorsTwo : GoldbachCircleToolkit.SigmaKit.sumDivisors 2 = 3 := by
  decide

/-- The bridge to Mathlib: the kit's `abundancy` is exactly `Nat.abundancyIndex`. -/
theorem abundancyIndexBridgeDemo (n : ℕ) : abundancy n = n.abundancyIndex :=
  abundancy_eq_abundancyIndex n

/-- `abundancy 12 = σ(12)/12 = 28/12 = 7/3`. -/
theorem abundancyTwelveDemo : abundancy 12 = 7 / 3 := by
  rw [abundancy, sumDivisorsTwelve]
  norm_num

/-- `6` is perfect, detected through its abundancy index being `2`. -/
theorem perfectSixDemo : Nat.Perfect 6 := by
  rw [perfect_iff_abundancy_eq_two (by decide : 0 < 6), abundancy, sumDivisorsSix]
  norm_num

/-- Twelve is abundant, via the strict inequality form of the abundancy index. -/
theorem abundantTwelveDemo : Nat.Abundant 12 := by
  rw [abundant_iff_two_lt_abundancy, abundancy, sumDivisorsTwelve]
  norm_num

/-- Two is deficient, via the strict inequality form of the abundancy index. -/
theorem deficientTwoDemo : Nat.Deficient 2 := by
  rw [deficient_iff_abundancy_lt_two (by decide : 0 < 2), abundancy, sumDivisorsTwo]
  norm_num

/-- Multiplicativity of the abundancy index on the coprime pair `(2, 3)`. -/
theorem coprimeMulDemo : abundancy (2 * 3) = abundancy 2 * abundancy 3 :=
  abundancy_mul_coprime (m := 2) (n := 3) (by decide) (by decide) (by decide)

/-- The prime-power closed form at `2^3 = 8`, where `σ(8) = 1 + 2 + 4 + 8 = 15`. -/
theorem primePowTwoDemo : abundancy (2 ^ 3) = 15 / 8 := by
  rw [abundancy_prime_pow (by decide : Nat.Prime 2) 3]
  norm_num

/-- The prime-power closed form at `3^2 = 9`, where `σ(9) = 1 + 3 + 9 = 13`. -/
theorem primePowThreeDemo : abundancy (3 ^ 2) = 13 / 9 := by
  rw [abundancy_prime_pow (by decide : Nat.Prime 3) 2]
  norm_num

/-- Divisibility monotonicity: `2 ∣ 6`, hence `abundancy 2 ≤ abundancy 6`. -/
theorem dvdMonotoneDemo : abundancy 2 ≤ abundancy 6 :=
  abundancy_le_of_dvd (m := 2) (n := 6) (by decide) (by decide)

/-- Multiplication by a nonzero factor does not decrease the abundancy index: `6 = 3 * 2`. -/
theorem mulLeftMonotoneDemo : abundancy 2 ≤ abundancy (3 * 2) :=
  abundancy_le_mul_left (m := 3) (n := 2) (by decide) (by decide)

/-- Positivity of the abundancy index at a positive argument: `abundancy 12 > 0`. -/
theorem positivityDemo : 0 < abundancy 12 :=
  abundancy_pos (by decide : 0 < 12)

end GoldbachCircleToolkitExamples.Abundancy
