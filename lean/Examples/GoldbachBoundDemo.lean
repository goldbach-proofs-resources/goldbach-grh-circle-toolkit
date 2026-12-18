import GoldbachCircleToolkit.GoldbachBound

/-!
# Examples for the explicit Goldbach counting bound

Concrete numbers: the odd prime product up to `10` is `105`, the pair count for
the modulus `1` is trivial, and the pointwise fibre count modulo a prime is at
most `p - 1`.
-/

open Finset
open GoldbachCircleToolkit.SelbergSieve
open GoldbachCircleToolkit.PairSieve

namespace GoldbachCircleToolkit.GoldbachBound

/-- The product of the odd primes at most `10` is `3 * 5 * 7 = 105`. -/
theorem oddPrimesProdTenDemo : oddPrimesProd 10 = 105 := by
  decide

/-- Modulo `1` every residue class is reduced. -/
theorem pairCountOneDemo (b : ℕ) : pairCountZ 1 b = 1 :=
  pairCountZ_one b

/-- Modulo the prime `3` with `b = 1` there is exactly one admissible residue
class, namely `2`. -/
theorem pairCountThreeDemo : pairCountZ 3 1 = 1 := by
  simpa using pairCountZ_prime (by norm_num : Nat.Prime 3) 1

end GoldbachCircleToolkit.GoldbachBound
