/-
Copyright (c) 2026 the goldbach-proofs-resources contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked examples for `GoldbachCircleToolkit.SelbergApp`.
-/
import GoldbachCircleToolkit.SelbergApp

/-!
# Examples for the Lambda squared sieve instance

Concrete numbers: the Chebyshev-type bound at `N = 100`, the exact prime count
`pi(100) = 25`, and the Euler product form of `1/G` for `M = 15`.
-/

open Finset

namespace GoldbachCircleToolkit.SelbergApp

/-- `15 = 3 * 5` is squarefree. -/
theorem selbergFifteenSquarefreeDemo : Squarefree 15 := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hd
  have hx2 : 2 ≤ x := hx.two_le
  have hle : x ≤ 3 := by
    have h : x * x ≤ 15 := Nat.le_of_dvd (by norm_num) hd
    nlinarith
  interval_cases x <;> norm_num at hd

/-- The Chebyshev-type bound at `N = 100`: at most `18.1 + 20` primes. -/
theorem selbergChebyshevBoundHundredDemo :
    ((Nat.primesLE 100).card : ℝ) ≤ 8 / 35 * ((100 : ℝ) + 1) + 20 :=
  card_primesLE_le_chebyshev 100

/-- The classic exact value `pi(100) = 25`, recovered by evaluation. -/
theorem selbergPrimeCountHundredDemo : (Nat.primesLE 100).card = 25 := by
  decide

/-- For `M = 15` the diagonalised main term satisfies `1/G = (1 - 1/3)(1 - 1/5)`. -/
theorem selbergInverseGModFifteenDemo :
    (1 : ℝ) / (∑ l ∈ (15 : ℕ).divisors,
        (ArithmeticFunction.moebius l : ℝ) ^ 2 / (Nat.totient l : ℝ))
      = ∏ p ∈ (15 : ℕ).primeFactors, (1 - ((p : ℝ))⁻¹) :=
  inv_G_eq_prod (M := 15) selbergFifteenSquarefreeDemo (by norm_num) rfl

end GoldbachCircleToolkit.SelbergApp
