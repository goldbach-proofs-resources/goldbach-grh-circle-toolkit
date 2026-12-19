/- Copyright (c) 2026 hoot22. Released under Apache-2.0; see LICENSE. -/
import GoldbachCircleToolkit.SquareChainPrimeKit

namespace GoldbachCircleToolkitExamples
open GoldbachCircleToolkit.SquareChainPrime

/-- Ordinary application to a transform prime using only a base and chain length. -/
theorem transformPrimeSquareChainDemo : Nat.Prime 998244353 := by
  apply primeBySquares 15311432 22 (by decide) (by decide) (by decide +kernel)
  decide +kernel

/-- The sharp size bound includes 13 at depth one: 5 squared is minus one. -/
theorem shortSquareChainDemo : Nat.Prime 13 := by
  exact primeBySquares 5 1 (by decide) (by decide) (by decide) (by decide +kernel)

/-- At equality the chain still succeeds for 25, but the number is composite. -/
theorem strictSquareChainDemo :
    25 = (2 ^ (1 + 1) + 1) ^ 2 ∧ squares 25 7 1 + 1 = 25 ∧ ¬ Nat.Prime 25 := by
  decide +kernel

end GoldbachCircleToolkitExamples
