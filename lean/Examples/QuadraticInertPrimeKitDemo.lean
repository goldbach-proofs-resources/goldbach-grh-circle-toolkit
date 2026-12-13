/-
Copyright (c) 2026 TsumiKazu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Worked examples for `QuadraticInertPrimeKit`

Each theorem below is a one-call application of
`GoldbachCircleToolkit.QuadraticInertPrime.prime_intCast_of_not_isSquare` to a concrete
quadratic order, plus one negative control showing that the inertness hypothesis is sharp.

The four cases cover: an imaginary order (`b = 1`), another imaginary order with a different
discriminant, a real order (`b = 0`, `a > 0`) which is *not* an integral domain in the naive
sense, and the split case where the hypothesis genuinely fails.
-/

import GoldbachCircleToolkit.QuadraticInertPrimeKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit

/-- `Z[(1+sqrt(-7))/2]` (`a = -2`, `b = 1`): `3` is inert, hence a prime element. -/
theorem quadraticInertPrimeQneg7Demo :
    Prime ((3 : ℤ) : QuadraticAlgebra ℤ (-2) 1) :=
  @QuadraticInertPrime.prime_intCast_of_not_isSquare (-2) 1 3 ⟨by norm_num⟩ (by norm_num)
    (by decide)

/-- `Z[(1+sqrt(-11))/2]` (`a = -3`, `b = 1`): `7` is inert, hence a prime element. -/
theorem quadraticInertPrimeQneg11Demo :
    Prime ((7 : ℤ) : QuadraticAlgebra ℤ (-3) 1) :=
  @QuadraticInertPrime.prime_intCast_of_not_isSquare (-3) 1 7 ⟨by norm_num⟩ (by norm_num)
    (by decide)

/-- `Z[sqrt(2)]` (`a = 2`, `b = 0`): `discr = 8`, which is not a square modulo `3`, so `3` is a
prime element of this real order as well. -/
theorem quadraticInertPrimeRealDemo :
    Prime ((3 : ℤ) : QuadraticAlgebra ℤ 2 0) :=
  @QuadraticInertPrime.prime_intCast_of_not_isSquare 2 0 3 ⟨by norm_num⟩ (by norm_num)
    (by decide)

/-- **Negative control.**  In `Z[(1+sqrt(-11))/2]` the prime `5` *splits*: `discr = -11 ≡ 4 = 2^2`
modulo `5`, so the inertness hypothesis of the criterion fails and the lemma cannot be applied.
Here we record the failure of the hypothesis explicitly. -/
theorem quadraticInertPrimeSplitControl :
    IsSquare (((QuadraticAlgebra.discr (-3) 1 : ℤ)) : ZMod 5) := by
  refine ⟨2, ?_⟩
  decide

end GoldbachCircleToolkitExamples
