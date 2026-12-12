/-
Copyright (c) 2026 TsumiKazu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Worked examples for `QuadraticNormPrimeKit`

Each theorem below is a one-call application of
`GoldbachCircleToolkit.QuadraticNormPrime.quadraticAlgebra_prime_of_norm_prime`
(and of its coordinate form `…_iff`) to a concrete quadratic order, covering the four shapes the
criterion is meant for: an imaginary order with `b = 1`, a real order with `b = 0` and `a > 0`, a
real order with `b = 0` and `a < 0` (the split case, where the ring is not a domain), and the
golden order `a = b = 1`.
-/

import GoldbachCircleToolkit.QuadraticNormPrimeKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit

/-- `ℤ[(1+√-7)/2]` (`a = -2`, `b = 1`): `1 + 2ω` has norm `11`. -/
theorem quadraticNormPrimeImaginaryDemo :
    Prime (⟨(1 : ℤ), (2 : ℤ)⟩ : QuadraticAlgebra ℤ (-2) 1) := by
  have h : QuadraticAlgebra.norm (⟨(1 : ℤ), (2 : ℤ)⟩ : QuadraticAlgebra ℤ (-2) 1) = (11 : ℤ) := by
    rw [QuadraticAlgebra.norm_def]
    norm_num
  exact @QuadraticNormPrime.quadraticAlgebra_prime_of_norm_prime (-2) 1 11 ⟨by norm_num⟩ _ h

/-- `ℤ[(1+√-11)/2]` (`a = -3`, `b = 1`): `1 + ω` has norm `5`, `2 + 3ω` has norm `37`. -/
theorem quadraticNormPrimeImaginaryOddDemo :
    Prime (⟨(1 : ℤ), (1 : ℤ)⟩ : QuadraticAlgebra ℤ (-3) 1) ∧
      Prime (⟨(2 : ℤ), (3 : ℤ)⟩ : QuadraticAlgebra ℤ (-3) 1) := by
  constructor
  · exact @QuadraticNormPrime.quadraticAlgebra_prime_of_norm_prime_iff (-3) 1 5 ⟨by norm_num⟩
      1 1 (by norm_num)
  · exact @QuadraticNormPrime.quadraticAlgebra_prime_of_norm_prime_iff (-3) 1 37 ⟨by norm_num⟩
      2 3 (by norm_num)

/-- `ℤ[√2]` (`a = 2`, `b = 0`): `3 + √2` has norm `7`. -/
theorem quadraticNormPrimeRealSqrtTwoDemo :
    Prime (⟨(3 : ℤ), (1 : ℤ)⟩ : QuadraticAlgebra ℤ 2 0) := by
  exact @QuadraticNormPrime.quadraticAlgebra_prime_of_norm_prime_iff 2 0 7 ⟨by norm_num⟩
    3 1 (by norm_num)

/-- `ℤ[√3]` (`a = 3`, `b = 0`): `5 + 2√3` has norm `13`. -/
theorem quadraticNormPrimeRealSqrtThreeDemo :
    Prime (⟨(5 : ℤ), (2 : ℤ)⟩ : QuadraticAlgebra ℤ 3 0) := by
  exact @QuadraticNormPrime.quadraticAlgebra_prime_of_norm_prime_iff 3 0 13 ⟨by norm_num⟩
    5 2 (by norm_num)

/-- The golden order `ℤ[(1+√5)/2]` (`a = 1`, `b = 1`): `2 + ω` has norm `5`. -/
theorem quadraticNormPrimeGoldenDemo :
    Prime (⟨(2 : ℤ), (1 : ℤ)⟩ : QuadraticAlgebra ℤ 1 1) := by
  exact @QuadraticNormPrime.quadraticAlgebra_prime_of_norm_prime_iff 1 1 5 ⟨by norm_num⟩
    2 1 (by norm_num)

/-- A split real order `ℤ[√1]` (`a = 1`, `b = 0`), where the criterion still applies although the
ring is not a domain. -/
theorem quadraticNormPrimeSplitDemo :
    Prime (⟨(2 : ℤ), (1 : ℤ)⟩ : QuadraticAlgebra ℤ 1 0) := by
  exact @QuadraticNormPrime.quadraticAlgebra_prime_of_norm_prime_iff 1 0 3 ⟨by norm_num⟩
    2 1 (by norm_num)

end GoldbachCircleToolkitExamples
