/-
Copyright 2026 The GoldbachCircleToolkit Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib

/-!
# The 2-adic valuation of central binomial coefficients and Catalan numbers

The main result is `factorization_centralBinom_two`:
`(Nat.centralBinom n).factorization 2 = (Nat.digits 2 n).sum`, that is, the exponent of `2`
in `Nat.centralBinom n = (2 * n).choose n` is the number of `1`s in the binary expansion of
`n`. It is proved from Legendre's formula for factorials together with
`Nat.digits_base_mul`, which turns the sum of the binary digits of `2 * n` into that of `n`.

Consequently `2 ^ (Nat.digits 2 n).sum` is the exact power of two dividing `Nat.centralBinom n`
(`two_pow_digits_sum_dvd_centralBinom` and `not_two_pow_digits_sum_succ_dvd_centralBinom`).
Using `(n + 1) * catalan n = Nat.centralBinom n`, the valuation of the `n`th Catalan number is
`factorization_catalan_two`: `(catalan n).factorization 2 = (Nat.digits 2 n).sum -
(n + 1).factorization 2`.

*References:*
- [OEIS A000984: Central binomial coefficients](https://oeis.org/A000984)
- [OEIS A000108: Catalan numbers](https://oeis.org/A000108)
-/
namespace GoldbachCircleToolkit.CentralBinomialTwoAdic

private lemma factorization_factorial_two (n : ℕ) :
    (n.factorial).factorization 2 = n - (Nat.digits 2 n).sum := by
  have h := Nat.sub_one_mul_factorization_factorial (n := n) (p := 2) Nat.prime_two
  simpa using h

private lemma digits_two_mul_sum (n : ℕ) :
    (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum := by
  rcases n with _ | n
  · simp
  · rw [Nat.digits_base_mul (by norm_num : 1 < 2) (Nat.succ_pos n)]
    simp

private lemma digits_sum_le_self (n : ℕ) : (Nat.digits 2 n).sum ≤ n := by
  calc
    (Nat.digits 2 n).sum ≤ Nat.ofDigits 2 (Nat.digits 2 n) :=
      Nat.sum_le_ofDigits (Nat.digits 2 n) (by norm_num)
    _ = n := Nat.ofDigits_digits 2 n

/-- The 2-adic valuation of the central binomial coefficient is the binary digit sum of `n`. -/
theorem factorization_centralBinom_two (n : ℕ) :
    (Nat.centralBinom n).factorization 2 = (Nat.digits 2 n).sum := by
  rcases n with _ | n
  · simp
  · have hchoose :
        Nat.centralBinom (n + 1) * (n + 1).factorial * (n + 1).factorial =
          (2 * (n + 1)).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * (n + 1)) (k := n + 1) (by omega)
      have hsub : 2 * (n + 1) - (n + 1) = n + 1 := by omega
      rw [hsub] at h
      rw [← Nat.centralBinom_eq_two_mul_choose] at h
      exact h
    have hfac := congrArg (fun x : ℕ => x.factorization 2) hchoose
    have hleft :
        (Nat.centralBinom (n + 1) * (n + 1).factorial * (n + 1).factorial).factorization 2 =
          (Nat.centralBinom (n + 1)).factorization 2 +
            2 * ((n + 1).factorial).factorization 2 := by
      rw [Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_pos _).ne' (Nat.factorial_ne_zero _))
            (Nat.factorial_ne_zero _),
        Nat.factorization_mul (Nat.centralBinom_pos _).ne' (Nat.factorial_ne_zero _)]
      simp [Finsupp.add_apply, two_mul]
      omega
    rw [hleft] at hfac
    rw [factorization_factorial_two (n + 1), factorization_factorial_two (2 * (n + 1)),
      digits_two_mul_sum (n + 1)] at hfac
    have hs : (Nat.digits 2 (n + 1)).sum ≤ n + 1 := digits_sum_le_self (n + 1)
    omega

/-- `2` raised to the binary digit sum of `n` divides the central binomial coefficient. -/
theorem two_pow_digits_sum_dvd_centralBinom (n : ℕ) :
    2 ^ (Nat.digits 2 n).sum ∣ Nat.centralBinom n := by
  rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.centralBinom_pos n).ne']
  rw [factorization_centralBinom_two]

/-- The next power of two does not divide the central binomial coefficient. -/
theorem not_two_pow_digits_sum_succ_dvd_centralBinom (n : ℕ) :
    ¬ 2 ^ ((Nat.digits 2 n).sum + 1) ∣ Nat.centralBinom n := by
  rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.centralBinom_pos n).ne']
  rw [factorization_centralBinom_two]
  omega

private lemma catalan_ne_zero (n : ℕ) : catalan n ≠ 0 := by
  intro h
  have hprod := succ_mul_catalan_eq_centralBinom n
  rw [h, mul_zero] at hprod
  exact (Nat.centralBinom_pos n).ne' hprod.symm

/-- The 2-adic valuation of the `n`th Catalan number is the binary digit sum of `n` minus
the 2-adic valuation of `n + 1`. -/
theorem factorization_catalan_two (n : ℕ) :
    (catalan n).factorization 2 = (Nat.digits 2 n).sum - (n + 1).factorization 2 := by
  have hfac := congrArg (fun x : ℕ => x.factorization 2) (succ_mul_catalan_eq_centralBinom n)
  rw [Nat.factorization_mul (Nat.succ_ne_zero n) (catalan_ne_zero n)] at hfac
  rw [Finsupp.add_apply, factorization_centralBinom_two n] at hfac
  simp only [Nat.succ_eq_add_one] at hfac
  omega

end GoldbachCircleToolkit.CentralBinomialTwoAdic
