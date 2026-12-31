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

open Finset

/-!
# Parity of the sum of divisors

For a positive integer `n`, `odd_sigma_one_iff_factorization` characterizes when the sum of
divisors `σ₁(n) = ∑ d | n, d` is odd: every prime `p ≠ 2` occurs in `n` with an even
exponent. `odd_sigma_one_iff` and `odd_sum_divisors_iff` rewrite this as the classical
statement that `σ₁(n)` is odd exactly when `n` is a square or twice a square.

The proofs read the sum of divisors off the prime factorization
(`ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul`) and analyze
the parity of the resulting products and geometric sums. The companion statement that `n`
has an odd number of divisors exactly when `n` is a square is already proved in
`GoldbachCircleToolkit.DivisorsOddCountKit`; the demo uses that theorem instead of
restating it.

*References:*
- [OEIS A000203: sum of divisors](https://oeis.org/A000203)
- [Wikipedia: Divisor function](https://en.wikipedia.org/wiki/Divisor_function)
-/

namespace GoldbachCircleToolkit.DivisorParity

private lemma odd_prod_iff {ι : Type*} {s : Finset ι} {g : ι → ℕ} :
    Odd (∏ i ∈ s, g i) ↔ ∀ i ∈ s, Odd (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Nat.odd_mul, ih]
      constructor
      · intro h i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact h.1
        · exact h.2 i his
      · intro h
        exact ⟨h a (Finset.mem_insert_self a s), fun i hi => h i (Finset.mem_insert_of_mem hi)⟩

private lemma odd_geom_sum_of_even {p : ℕ} (hp : Even p) (e : ℕ) :
    Odd (∑ i ∈ Finset.range (e + 1), p ^ i) := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [Finset.sum_range_succ]
      have hpow : Even (p ^ (e + 1)) := by
        rw [even_iff_two_dvd]
        exact dvd_pow hp.two_dvd (by omega)
      exact Odd.add_even ih hpow

private lemma odd_geom_sum_of_odd {p : ℕ} (hp : Odd p) (e : ℕ) :
    Odd (∑ i ∈ Finset.range (e + 1), p ^ i) ↔ Even e := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [Finset.sum_range_succ]
      have hpow : Odd (p ^ (e + 1)) := hp.pow (n := e + 1)
      rw [Nat.odd_add, ih]
      simp [Nat.not_even_iff_odd.mpr hpow, Nat.even_add_one]

/-- For `n ≠ 0`, the sum of divisors `σ₁(n)` is odd exactly when every odd prime occurs
in `n` with an even exponent. -/
theorem odd_sigma_one_iff_factorization {n : ℕ} (hn : n ≠ 0) :
    Odd (ArithmeticFunction.sigma 1 n) ↔
      ∀ p, Nat.Prime p → p ≠ 2 → Even (n.factorization p) := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn,
    odd_prod_iff]
  constructor
  · intro h p hp hp2
    by_cases hmem : p ∈ n.primeFactors
    · have hodd := h p hmem
      have hodd' : Odd (∑ i ∈ Finset.range (n.factorization p + 1), p ^ i) := by
        simpa using hodd
      exact (odd_geom_sum_of_odd (hp.odd_of_ne_two hp2) (n.factorization p)).mp hodd'
    · have hsupp : p ∉ n.factorization.support := by
        simpa [Nat.support_factorization] using hmem
      have hzero : n.factorization p = 0 := by
        by_contra hne
        exact hsupp (Finsupp.mem_support_iff.mpr hne)
      simp [hzero]
  · intro h p hp
    by_cases hp2 : p = 2
    · subst hp2
      have hodd := odd_geom_sum_of_even (p := 2) (by simp) (n.factorization 2)
      simpa using hodd
    · have hprime := Nat.prime_of_mem_primeFactors hp
      have hpodd : Odd p := hprime.odd_of_ne_two hp2
      have heven := h p hprime hp2
      have hodd := (odd_geom_sum_of_odd hpodd (n.factorization p)).mpr heven
      simpa using hodd

private lemma even_factorization_iff_square_or_two_mul_square {n : ℕ} (hn : n ≠ 0) :
    (∀ p, Nat.Prime p → p ≠ 2 → Even (n.factorization p)) ↔
      IsSquare n ∨ ∃ m, n = 2 * m ^ 2 := by
  constructor
  · intro h
    by_cases ha : Even (n.factorization 2)
    · left
      apply Nat.isSquare_iff_even_factorization.mpr
      intro p hp
      by_cases hp2 : p = 2
      · simpa [hp2] using ha
      · exact h p hp hp2
    · right
      have hodd : Odd (n.factorization 2) := Nat.not_even_iff_odd.mp ha
      have h2dvd : 2 ∣ n := by
        by_contra hnot
        have hzero : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnot
        exact ha (by simp [hzero])
      have hn_eq : 2 * (n / 2) = n := Nat.mul_div_cancel' h2dvd
      have hhalf_ne : n / 2 ≠ 0 := by
        intro h0
        apply hn
        calc n = 2 * (n / 2) := hn_eq.symm
          _ = 0 := by rw [h0]
      have hhalf_sq : IsSquare (n / 2) := by
        apply Nat.isSquare_iff_even_factorization.mpr
        intro p hp
        have hfac : n.factorization = (2 : ℕ).factorization + (n / 2).factorization := by
          calc n.factorization = (2 * (n / 2)).factorization := by rw [hn_eq]
            _ = (2 : ℕ).factorization + (n / 2).factorization :=
              Nat.factorization_mul (a := 2) (b := n / 2) (by norm_num) hhalf_ne
        have happ := congrArg (fun f : ℕ →₀ ℕ => f p) hfac
        simp only [Finsupp.add_apply] at happ
        by_cases hp2 : p = 2
        · have happ' := happ
          rw [hp2] at happ'
          have h2fac : (2 : ℕ).factorization 2 = 1 :=
            Nat.Prime.factorization_self (by norm_num)
          have hh := hodd
          rw [happ', h2fac] at hh
          have hb1 : Odd ((n / 2).factorization 2 + 1) := by
            simpa [Nat.add_comm] using hh
          rw [hp2]
          exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hb1)
        · have h2zero : (2 : ℕ).factorization p = 0 := by
            rw [Nat.Prime.factorization (by norm_num : Nat.Prime 2)]
            simp [hp2]
          have hpn : n.factorization p = (n / 2).factorization p := by
            simpa [h2zero, Nat.add_comm] using happ
          simpa [hpn] using h p hp hp2
      rcases (isSquare_iff_exists_sq (n / 2)).mp hhalf_sq with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      rw [← hn_eq, hm]
  · intro h p hp hp2
    rcases h with hsq | ⟨m, hm⟩
    · exact Nat.isSquare_iff_even_factorization.mp hsq p hp
    · have hm_ne : m ≠ 0 := by
        intro hm0
        apply hn
        rw [hm, hm0]
        simp
      have hfac := Nat.factorization_mul (a := 2) (b := m ^ 2) (by norm_num)
        (pow_ne_zero 2 hm_ne)
      have happ := congrArg (fun f : ℕ →₀ ℕ => f p) hfac
      simp only [Finsupp.add_apply] at happ
      have h2zero : (2 : ℕ).factorization p = 0 := by
        rw [Nat.Prime.factorization (by norm_num : Nat.Prime 2)]
        simp [hp2]
      have hpow : (m ^ 2).factorization p = 2 * m.factorization p := by
        rw [Nat.factorization_pow]
        simp [Finsupp.smul_apply]
      have hp_even : Even ((2 * m ^ 2).factorization p) := by
        rw [happ, h2zero, hpow]
        simp
      simpa [hm] using hp_even

/-- For `n ≠ 0`, the sum of divisors `σ₁(n)` is odd exactly when `n` is a perfect square
or twice a perfect square. -/
theorem odd_sigma_one_iff {n : ℕ} (hn : n ≠ 0) :
    Odd (ArithmeticFunction.sigma 1 n) ↔ IsSquare n ∨ ∃ m, n = 2 * m ^ 2 :=
  (odd_sigma_one_iff_factorization hn).trans
    (even_factorization_iff_square_or_two_mul_square hn)

/-- For `n ≠ 0`, the sum of the positive divisors of `n` is odd exactly when `n` is a
perfect square or twice a perfect square. -/
theorem odd_sum_divisors_iff {n : ℕ} (hn : n ≠ 0) :
    Odd (∑ d ∈ Nat.divisors n, d) ↔ IsSquare n ∨ ∃ m, n = 2 * m ^ 2 := by
  rw [← ArithmeticFunction.sigma_one_apply]
  exact odd_sigma_one_iff hn

end GoldbachCircleToolkit.DivisorParity
