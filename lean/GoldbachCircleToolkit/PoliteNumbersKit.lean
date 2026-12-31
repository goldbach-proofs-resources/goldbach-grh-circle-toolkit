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
# Polite numbers

A natural number is polite if it is a sum of at least two consecutive positive integers.
The main theorem `isPolite_iff` shows that a positive integer is polite exactly when it is
not a power of two. For the forward direction, two times a sum of `k` consecutive integers
starting at `a` is `k * (2 * a + k - 1)`, so one of the two factors is odd; an odd divisor
of a power of two must be `1`, which is incompatible with both factors being greater than
one. For the converse, write `n` as an odd divisor `d > 1` times a quotient `q`: depending
on whether `q ≤ (d - 1) / 2`, use either `2 * q` terms centered at `d / 2` or `d` terms
centered at `q`.

The equivalent characterization `isPolite_iff_exists_odd_dvd` says that `n` is polite
exactly when `n` is positive and has an odd divisor greater than one.

*References:*
- [Wikipedia: Polite number](https://en.wikipedia.org/wiki/Polite_number)
-/
namespace GoldbachCircleToolkit.PoliteNumbers

/-- A natural number is polite if it is a sum of at least two consecutive positive integers. -/
def IsPolite (n : ℕ) : Prop :=
  ∃ k a : ℕ, 2 ≤ k ∧ 1 ≤ a ∧ n = ∑ i ∈ Finset.range k, (a + i)

private lemma two_mul_sum_range_id (k : ℕ) :
    2 * ∑ i ∈ Finset.range k, i = k * (k - 1) := by
  calc
    2 * ∑ i ∈ Finset.range k, i = (∑ i ∈ Finset.range k, i) * 2 := by rw [Nat.mul_comm]
    _ = k * (k - 1) := Finset.sum_range_id_mul_two k

private lemma two_mul_sum_range_add (a k : ℕ) :
    2 * ∑ i ∈ Finset.range k, (a + i) = k * (2 * a + (k - 1)) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [Nat.cast_id]
  rw [mul_add, two_mul_sum_range_id]
  ring

private lemma odd_dvd_pow_two {d m : ℕ} (hd : Odd d) (h : d ∣ 2 ^ m) : d = 1 := by
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp h with ⟨j, -, rfl⟩
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rfl
  · have heven : Even (2 ^ j) := Nat.even_pow.mpr ⟨⟨1, rfl⟩, by omega⟩
    exact absurd hd (Nat.not_odd_iff_even.mpr heven)

private lemma exists_odd_dvd_of_not_pow_two {n : ℕ} :
    0 < n → (¬ ∃ r : ℕ, n = 2 ^ r) → ∃ d, 1 < d ∧ Odd d ∧ d ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hpow
    by_cases hodd : Odd n
    · have hn1 : n ≠ 1 := by
        intro h
        exact hpow ⟨0, by simp [h]⟩
      exact ⟨n, by omega, hodd, dvd_refl n⟩
    · have hEven : Even n := Nat.not_odd_iff_even.mp hodd
      rcases hEven with ⟨m, hm⟩
      have hmpos : 0 < m := by omega
      have hm_notpow : ¬ ∃ r : ℕ, m = 2 ^ r := by
        rintro ⟨r, hr⟩
        apply hpow
        refine ⟨r + 1, ?_⟩
        rw [hm, hr, pow_succ']
        ring
      rcases ih m (by omega) hmpos hm_notpow with ⟨d, hd1, hodd_d, hdvd⟩
      refine ⟨d, hd1, hodd_d, ?_⟩
      rw [hm]
      exact dvd_add hdvd hdvd

/-- A positive integer is polite exactly when it is not a power of two. -/
theorem isPolite_iff (n : ℕ) :
    IsPolite n ↔ 0 < n ∧ ¬ ∃ r : ℕ, n = 2 ^ r := by
  constructor
  · rintro ⟨k, a, hk, ha, hn⟩
    have h2n : 2 * n = k * (2 * a + (k - 1)) := by
      rw [hn, two_mul_sum_range_add]
    refine ⟨?_, ?_⟩
    · have hpos : 0 < 2 * n := by
        rw [h2n]
        exact Nat.mul_pos (by omega) (by omega)
      omega
    · rintro ⟨r, hr⟩
      have hprod : k * (2 * a + (k - 1)) = 2 ^ (r + 1) := by
        rw [← h2n, hr, pow_succ']
      rcases Nat.even_or_odd k with hke | hko
      · rcases hke with ⟨t, ht⟩
        have htpos : 0 < t := by omega
        have hodd_factor : Odd (2 * a + (k - 1)) := by
          refine ⟨a + t - 1, ?_⟩
          omega
        have hdvd : 2 * a + (k - 1) ∣ 2 ^ (r + 1) := by
          refine ⟨k, ?_⟩
          rw [Nat.mul_comm, hprod]
        have hone := odd_dvd_pow_two hodd_factor hdvd
        have hge : 3 ≤ 2 * a + (k - 1) := by omega
        omega
      · have hdvd : k ∣ 2 ^ (r + 1) := ⟨2 * a + (k - 1), hprod.symm⟩
        have hone := odd_dvd_pow_two hko hdvd
        omega
  · rintro ⟨hnpos, hnotpow⟩
    rcases exists_odd_dvd_of_not_pow_two hnpos hnotpow with ⟨d, hd1, hodd, hdvd⟩
    rcases hdvd with ⟨q, hq⟩
    have hqpos : 0 < q := by
      by_contra hneg
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    rcases hodd with ⟨s, hs⟩
    by_cases hqs : q ≤ s
    · refine ⟨2 * q, s - q + 1, by omega, by omega, ?_⟩
      have hinner : 2 * (s - q + 1) + (2 * q - 1) = 2 * s + 1 := by omega
      have hcalc : (2 * q) * (2 * (s - q + 1) + (2 * q - 1)) = 2 * n := by
        rw [hinner, hq, hs]
        ring
      have hsum : 2 * ∑ i ∈ Finset.range (2 * q), (s - q + 1 + i) = 2 * n := by
        rw [two_mul_sum_range_add, hcalc]
      exact (Nat.mul_left_cancel (by norm_num : 0 < 2) hsum).symm
    · have hqge : s + 1 ≤ q := by omega
      refine ⟨d, q - s, by omega, by omega, ?_⟩
      have hinner : 2 * (q - s) + (d - 1) = 2 * q := by
        rw [hs]
        omega
      have hcalc : d * (2 * (q - s) + (d - 1)) = 2 * n := by
        rw [hinner, hq]
        ring
      have hsum : 2 * ∑ i ∈ Finset.range d, (q - s + i) = 2 * n := by
        rw [two_mul_sum_range_add, hcalc]
      exact (Nat.mul_left_cancel (by norm_num : 0 < 2) hsum).symm

/-- No power of two is polite. -/
theorem not_isPolite_pow_two (r : ℕ) : ¬ IsPolite (2 ^ r) := by
  rw [isPolite_iff]
  rintro ⟨-, h⟩
  exact h ⟨r, rfl⟩

/-- Every positive non-power of two is polite. -/
theorem isPolite_of_not_pow_two {n : ℕ} (hn : 0 < n) (h : ¬ ∃ r : ℕ, n = 2 ^ r) :
    IsPolite n :=
  (isPolite_iff n).mpr ⟨hn, h⟩

/-- Being polite is equivalent to being positive with an odd divisor greater than one. -/
theorem isPolite_iff_exists_odd_dvd (n : ℕ) :
    IsPolite n ↔ 0 < n ∧ ∃ d, 1 < d ∧ Odd d ∧ d ∣ n := by
  constructor
  · intro h
    have h' := (isPolite_iff n).mp h
    exact ⟨h'.1, exists_odd_dvd_of_not_pow_two h'.1 h'.2⟩
  · rintro ⟨hnpos, d, hd1, hodd, hdvd⟩
    rw [isPolite_iff]
    refine ⟨hnpos, ?_⟩
    rintro ⟨r, hr⟩
    have hdvd' : d ∣ 2 ^ r := by rwa [← hr]
    have hone := odd_dvd_pow_two hodd hdvd'
    omega

end GoldbachCircleToolkit.PoliteNumbers
