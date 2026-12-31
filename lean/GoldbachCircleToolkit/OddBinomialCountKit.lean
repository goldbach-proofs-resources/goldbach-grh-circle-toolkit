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
# The number of odd entries in a row of Pascal's triangle

`oddBinomialCount n` is the number of `k ≤ n` for which `n.choose k` is odd, and
`binaryWeight n` is the number of `1` bits in the binary expansion of `n`. The main
theorem `oddBinomialCount_eq_two_pow_binaryWeight` shows
`oddBinomialCount n = 2 ^ binaryWeight n`. Equivalently, by
`oddBinomialCount_eq_two_pow_digits_sum`, this is `2` to the sum of the base-two digits
of `n`.

The proof uses the one-step Lucas congruence modulo `2`
(`Choose.choose_modEq_choose_mod_mul_choose_div_nat`) to identify the parity
recurrences for rows `2 * n` and `2 * n + 1`. Splitting the sum of the parity
indicators over even and odd indices then gives the counting recurrences
`oddBinomialCount (2 * n) = oddBinomialCount n` and
`oddBinomialCount (2 * n + 1) = 2 * oddBinomialCount n`, which solve by induction.

*References:*
- [OEIS A001316: number of odd entries in row n of Pascal's triangle](https://oeis.org/A001316)
- [OEIS A000120: binary digit sum](https://oeis.org/A000120)
- [Wikipedia: Sierpinski triangle](https://en.wikipedia.org/wiki/Sierpinski_triangle)
-/

namespace GoldbachCircleToolkit.OddBinomialCount

/-- The number of odd entries in row `n` of Pascal's triangle. -/
def oddBinomialCount (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun k => Odd (n.choose k))).card

private lemma odd_choose_two_mul (m j : ℕ) :
    Odd ((2 * m).choose (2 * j)) ↔ Odd (m.choose j) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * m) (k := 2 * j) (p := 2)
  rw [Nat.ModEq] at h
  simp at h
  rw [Nat.odd_iff, Nat.odd_iff, h]

private lemma not_odd_choose_two_mul_add_one (m j : ℕ) :
    ¬ Odd ((2 * m).choose (2 * j + 1)) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * m) (k := 2 * j + 1) (p := 2)
  rw [Nat.ModEq] at h
  simp at h
  rw [Nat.odd_iff]
  omega

private lemma odd_choose_two_mul_add_one (m j : ℕ) :
    Odd ((2 * m + 1).choose (2 * j)) ↔ Odd (m.choose j) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * m + 1) (k := 2 * j) (p := 2)
  rw [Nat.ModEq] at h
  have hm : (2 * m + 1) / 2 = m := by omega
  simp [hm] at h
  rw [Nat.odd_iff, Nat.odd_iff, h]

private lemma odd_choose_two_mul_add_one_add_one (m j : ℕ) :
    Odd ((2 * m + 1).choose (2 * j + 1)) ↔ Odd (m.choose j) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * m + 1) (k := 2 * j + 1) (p := 2)
  rw [Nat.ModEq] at h
  have hm : (2 * m + 1) / 2 = m := by omega
  have hj : (2 * j + 1) / 2 = j := by omega
  simp [hm, hj] at h
  rw [Nat.odd_iff, Nat.odd_iff, h]

private lemma sum_range_two_mul_add_one (f : ℕ → ℕ) (m : ℕ) :
    (∑ k ∈ Finset.range (2 * m + 1), f k) =
      (∑ j ∈ Finset.range (m + 1), f (2 * j)) +
        (∑ j ∈ Finset.range m, f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hL : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      conv_lhs =>
        rw [hL]
        rw [Finset.sum_range_succ]
        rw [Finset.sum_range_succ]
      conv_rhs =>
        enter [1]
        rw [Finset.sum_range_succ]
      conv_rhs =>
        enter [2]
        rw [Finset.sum_range_succ]
      rw [ih]
      ring_nf

private lemma sum_range_two_mul_add_two (f : ℕ → ℕ) (m : ℕ) :
    (∑ k ∈ Finset.range (2 * m + 2), f k) =
      (∑ j ∈ Finset.range (m + 1), f (2 * j)) +
        (∑ j ∈ Finset.range (m + 1), f (2 * j + 1)) := by
  induction m with
  | zero => simp [Finset.sum_range_succ]
  | succ m ih =>
      have hL : 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by omega
      conv_lhs =>
        rw [hL]
        rw [Finset.sum_range_succ]
        rw [Finset.sum_range_succ]
      conv_rhs =>
        enter [1]
        rw [Finset.sum_range_succ]
      conv_rhs =>
        enter [2]
        rw [Finset.sum_range_succ]
      rw [ih]
      ring_nf

private lemma oddBinomialCount_zero : oddBinomialCount 0 = 1 := by
  decide

private lemma oddBinomialCount_two_mul (m : ℕ) :
    oddBinomialCount (2 * m) = oddBinomialCount m := by
  have hzero : (∑ j ∈ Finset.range m,
      if Odd ((2 * m).choose (2 * j + 1)) then (1 : ℕ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [not_odd_choose_two_mul_add_one m j]
  calc
    oddBinomialCount (2 * m)
        = ∑ k ∈ Finset.range (2 * m + 1),
            if Odd ((2 * m).choose k) then (1 : ℕ) else 0 := by
              rw [oddBinomialCount, Finset.card_filter]
    _ = (∑ j ∈ Finset.range (m + 1),
            if Odd ((2 * m).choose (2 * j)) then (1 : ℕ) else 0) +
          (∑ j ∈ Finset.range m,
            if Odd ((2 * m).choose (2 * j + 1)) then (1 : ℕ) else 0) :=
              sum_range_two_mul_add_one _ m
    _ = ∑ j ∈ Finset.range (m + 1),
            if Odd (m.choose j) then (1 : ℕ) else 0 := by
              rw [hzero, add_zero]
              apply Finset.sum_congr rfl
              intro j hj
              simp only [odd_choose_two_mul m j]
    _ = oddBinomialCount m := by
              rw [oddBinomialCount, Finset.card_filter]

private lemma oddBinomialCount_two_mul_add_one (m : ℕ) :
    oddBinomialCount (2 * m + 1) = 2 * oddBinomialCount m := by
  have heven : (∑ j ∈ Finset.range (m + 1),
      if Odd ((2 * m + 1).choose (2 * j)) then (1 : ℕ) else 0) =
      ∑ j ∈ Finset.range (m + 1),
        if Odd (m.choose j) then (1 : ℕ) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [odd_choose_two_mul_add_one m j]
  have hodd : (∑ j ∈ Finset.range (m + 1),
      if Odd ((2 * m + 1).choose (2 * j + 1)) then (1 : ℕ) else 0) =
      ∑ j ∈ Finset.range (m + 1),
        if Odd (m.choose j) then (1 : ℕ) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [odd_choose_two_mul_add_one_add_one m j]
  calc
    oddBinomialCount (2 * m + 1)
        = ∑ k ∈ Finset.range (2 * m + 2),
            if Odd ((2 * m + 1).choose k) then (1 : ℕ) else 0 := by
              rw [oddBinomialCount, Finset.card_filter]
    _ = (∑ j ∈ Finset.range (m + 1),
            if Odd ((2 * m + 1).choose (2 * j)) then (1 : ℕ) else 0) +
          (∑ j ∈ Finset.range (m + 1),
            if Odd ((2 * m + 1).choose (2 * j + 1)) then (1 : ℕ) else 0) :=
              sum_range_two_mul_add_two _ m
    _ = 2 * oddBinomialCount m := by
              rw [heven, hodd, oddBinomialCount, Finset.card_filter, two_mul]


/-- The number of `1` bits in the binary expansion of `n`. -/
def binaryWeight (n : ℕ) : ℕ := n.bits.countP id

private lemma binaryWeight_zero : binaryWeight 0 = 0 := by
  simp [binaryWeight]

private lemma binaryWeight_two_mul (m : ℕ) :
    binaryWeight (2 * m) = binaryWeight m := by
  by_cases hm : m = 0
  · subst hm
    simp [binaryWeight]
  · simp [binaryWeight, Nat.bit0_bits m hm]

private lemma binaryWeight_two_mul_add_one (m : ℕ) :
    binaryWeight (2 * m + 1) = binaryWeight m + 1 := by
  simp [binaryWeight]

/-- The number of odd entries in row `n` of Pascal's triangle is `2` to the power of the
number of `1` bits in the binary expansion of `n`. -/
theorem oddBinomialCount_eq_two_pow_binaryWeight (n : ℕ) :
    oddBinomialCount n = 2 ^ binaryWeight n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases Nat.eq_zero_or_pos n with hzero | hpos
      · subst n
        simp [oddBinomialCount_zero, binaryWeight]
      · rcases Nat.even_or_odd n with heven | hodd
        · rcases heven with ⟨m, hm⟩
          have hmn : m < n := by
            rw [hm]
            omega
          rw [hm, show m + m = 2 * m by omega, oddBinomialCount_two_mul, ih m hmn,
            binaryWeight_two_mul]
        · rcases hodd with ⟨m, hm⟩
          have hmn : m < n := by
            rw [hm]
            omega
          rw [hm, oddBinomialCount_two_mul_add_one, ih m hmn, binaryWeight_two_mul_add_one,
            pow_succ']


private lemma sum_map_cond_eq_count_true (l : List Bool) :
    (l.map (fun b : Bool => cond b 1 0)).sum = l.countP id := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      have ih' : (l.map (fun b : Bool => if b = true then 1 else 0)).sum = l.countP id := by
        simpa using ih
      cases b
      · simp [ih']
      · simp [ih']
        omega

/-- The number of `1` bits in the binary expansion equals the sum of the base-two digits. -/
theorem binaryWeight_eq_digits_sum (n : ℕ) :
    binaryWeight n = (Nat.digits 2 n).sum := by
  rw [binaryWeight, Nat.digits_two_eq_bits]
  exact (sum_map_cond_eq_count_true n.bits).symm

/-- The number of odd entries in row `n` of Pascal's triangle is `2` to the power of the sum
of the base-two digits of `n`. -/
theorem oddBinomialCount_eq_two_pow_digits_sum (n : ℕ) :
    oddBinomialCount n = 2 ^ (Nat.digits 2 n).sum := by
  rw [oddBinomialCount_eq_two_pow_binaryWeight, binaryWeight_eq_digits_sum]

end GoldbachCircleToolkit.OddBinomialCount
