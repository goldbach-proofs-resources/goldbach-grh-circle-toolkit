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
# Parity of the Catalan numbers

The Catalan numbers `catalan n` are odd exactly when `n + 1` is a power of two.
Paired convolution sums give the identities

- `catalan (2 * m) = 2 * ∑ i < m, catalan i * catalan (2 * m - 1 - i)` for `m ≥ 1`,
- `catalan (2 * m + 1) = 2 * ∑ i < m, catalan i * catalan (2 * m - i) + catalan m * catalan m`.

The first identity shows that `catalan (2 * m)` is even for `m ≥ 1`; the second shows that
`catalan (2 * m + 1)` and `catalan m` have the same parity. Strong induction then yields
the main result `odd_catalan_iff : Odd (catalan n) ↔ ∃ k, n + 1 = 2 ^ k`, equivalently
`Odd (catalan n) ↔ ∃ k, n = 2 ^ k - 1`.

*References:*
- [OEIS A000108: Catalan numbers](https://oeis.org/A000108)
- [Wikipedia: Catalan number](https://en.wikipedia.org/wiki/Catalan_number)
-/
namespace GoldbachCircleToolkit.CatalanParity

/-- The Catalan convolution written as a sum over a range. -/
theorem catalan_succ_range (n : ℕ) :
    catalan (n + 1) = ∑ i ∈ Finset.range (n + 1), catalan i * catalan (n - i) := by
  rw [catalan_succ]
  exact Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (n - i)) (n + 1)

private lemma sum_range_two_mul_conv {m : ℕ} (hm : 1 ≤ m) :
    (∑ i ∈ Finset.range (2 * m), catalan i * catalan (2 * m - 1 - i)) =
      2 * ∑ i ∈ Finset.range m, catalan i * catalan (2 * m - 1 - i) := by
  have hsplit :
      (∑ i ∈ Finset.range (2 * m), catalan i * catalan (2 * m - 1 - i)) =
        (∑ i ∈ Finset.range m, catalan i * catalan (2 * m - 1 - i)) +
          ∑ i ∈ Finset.Ico m (2 * m), catalan i * catalan (2 * m - 1 - i) :=
    (Finset.sum_range_add_sum_Ico
      (fun i => catalan i * catalan (2 * m - 1 - i)) (by omega : m ≤ 2 * m)).symm
  have hrefl :
      (∑ i ∈ Finset.Ico m (2 * m), catalan i * catalan (2 * m - 1 - i)) =
        ∑ i ∈ Finset.range m, catalan i * catalan (2 * m - 1 - i) := by
    have hsymm : ∀ j ∈ Finset.Ico m (2 * m),
        catalan (2 * m - 1 - j) * catalan (2 * m - 1 - (2 * m - 1 - j)) =
          catalan j * catalan (2 * m - 1 - j) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hsub : 2 * m - 1 - (2 * m - 1 - j) = j := by omega
      rw [hsub, Nat.mul_comm]
    calc
      (∑ i ∈ Finset.Ico m (2 * m), catalan i * catalan (2 * m - 1 - i)) =
          ∑ i ∈ Finset.Ico m (2 * m),
            catalan (2 * m - 1 - i) * catalan (2 * m - 1 - (2 * m - 1 - i)) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact (hsymm j hj).symm
      _ = ∑ i ∈ Finset.Ico (2 * m - 1 + 1 - (2 * m)) (2 * m - 1 + 1 - m),
            catalan i * catalan (2 * m - 1 - i) :=
        Finset.sum_Ico_reflect (fun i => catalan i * catalan (2 * m - 1 - i)) m
          (n := 2 * m - 1) (by omega)
      _ = ∑ i ∈ Finset.range m, catalan i * catalan (2 * m - 1 - i) := by
        have h1 : 2 * m - 1 + 1 - (2 * m) = 0 := by omega
        have h2 : 2 * m - 1 + 1 - m = m := by omega
        rw [h1, h2, Finset.range_eq_Ico]
  rw [hsplit, hrefl]
  ring

private lemma sum_range_two_mul_add_one_conv (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m + 1), catalan i * catalan (2 * m - i)) =
      2 * (∑ i ∈ Finset.range m, catalan i * catalan (2 * m - i)) +
        catalan m * catalan m := by
  have hsplit :
      (∑ i ∈ Finset.range (2 * m + 1), catalan i * catalan (2 * m - i)) =
        (∑ i ∈ Finset.range (m + 1), catalan i * catalan (2 * m - i)) +
          ∑ i ∈ Finset.Ico (m + 1) (2 * m + 1), catalan i * catalan (2 * m - i) :=
    (Finset.sum_range_add_sum_Ico
      (fun i => catalan i * catalan (2 * m - i)) (by omega : m + 1 ≤ 2 * m + 1)).symm
  have hfirst :
      (∑ i ∈ Finset.range (m + 1), catalan i * catalan (2 * m - i)) =
        (∑ i ∈ Finset.range m, catalan i * catalan (2 * m - i)) +
          catalan m * catalan m := by
    rw [Finset.sum_range_succ]
    congr 1
    have hm' : 2 * m - m = m := by omega
    rw [hm']
  have hrefl :
      (∑ i ∈ Finset.Ico (m + 1) (2 * m + 1), catalan i * catalan (2 * m - i)) =
        ∑ i ∈ Finset.range m, catalan i * catalan (2 * m - i) := by
    have hsymm : ∀ j ∈ Finset.Ico (m + 1) (2 * m + 1),
        catalan (2 * m - j) * catalan (2 * m - (2 * m - j)) =
          catalan j * catalan (2 * m - j) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hsub : 2 * m - (2 * m - j) = j := by omega
      rw [hsub, Nat.mul_comm]
    calc
      (∑ i ∈ Finset.Ico (m + 1) (2 * m + 1), catalan i * catalan (2 * m - i)) =
          ∑ i ∈ Finset.Ico (m + 1) (2 * m + 1),
            catalan (2 * m - i) * catalan (2 * m - (2 * m - i)) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact (hsymm j hj).symm
      _ = ∑ i ∈ Finset.Ico (2 * m + 1 - (2 * m + 1)) (2 * m + 1 - (m + 1)),
            catalan i * catalan (2 * m - i) := by
        have h := Finset.sum_Ico_reflect (fun i => catalan i * catalan (2 * m - i)) (m + 1)
          (n := 2 * m) (m := 2 * m + 1) (by omega)
        simpa using h
      _ = ∑ i ∈ Finset.range m, catalan i * catalan (2 * m - i) := by
        have h1 : 2 * m + 1 - (2 * m + 1) = 0 := by omega
        have h2 : 2 * m + 1 - (m + 1) = m := by omega
        rw [h1, h2, Finset.range_eq_Ico]
  rw [hsplit, hfirst, hrefl]
  ring

/-- The Catalan numbers at even indices decompose into two equal halves. -/
theorem catalan_two_mul {m : ℕ} (hm : 1 ≤ m) :
    catalan (2 * m) = 2 * ∑ i ∈ Finset.range m, catalan i * catalan (2 * m - 1 - i) := by
  have h := catalan_succ_range (2 * m - 1)
  have hn : 2 * m - 1 + 1 = 2 * m := by omega
  rw [hn] at h
  rw [h]
  exact sum_range_two_mul_conv hm

/-- The Catalan numbers at odd indices decompose into the middle term plus twice a half sum. -/
theorem catalan_two_mul_add_one (m : ℕ) :
    catalan (2 * m + 1) =
      2 * (∑ i ∈ Finset.range m, catalan i * catalan (2 * m - i)) +
        catalan m * catalan m := by
  have h := catalan_succ_range (2 * m)
  rw [h]
  exact sum_range_two_mul_add_one_conv m

/-- The Catalan numbers at positive even indices are even. -/
theorem even_catalan_two_mul {m : ℕ} (hm : 1 ≤ m) : Even (catalan (2 * m)) := by
  rw [catalan_two_mul hm]
  exact even_two_mul _

/-- The parity of `catalan (2m + 1)` equals the parity of `catalan m`. -/
theorem odd_catalan_two_mul_add_one_iff (m : ℕ) :
    Odd (catalan (2 * m + 1)) ↔ Odd (catalan m) := by
  have key : Odd (2 * (∑ i ∈ Finset.range m, catalan i * catalan (2 * m - i)) +
      catalan m * catalan m) ↔ Odd (catalan m) := by
    have heven : Even (2 * (∑ i ∈ Finset.range m, catalan i * catalan (2 * m - i))) :=
      even_two_mul _
    have hnot : ¬ Odd (2 * (∑ i ∈ Finset.range m, catalan i * catalan (2 * m - i))) :=
      Nat.not_odd_iff_even.mpr heven
    rw [Nat.odd_add]
    constructor
    · intro h
      have hNotEvenSq : ¬ Even (catalan m * catalan m) := by
        intro hEvenSq
        exact hnot (h.mpr hEvenSq)
      have hOddSq : Odd (catalan m * catalan m) := Nat.not_even_iff_odd.mp hNotEvenSq
      exact (Nat.odd_mul.mp hOddSq).1
    · intro h
      constructor
      · intro hodd
        exact absurd hodd hnot
      · intro hevenSq
        exact absurd hevenSq (Nat.not_even_iff_odd.mpr (Odd.mul h h))
  rw [catalan_two_mul_add_one]
  exact key

private lemma not_exists_pow_two_of_odd_gt_one {m : ℕ} (hm : 0 < m) :
    ¬ ∃ k, 2 * m + 1 = 2 ^ k := by
  rintro ⟨k, hk⟩
  cases k with
  | zero =>
      simp at hk
      omega
  | succ k =>
      have hEven : Even (2 ^ (k + 1)) := by
        rw [pow_succ']
        exact even_two_mul _
      rw [← hk] at hEven
      exact (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)) hEven

private lemma exists_pow_two_two_mul_iff (m : ℕ) :
    (∃ k, 2 * (m + 1) = 2 ^ k) ↔ ∃ k, m + 1 = 2 ^ k := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
        simp at hk
    | succ k =>
        rw [pow_succ'] at hk
        exact ⟨k, Nat.mul_left_cancel (by norm_num) hk⟩
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [hk, pow_succ']

/-- A Catalan number is odd exactly when its index plus one is a power of two. -/
theorem odd_catalan_iff (n : ℕ) : Odd (catalan n) ↔ ∃ k, n + 1 = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hn : n = 2 * m := by omega
      subst hn
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · subst hm0
        constructor
        · intro _
          exact ⟨0, by simp⟩
        · intro _
          rw [catalan_zero]
          exact ⟨0, rfl⟩
      · have hEven : Even (catalan (2 * m)) := even_catalan_two_mul hmpos
        have hNotOdd : ¬ Odd (catalan (2 * m)) := Nat.not_odd_iff_even.mpr hEven
        constructor
        · intro h
          exact absurd h hNotOdd
        · intro h
          exact absurd h (not_exists_pow_two_of_odd_gt_one hmpos)
    · have hn : n = 2 * m + 1 := by omega
      subst hn
      rw [odd_catalan_two_mul_add_one_iff, ih m (by omega)]
      have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [h2]
      exact (exists_pow_two_two_mul_iff m).symm

/-- A Catalan number is even exactly when its index plus one is not a power of two. -/
theorem even_catalan_iff (n : ℕ) : Even (catalan n) ↔ ¬ ∃ k, n + 1 = 2 ^ k := by
  rw [← Nat.not_odd_iff_even, odd_catalan_iff]

/-- A Catalan number is odd exactly at indices of the form `2^k - 1`. -/
theorem odd_catalan_iff_eq_pow_two_sub_one (n : ℕ) :
    Odd (catalan n) ↔ ∃ k, n = 2 ^ k - 1 := by
  rw [odd_catalan_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    omega
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    omega

end GoldbachCircleToolkit.CatalanParity
