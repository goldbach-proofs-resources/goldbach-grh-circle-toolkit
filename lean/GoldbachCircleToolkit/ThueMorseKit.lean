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
# The Thue–Morse sequence

`thueMorse n` is the parity of the number of `1` bits in the binary expansion of `n`.
The module proves the recurrences `t(2n) = t(n)` and `t(2n + 1) = 1 - t(n)`, identifies
`t(n)` with the parity of the sum of the base-two digits, shows that consecutive pairs
sum to `1`, and deduces that the first `2m` terms contain exactly `m` ones. In particular
the first `2^k` terms contain `2^(k-1)` ones for `k ≥ 1`, and `t(2^k) = 1`.

*References:*
- [OEIS A010060: Thue–Morse sequence](https://oeis.org/A010060)
- [Wikipedia: Thue–Morse sequence](https://en.wikipedia.org/wiki/Thue–Morse_sequence)
-/

namespace GoldbachCircleToolkit.ThueMorse

/-- The Thue–Morse sequence: the parity of the number of `1` bits in the binary expansion
of `n`. -/
def thueMorse (n : ℕ) : ℕ := (n.bits.countP id) % 2

private lemma sum_map_cond_eq_countP (l : List Bool) :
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

private lemma thueMorse_lt_two (n : ℕ) : thueMorse n < 2 := by
  unfold thueMorse
  exact Nat.mod_lt _ (by norm_num)

/-- The Thue–Morse sequence at `0` is `0`. -/
@[simp] theorem thueMorse_zero : thueMorse 0 = 0 := by
  simp [thueMorse]

/-- The Thue–Morse sequence satisfies `t(2n) = t(n)`. -/
theorem thueMorse_two_mul (n : ℕ) : thueMorse (2 * n) = thueMorse n := by
  by_cases hn : n = 0
  · subst n
    simp [thueMorse]
  · simp [thueMorse, Nat.bit0_bits n hn]

/-- The Thue–Morse sequence satisfies `t(2n + 1) = 1 - t(n)`. -/
theorem thueMorse_two_mul_add_one (n : ℕ) :
    thueMorse (2 * n + 1) = 1 - thueMorse n := by
  have hn := thueMorse_lt_two n
  simp [thueMorse]
  omega

/-- The Thue–Morse value is the parity of the sum of the base-two digits. -/
theorem thueMorse_eq_digits_sum (n : ℕ) :
    thueMorse n = (Nat.digits 2 n).sum % 2 := by
  rw [thueMorse, Nat.digits_two_eq_bits]
  rw [sum_map_cond_eq_countP n.bits]

/-- Consecutive pairs of Thue–Morse values sum to `1`. -/
theorem thueMorse_two_mul_add_pair (n : ℕ) :
    thueMorse (2 * n) + thueMorse (2 * n + 1) = 1 := by
  have hn := thueMorse_lt_two n
  rw [thueMorse_two_mul, thueMorse_two_mul_add_one]
  omega

private lemma sum_range_two_mul (f : ℕ → ℕ) (m : ℕ) :
    (∑ k ∈ Finset.range (2 * m), f k) =
      (∑ j ∈ Finset.range m, f (2 * j)) +
        (∑ j ∈ Finset.range m, f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hL : 2 * (m + 1) = 2 * m + 2 := by omega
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

/-- The first `2m` Thue–Morse values contain exactly `m` ones. -/
theorem sum_range_two_mul_thueMorse (m : ℕ) :
    (∑ n ∈ Finset.range (2 * m), thueMorse n) = m := by
  rw [sum_range_two_mul]
  have h : (∑ j ∈ Finset.range m, thueMorse (2 * j)) +
      (∑ j ∈ Finset.range m, thueMorse (2 * j + 1)) =
      ∑ j ∈ Finset.range m, (thueMorse (2 * j) + thueMorse (2 * j + 1)) := by
    rw [Finset.sum_add_distrib]
  rw [h]
  calc
    (∑ j ∈ Finset.range m, (thueMorse (2 * j) + thueMorse (2 * j + 1)))
        = ∑ j ∈ Finset.range m, (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact thueMorse_two_mul_add_pair j
    _ = m := by simp

/-- The Thue–Morse value at a power of two is `1`. -/
theorem thueMorse_pow_two (k : ℕ) : thueMorse (2 ^ k) = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by
        simpa using (pow_succ' 2 k)
      rw [h2, thueMorse_two_mul, ih]

/-- The first `2^k` Thue–Morse values (for `k ≥ 1`) contain `2^(k-1)` ones. -/
theorem sum_range_pow_two_thueMorse {k : ℕ} (hk : 1 ≤ k) :
    (∑ n ∈ Finset.range (2 ^ k), thueMorse n) = 2 ^ (k - 1) := by
  have h : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hk' : k = (k - 1) + 1 := by omega
    calc
      2 ^ k = 2 ^ ((k - 1) + 1) := congrArg (fun x => 2 ^ x) hk'
      _ = 2 * 2 ^ (k - 1) := pow_succ' 2 (k - 1)
  rw [h, sum_range_two_mul_thueMorse]

end GoldbachCircleToolkit.ThueMorse
