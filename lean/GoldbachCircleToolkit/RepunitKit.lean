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
# Base-ten repunits

`repunit n = 1 + 10 + ⋯ + 10^(n-1)` is the base-ten repunit with `n` digits. The module
proves the recurrence `repunit (n + 1) = 10 * repunit n + 1`, the closed form
`9 * repunit n = 10 ^ n - 1`, strict monotonicity, parity (odd for positive `n`), and the
divisibility criterion `repunit m ∣ repunit n ↔ m ∣ n`.

*References:*
- [OEIS A002275: Repunits](https://oeis.org/A002275)
- [Wikipedia: Repunit](https://en.wikipedia.org/wiki/Repunit)
-/
namespace GoldbachCircleToolkit.Repunit

/-- The base-ten repunit with `n` digits: `repunit n = 1 + 10 + ⋯ + 10^(n-1)`. -/
def repunit (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, 10 ^ i

@[simp] theorem repunit_zero : repunit 0 = 0 := by
  simp [repunit]

@[simp] theorem repunit_one : repunit 1 = 1 := by
  simp [repunit]

@[simp] theorem repunit_two : repunit 2 = 11 := by
  norm_num [repunit]

private lemma repunit_mul_nine_add_one (n : ℕ) : repunit n * 9 + 1 = 10 ^ n := by
  have h := geom_sum_mul_add (x := 9) n
  simpa [repunit] using h

/-- The closed form `9 * repunit n = 10 ^ n - 1`. -/
theorem repunit_mul_nine (n : ℕ) : 9 * repunit n = 10 ^ n - 1 := by
  have h := repunit_mul_nine_add_one n
  rw [Nat.mul_comm 9 (repunit n)]
  omega

/-- The repunit recurrence: appending a digit `1`. -/
theorem repunit_succ (n : ℕ) : repunit (n + 1) = 10 * repunit n + 1 := by
  have hsum : repunit (n + 1) = repunit n + 10 ^ n := by
    rw [repunit, Finset.sum_range_succ, repunit]
  rw [hsum, ← repunit_mul_nine_add_one n]
  ring

private lemma dvd_mul_nine_iff (a b : ℕ) : a ∣ b ↔ 9 * a ∣ 9 * b := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by ring⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have h : 9 * b = 9 * (a * c) := by
      simpa [mul_assoc] using hc
    exact Nat.mul_left_cancel (by norm_num : 0 < 9) h

/-- The base-ten repunit strictly increases with its number of digits. -/
theorem repunit_strictMono : StrictMono repunit := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [repunit_succ]
  omega

/-- A repunit divides another exactly when its length divides the other length. -/
theorem repunit_dvd_iff (m n : ℕ) : repunit m ∣ repunit n ↔ m ∣ n := by
  rw [← Nat.pow_sub_one_dvd_pow_sub_one_iff (a := 10) (b := m) (c := n) (by norm_num : 1 < 10)]
  rw [dvd_mul_nine_iff (repunit m) (repunit n)]
  rw [repunit_mul_nine m, repunit_mul_nine n]

/-- A repunit with at least one digit is odd, while the empty repunit is zero. -/
theorem repunit_mod_two (n : ℕ) : repunit n % 2 = if n = 0 then 0 else 1 := by
  rcases n with _ | n
  · simp [repunit]
  · have hodd : Odd (repunit (n + 1)) := by
      rw [repunit_succ]
      exact ⟨5 * repunit n, by ring⟩
    rw [ite_eq_right (by omega)]
    exact Nat.odd_iff.mp hodd

end GoldbachCircleToolkit.Repunit
