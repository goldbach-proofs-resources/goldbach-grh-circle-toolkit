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
# Sylvester's sequence

`sylvester` is Sylvester's sequence `s₀ = 2`, `sₙ₊₁ = sₙ * (sₙ - 1) + 1`.
The module records the defining product identity `s₀ * ... * sₙ₋₁ = sₙ - 1`,
strict monotonicity, pairwise coprimality of the terms, and the Egyptian-fraction
identity `∑ k < n, 1 / sₖ = 1 - 1 / (sₙ - 1)`.

*References:*
- [OEIS A000058: Sylvester's sequence](https://oeis.org/A000058)
- [Wikipedia: Sylvester's sequence](https://en.wikipedia.org/wiki/Sylvester_sequence)
-/

namespace GoldbachCircleToolkit.SylvesterSequence

/-- Sylvester's sequence: `s₀ = 2` and `sₙ₊₁ = sₙ * (sₙ - 1) + 1`. -/
def sylvester : ℕ → ℕ
  | 0 => 2
  | n + 1 => sylvester n * (sylvester n - 1) + 1

/-- The zeroth Sylvester number is `2`. -/
@[simp] theorem sylvester_zero : sylvester 0 = 2 := rfl

/-- The recurrence `sₙ₊₁ = sₙ * (sₙ - 1) + 1`. -/
@[simp] theorem sylvester_succ (n : ℕ) :
    sylvester (n + 1) = sylvester n * (sylvester n - 1) + 1 := rfl

/-- Every Sylvester number is at least `2`. -/
theorem sylvester_ge_two (n : ℕ) : 2 ≤ sylvester n := by
  induction n with
  | zero => simp [sylvester]
  | succ n ih =>
      rw [sylvester_succ]
      have h1 : 1 ≤ sylvester n - 1 := by omega
      have hmul : sylvester n ≤ sylvester n * (sylvester n - 1) := by
        simpa using Nat.mul_le_mul_left (sylvester n) h1
      omega

private lemma sylvester_lt_succ (n : ℕ) : sylvester n < sylvester (n + 1) := by
  rw [sylvester_succ]
  have h1 : 1 ≤ sylvester n - 1 := by
    have := sylvester_ge_two n
    omega
  have hmul : sylvester n ≤ sylvester n * (sylvester n - 1) := by
    simpa using Nat.mul_le_mul_left (sylvester n) h1
  omega

/-- Sylvester's sequence is strictly increasing. -/
theorem sylvester_strictMono : StrictMono sylvester :=
  strictMono_nat_of_lt_succ sylvester_lt_succ

/-- The defining product identity `s₀ * s₁ * ... * sₙ₋₁ = sₙ - 1`. -/
theorem prod_sylvester_range (n : ℕ) :
    (∏ k ∈ Finset.range n, sylvester k) = sylvester n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, ih, sylvester_succ, Nat.mul_comm]
      omega

/-- Distinct terms of Sylvester's sequence are coprime. -/
theorem coprime_sylvester {m n : ℕ} (hmn : m < n) :
    Nat.Coprime (sylvester m) (sylvester n) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  let d := Nat.gcd (sylvester m) (sylvester n)
  have hdm : d ∣ sylvester m := Nat.gcd_dvd_left _ _
  have hdn : d ∣ sylvester n := Nat.gcd_dvd_right _ _
  have hdm_prod : sylvester m ∣ ∏ k ∈ Finset.range n, sylvester k :=
    Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hmn)
  have hdm_sub : sylvester m ∣ sylvester n - 1 := by
    simpa [prod_sylvester_range n] using hdm_prod
  have hdsub : d ∣ sylvester n - 1 := dvd_trans hdm hdm_sub
  have hdiff : sylvester n - (sylvester n - 1) = 1 := by
    have := sylvester_ge_two n
    omega
  have hd1 : d ∣ 1 := by
    rw [← hdiff]
    exact Nat.dvd_sub hdn hdsub
  have hd_one : d = 1 := Nat.dvd_one.mp hd1
  simpa [d] using hd_one

private lemma cast_sylvester_succ_sub_one (n : ℕ) :
    (sylvester (n + 1) : ℚ) - 1 =
      (sylvester n : ℚ) * ((sylvester n : ℚ) - 1) := by
  rw [sylvester_succ]
  have hge : 1 ≤ sylvester n := by
    have := sylvester_ge_two n
    omega
  push_cast
  rw [Nat.cast_sub hge]
  ring

/-- The Egyptian-fraction identity
`∑ k < n, 1 / sₖ = 1 - 1 / (sₙ - 1)`. -/
theorem sum_inv_sylvester_range (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 : ℚ) / (sylvester k : ℚ)) =
      1 - 1 / ((sylvester n : ℚ) - 1) := by
  induction n with
  | zero => norm_num [sylvester]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, cast_sylvester_succ_sub_one]
      have hq2 : (2 : ℚ) ≤ (sylvester n : ℚ) := by
        exact_mod_cast sylvester_ge_two n
      have hq0 : (sylvester n : ℚ) ≠ 0 := by linarith
      have hq1 : (sylvester n : ℚ) - 1 ≠ 0 := by linarith
      field_simp [hq0, hq1]
      ring

end GoldbachCircleToolkit.SylvesterSequence
