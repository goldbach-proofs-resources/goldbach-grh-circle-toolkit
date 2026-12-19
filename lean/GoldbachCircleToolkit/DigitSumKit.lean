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
# Digit sums in an arbitrary base

The base-`b` digit sum of `n` is the sum of the entries of `Nat.digits b n`.  This file
collects the elementary facts: the digit sum of a number below the base is the number
itself, appending `k` trailing zeros (multiplying by `b ^ k`) does not change it, it is
congruent to `n` modulo `b - 1`, it is at most `n`, and it is positive exactly for `n ≠ 0`.

These are the usual first properties of digit sums.  Further results: `digitSum_eq_one_iff`
(digit sum one exactly at the powers of the base), `digitSum_eq_mod_add_div`,
`digitSum_succ_le` and the subadditivity `digitSum_add_le`.  None of them needs the base to
be prime, and none uses analysis.
-/

namespace GoldbachCircleToolkit.DigitSumKit

/-- The sum of the base-`b` digits of `n`. -/
def digitSum (b n : ℕ) : ℕ := (Nat.digits b n).sum

@[simp]
theorem digitSum_zero (b : ℕ) : digitSum b 0 = 0 := by
  simp [digitSum]

/-- Below the base the digit sum is the number itself. -/
theorem digitSum_lt_base {b n : ℕ} (hn : n ≠ 0) (hlt : n < b) : digitSum b n = n := by
  rw [digitSum, Nat.digits_of_lt b n hn hlt]
  simp

/-- Multiplying by `b ^ k` only appends trailing zeros to the base-`b` expansion. -/
theorem digitSum_mul_pow {b k n : ℕ} (hb : 1 < b) (hn : 0 < n) :
    digitSum b (b ^ k * n) = digitSum b n := by
  rw [digitSum, Nat.digits_base_pow_mul hb hn]
  simp [digitSum]

/-- A number is congruent to its base-`b` digit sum modulo `b - 1`. -/
theorem digitSum_modEq {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    digitSum b n ≡ n [MOD b - 1] := by
  by_cases h2 : b = 2
  · subst h2
    exact Nat.modEq_one
  · have hmod : b % (b - 1) = 1 := by
      have h1 : b = (b - 1) + 1 := by omega
      have h2' : 1 < b - 1 := by omega
      have e1 : b % (b - 1) = ((b - 1) + 1) % (b - 1) :=
        congrArg (fun x => x % (b - 1)) h1
      rw [e1, Nat.add_mod, Nat.mod_self, zero_add]
      simp [Nat.mod_eq_of_lt h2']
    exact (Nat.modEq_digits_sum (b - 1) b hmod n).symm

/-- The base-`b` digit sum is at most the number itself. -/
theorem digitSum_le {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : digitSum b n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hb1 : 1 < b := by omega
      have hdef := Nat.digits_def' hb1 hn
      rw [digitSum, hdef, List.sum_cons]
      have hq : n / b < n := Nat.div_lt_self hn (by omega)
      have hle : digitSum b (n / b) ≤ n / b := ih (n / b) hq
      simp only [digitSum] at hle
      have hdiv : n = b * (n / b) + n % b := (Nat.div_add_mod n b).symm
      have h1 : n / b ≤ b * (n / b) := by
        have h2 : n / b * 1 ≤ n / b * b := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_comm (n / b) b] at h2
        simpa using h2
      omega

/-- A positive number has a positive base-`b` digit sum. -/
theorem digitSum_pos {b n : ℕ} (hb : 1 < b) (hn : 0 < n) : 0 < digitSum b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hdef := Nat.digits_def' hb hn
    rw [digitSum, hdef, List.sum_cons]
    rcases Nat.eq_zero_or_pos (n % b) with h | h
    · rcases Nat.eq_zero_or_pos (n / b) with hq0 | hqpos
      · have hdiv : n = b * (n / b) + n % b := (Nat.div_add_mod n b).symm
        rw [hq0, h] at hdiv
        simp at hdiv
        omega
      · have hqlt : n / b < n := Nat.div_lt_self hn (by omega)
        have ihq := ih (n / b) hqlt hqpos
        simp only [digitSum] at ihq
        omega
    · omega

/-- The digit sum is zero exactly at `n = 0`. -/
theorem digitSum_eq_zero_iff {b n : ℕ} (hb : 1 < b) : digitSum b n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    have := digitSum_pos hb (Nat.pos_of_ne_zero hn)
    omega
  · rintro rfl
    simp

/-- The digit sum equals one exactly at the powers of the base. -/
theorem digitSum_eq_one_iff {b n : ℕ} (hb : 2 ≤ b) :
    digitSum b n = 1 ↔ ∃ k : ℕ, n = b ^ k := by
  constructor
  · intro h
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases Nat.eq_zero_or_pos n with hn0 | hn
      · subst hn0; simp at h
      · have hb1 : 1 < b := by omega
        have hdef := Nat.digits_def' hb1 hn
        rw [digitSum, hdef, List.sum_cons] at h
        have hq : n / b < n := Nat.div_lt_self hn (by omega)
        rcases Nat.eq_zero_or_pos (n % b) with hr | hr
        · have hds : digitSum b (n / b) = 1 := by
            simp only [digitSum]; omega
          obtain ⟨k, hk⟩ := ih (n / b) hq hds
          refine ⟨k + 1, ?_⟩
          have hdiv : n = b * (n / b) + n % b := (Nat.div_add_mod n b).symm
          rw [hr, hk] at hdiv
          rw [pow_succ']
          exact hdiv
        · have hrem : n % b = 1 := by omega
          have hds : digitSum b (n / b) = 0 := by
            simp only [digitSum]; omega
          have hzero := (digitSum_eq_zero_iff hb1).mp hds
          refine ⟨0, ?_⟩
          have hdiv : n = b * (n / b) + n % b := (Nat.div_add_mod n b).symm
          rw [hzero, hrem] at hdiv
          simpa using hdiv
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => simpa using digitSum_lt_base (b := b) (n := 1) (by decide) (by omega)
    | succ k ih =>
      rw [pow_succ']
      have h := digitSum_mul_pow (b := b) (k := 1) (n := b ^ k) (by omega) (by positivity)
      rw [pow_one] at h
      rw [h, ih]

/-- The powers of the base have digit sum one. -/
theorem digitSum_pow (b k : ℕ) (hb : 2 ≤ b) : digitSum b (b ^ k) = 1 :=
  (digitSum_eq_one_iff hb).mpr ⟨k, rfl⟩

/-- Splitting off the last base-`b` digit: `digitSum b n = n % b + digitSum b (n / b)`. -/
theorem digitSum_eq_mod_add_div {b n : ℕ} (hb : 1 < b) (hn : 0 < n) :
    digitSum b n = n % b + digitSum b (n / b) := by
  rw [digitSum, Nat.digits_def' hb hn, List.sum_cons, digitSum]

/-- Adding one increases the digit sum by at most one. -/
theorem digitSum_succ_le {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    digitSum b (n + 1) ≤ digitSum b n + 1 := by
  have H : ∀ N : ℕ, ∀ m < N, digitSum b (m + 1) ≤ digitSum b m + 1 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro m hm
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · have hb1 : 1 < b := by omega
        have h : digitSum b 1 = 1 := digitSum_lt_base (by decide) hb1
        rw [h]; simp
      · have hb1 : 1 < b := by omega
        have hdecm : digitSum b m = m % b + digitSum b (m / b) :=
          digitSum_eq_mod_add_div hb1 hmpos
        have hdecm1 : digitSum b (m + 1) = (m + 1) % b + digitSum b ((m + 1) / b) :=
          digitSum_eq_mod_add_div hb1 (by omega)
        have hmodlt : m % b < b := Nat.mod_lt m (by omega)
        by_cases hr : m % b + 1 < b
        · have hmod : (m + 1) % b = m % b + 1 := by
            rw [Nat.add_mod, show (1 : ℕ) % b = 1 from Nat.mod_eq_of_lt (by omega)]
            exact Nat.mod_eq_of_lt hr
          have hdiv : (m + 1) / b = m / b := by
            have h1 : (1 : ℕ) % b = 1 := Nat.mod_eq_of_lt (by omega)
            have h2 : 1 / b = 0 := Nat.div_eq_of_lt (by omega : 1 < b)
            rw [Nat.add_div_eq_of_add_mod_lt (a := m) (b := 1) (c := b) (by rw [h1]; exact hr)]
            rw [h2, add_zero]
          rw [hdecm1, hmod, hdiv, hdecm]
          omega
        · have htag : m % b + 1 = b := by omega
          have hmod : (m + 1) % b = 0 := by
            rw [Nat.add_mod, show (1 : ℕ) % b = 1 from Nat.mod_eq_of_lt (by omega), htag, Nat.mod_self]
          have hdiv : (m + 1) / b = m / b + 1 := by
            have h1 : (1 : ℕ) % b = 1 := Nat.mod_eq_of_lt (by omega)
            have h2 : 1 / b = 0 := Nat.div_eq_of_lt (by omega : 1 < b)
            rw [Nat.add_div_eq_of_le_mod_add_mod (a := m) (b := 1) (c := b)
              (by rw [h1]; omega) (by omega)]
            rw [h2, add_zero]
          rw [hdecm1, hmod, zero_add, hdiv, hdecm]
          have hlt : m / b + 1 < N := by
            have h1 : m / b < m := Nat.div_lt_self hmpos (by omega)
            omega
          have ih' := ih (m / b + 1) hlt (m / b) (Nat.lt_succ_self _)
          omega
  exact H (n + 1) n (Nat.lt_succ_self n)

/-- The base-`b` digit sum is subadditive: `s_b(x + y) ≤ s_b(x) + s_b(y)`. -/
theorem digitSum_add_le {b : ℕ} (hb : 2 ≤ b) (x y : ℕ) :
    digitSum b (x + y) ≤ digitSum b x + digitSum b y := by
  have hmain : ∀ n, ∀ x y : ℕ, x + y = n →
      digitSum b (x + y) ≤ digitSum b x + digitSum b y := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x y hxy
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · simp [digitSum_zero]
      · rcases Nat.eq_zero_or_pos y with rfl | hy
        · simp [digitSum_zero]
        · have hb1 : 1 < b := by omega
          have hdecx := digitSum_eq_mod_add_div hb1 hx
          have hdecy := digitSum_eq_mod_add_div hb1 hy
          have hdecxy := digitSum_eq_mod_add_div hb1 (by omega : 0 < x + y)
          have hmodx : x % b < b := Nat.mod_lt x (by omega)
          have hmody : y % b < b := Nat.mod_lt y (by omega)
          have hltn : x / b + y / b < n := by
            have h1 : x / b < x := Nat.div_lt_self hx (by omega)
            have h2 : y / b ≤ y := Nat.div_le_self y b
            omega
          have ih' := ih (x / b + y / b) hltn (x / b) (y / b) rfl
          by_cases hlt : x % b + y % b < b
          · have hmod : (x + y) % b = x % b + y % b := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt hlt]
            have hdiv : (x + y) / b = x / b + y / b :=
              Nat.add_div_eq_of_add_mod_lt (a := x) (b := y) (c := b) hlt
            rw [hdecxy, hmod, hdiv, hdecx, hdecy]
            omega
          · have hge : b ≤ x % b + y % b := by omega
            have hmod : (x + y) % b = x % b + y % b - b := by
              rw [Nat.add_mod]
              rw [Nat.mod_eq_sub_mod hge]
              exact Nat.mod_eq_of_lt (by omega)
            have hdiv : (x + y) / b = x / b + y / b + 1 :=
              Nat.add_div_eq_of_le_mod_add_mod (a := x) (b := y) (c := b) hge (by omega)
            rw [hdecxy, hmod, hdiv, hdecx, hdecy]
            have hsucc := digitSum_succ_le hb (x / b + y / b)
            omega
  exact hmain (x + y) x y rfl

/-- `digitSum b (b * x) = digitSum b x` (appending one trailing zero). -/
theorem digitSum_mul_base {b x : ℕ} (hb : 1 < b) : digitSum b (b * x) = digitSum b x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [digitSum_zero]
  · have h := digitSum_mul_pow (b := b) (k := 1) (n := x) hb hx
    simpa using h

/-- For `r < b`, `digitSum b (m * r) ≤ digitSum b m * r`. -/
theorem digitSum_mul_le_of_lt {b m r : ℕ} (hb : 2 ≤ b) (hr : r < b) :
    digitSum b (m * r) ≤ digitSum b m * r := by
  induction r with
  | zero => simp [digitSum_zero]
  | succ r ih =>
      have hrb : r < b := by omega
      have hsplit : m * (r + 1) = m * r + m := by ring
      rw [hsplit]
      have hadd := digitSum_add_le hb (m * r) m
      have hih := ih hrb
      have hfin : digitSum b m * (r + 1) = digitSum b m * r + digitSum b m := by ring
      omega

/-- The base-`b` digit sum is submultiplicative: `s_b(m * n) ≤ s_b(m) * s_b(n)`. -/
theorem digitSum_mul_le {b : ℕ} (hb : 2 ≤ b) (m n : ℕ) :
    digitSum b (m * n) ≤ digitSum b m * digitSum b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [digitSum_zero]
    · have hb1 : 1 < b := by omega
      have hdecn := digitSum_eq_mod_add_div hb1 hn
      have hq : n / b < n := Nat.div_lt_self hn (by omega)
      have hmn : m * n = b * (m * (n / b)) + m * (n % b) := by
        conv_lhs => rw [← Nat.div_add_mod n b]
        ring
      rw [hmn]
      have hadd := digitSum_add_le hb (b * (m * (n / b))) (m * (n % b))
      have h1 : digitSum b (b * (m * (n / b))) = digitSum b (m * (n / b)) := digitSum_mul_base hb1
      have h2 : digitSum b (m * (n % b)) ≤ digitSum b m * (n % b) :=
        digitSum_mul_le_of_lt hb (Nat.mod_lt n (by omega))
      have h3 : digitSum b (m * (n / b)) ≤ digitSum b m * digitSum b (n / b) := ih (n / b) hq
      rw [h1] at hadd
      rw [hdecn]
      nlinarith

end GoldbachCircleToolkit.DigitSumKit
