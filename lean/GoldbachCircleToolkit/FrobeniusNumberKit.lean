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
# The Frobenius number of two coprime integers

For coprime `a, b ≥ 2` the largest natural number that is not of the form
`a * x + b * y` with `x, y : ℕ` is `a * b - a - b`, the Frobenius number of the
two-coin problem.  `frobenius_not_representable` shows that `a * b - a - b` is not
representable, `frobenius_representable_of_gt` that every larger number is, using
Mathlib's `Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le`, and `frobenius_number`
bundles the two into the `IsGreatest` characterisation.

*References:*
- [Wikipedia: Coin problem](https://en.wikipedia.org/wiki/Coin_problem)
-/

namespace GoldbachCircleToolkit.FrobeniusNumberKit

/-- For coprime `a, b ≥ 2`, `a * b - a - b` is not of the form `a * x + b * y` with
`x, y : ℕ`. -/
theorem frobenius_not_representable {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hcop : Nat.Coprime a b) :
    ¬ ∃ x y : ℕ, a * x + b * y = a * b - a - b := by
  rintro ⟨x, y, hxy⟩
  have hab : a + b ≤ a * b := by nlinarith
  have hshift : a * x + b * y + a + b = a * b := by omega
  have h' : a * (x + 1) + b * (y + 1) = a * b := by
    have e1 : a * (x + 1) = a * x + a := by ring
    have e2 : b * (y + 1) = b * y + b := by ring
    rw [e1, e2]; omega
  have hle : b * (y + 1) ≤ a * b := by omega
  have hle' : b * (y + 1) ≤ b * a := by rwa [Nat.mul_comm a b] at hle
  have hyle : y + 1 ≤ a := Nat.le_of_mul_le_mul_left hle' (by omega)
  have hxle : x + 1 ≤ b := by
    have h2 : a * (x + 1) ≤ a * b := by omega
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have hdvd : a ∣ b * (y + 1) := by
    have hsub : a * (b - (x + 1)) = a * b - a * (x + 1) := Nat.mul_sub_left_distrib a b (x+1)
    refine ⟨b - (x + 1), ?_⟩
    rw [hsub]
    omega
  have hdvd2 : a ∣ y + 1 := Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd
  have hy_eq : y + 1 = a := by
    obtain ⟨t, ht⟩ := hdvd2
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · rw [ht0] at ht; simp at ht
    · have : a ≤ a * t := Nat.le_mul_of_pos_right a htpos
      omega
  have hzero : a * (x + 1) = 0 := by
    rw [hy_eq] at h'
    rw [Nat.mul_comm b a] at h'
    omega
  have hpos : 0 < a * (x + 1) := by positivity
  omega

/-- Every `n > a * b - a - b` is of the form `a * x + b * y` with `x, y : ℕ` for coprime
`a, b ≥ 2`. -/
theorem frobenius_representable_of_gt {a b n : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hcop : Nat.Coprime a b) (hn : a * b - a - b < n) :
    ∃ x y : ℕ, a * x + b * y = n := by
  have h1 : a.pred = a - 1 := Nat.pred_eq_sub_one
  have h2 : b.pred = b - 1 := Nat.pred_eq_sub_one
  have hab : a + b ≤ a * b := by nlinarith
  have heq : (a - 1) * (b - 1) = a * b - a - b + 1 := by
    have e1 : (a - 1) * (b - 1) = (a - 1) * b - (a - 1) := by
      rw [Nat.mul_sub_left_distrib]; simp
    have e2 : (a - 1) * b = a * b - b := by
      rw [Nat.mul_comm (a - 1) b, Nat.mul_sub_left_distrib]
      rw [Nat.mul_comm b a]; simp
    rw [e1, e2]
    omega
  have hle : a.pred * b.pred ≤ n := by
    rw [h1, h2, heq]
    omega
  have hdvd : a.gcd b ∣ n := by
    rw [hcop.gcd_eq_one]
    exact one_dvd n
  obtain ⟨x, y, h⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le a b n hdvd hle
  exact ⟨x, y, by rwa [Nat.mul_comm x a, Nat.mul_comm y b] at h⟩

/-- The Frobenius number of coprime `a, b ≥ 2`: the greatest number not of the form
`a * x + b * y` (with `x, y : ℕ`) is `a * b - a - b`. -/
theorem frobenius_number {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hcop : Nat.Coprime a b) :
    IsGreatest {n : ℕ | ¬ ∃ x y : ℕ, a * x + b * y = n} (a * b - a - b) := by
  refine ⟨frobenius_not_representable ha hb hcop, ?_⟩
  intro n hn
  by_contra hle
  have hlt : a * b - a - b < n := by omega
  exact hn (frobenius_representable_of_gt ha hb hcop hlt)

end GoldbachCircleToolkit.FrobeniusNumberKit
