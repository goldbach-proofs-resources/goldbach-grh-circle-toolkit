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
# Divisibility properties of integer Pythagorean triples

For an integer Pythagorean triple `x² + y² = z²`, the product of the two legs is
divisible by `12` (and hence by `3` and `4`), the area `x * y / 2` is divisible
by `6`, and `x * y * z` is divisible by `5`. The first family is derived from
Mathlib's `PythagoreanTriple.classification` and finite checks in `ZMod 2` and
`ZMod 3`; the factor `5` is checked in `ZMod 5` using the defining equation.
The statements are classical, and the proofs are contained in this module.

*References:*
- [Wikipedia: Pythagorean triple](https://en.wikipedia.org/wiki/Pythagorean_triple)
- [Mathlib: `PythagoreanTriple`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/PythagoreanTriples.lean)
-/

namespace GoldbachCircleToolkit.PythagoreanDivisibility

private lemma three_dvd_param (m n : ℤ) :
    (3 : ℤ) ∣ m * n * (m ^ 2 - n ^ 2) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (m * n * (m ^ 2 - n ^ 2)) 3).mp
  have h : ∀ a b : ZMod 3, a * b * (a ^ 2 - b ^ 2) = 0 := by decide
  simpa using h (m : ZMod 3) (n : ZMod 3)

private lemma two_dvd_param (m n : ℤ) :
    (2 : ℤ) ∣ m * n * (m ^ 2 - n ^ 2) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (m * n * (m ^ 2 - n ^ 2)) 2).mp
  have h : ∀ a b : ZMod 2, a * b * (a ^ 2 - b ^ 2) = 0 := by decide
  simpa using h (m : ZMod 2) (n : ZMod 2)

private lemma six_dvd_param (m n : ℤ) :
    (6 : ℤ) ∣ m * n * (m ^ 2 - n ^ 2) := by
  have hcop : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  exact hcop.mul_dvd (two_dvd_param m n) (three_dvd_param m n)

private lemma twelve_dvd_param (m n : ℤ) :
    (12 : ℤ) ∣ 2 * m * n * (m ^ 2 - n ^ 2) := by
  rcases six_dvd_param m n with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  rw [show 2 * m * n * (m ^ 2 - n ^ 2) = 2 * (m * n * (m ^ 2 - n ^ 2)) by ring, hq]
  ring

/-- In an integer Pythagorean triple `x² + y² = z²`, the product of the two legs is
divisible by `12`. -/
theorem twelve_dvd_mul {x y z : ℤ} (h : PythagoreanTriple x y z) :
    (12 : ℤ) ∣ x * y := by
  rw [PythagoreanTriple.classification] at h
  obtain ⟨k, m, n, hxy, hz⟩ := h
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases twelve_dvd_param m n with ⟨q, hq⟩
    refine ⟨k * k * q, ?_⟩
    rw [show k * (m ^ 2 - n ^ 2) * (k * (2 * m * n)) =
      k * k * (2 * m * n * (m ^ 2 - n ^ 2)) by ring, hq]
    ring
  · rcases twelve_dvd_param m n with ⟨q, hq⟩
    refine ⟨k * k * q, ?_⟩
    rw [show k * (2 * m * n) * (k * (m ^ 2 - n ^ 2)) =
      k * k * (2 * m * n * (m ^ 2 - n ^ 2)) by ring, hq]
    ring

/-- In an integer Pythagorean triple `x² + y² = z²`, the product of the two legs is
divisible by `3`. -/
theorem three_dvd_mul {x y z : ℤ} (h : PythagoreanTriple x y z) :
    (3 : ℤ) ∣ x * y :=
  dvd_trans (show (3 : ℤ) ∣ 12 by norm_num) (twelve_dvd_mul h)

/-- In an integer Pythagorean triple `x² + y² = z²`, the product of the two legs is
divisible by `4`. -/
theorem four_dvd_mul {x y z : ℤ} (h : PythagoreanTriple x y z) :
    (4 : ℤ) ∣ x * y :=
  dvd_trans (show (4 : ℤ) ∣ 12 by norm_num) (twelve_dvd_mul h)

/-- The area of an integer Pythagorean triple, `x * y / 2`, is divisible by `6`. -/
theorem six_dvd_area {x y z : ℤ} (h : PythagoreanTriple x y z) :
    (6 : ℤ) ∣ x * y / 2 := by
  rcases twelve_dvd_mul h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [hk]
  exact Int.ediv_eq_of_eq_mul_right (by norm_num) (by ring)

/-- In an integer Pythagorean triple `x² + y² = z²`, the product of all three sides is
divisible by `5`. -/
theorem five_dvd_prod {x y z : ℤ} (h : PythagoreanTriple x y z) :
    (5 : ℤ) ∣ x * y * z := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (x * y * z) 5).mp
  have hmod : (x : ZMod 5) ^ 2 + (y : ZMod 5) ^ 2 = (z : ZMod 5) ^ 2 := by
    have := congrArg (fun t : ℤ => (t : ZMod 5)) h.eq
    simpa [pow_two] using this
  have huniv : ∀ a b c : ZMod 5, a ^ 2 + b ^ 2 = c ^ 2 → a * b * c = 0 := by decide
  have hzero : (x : ZMod 5) * (y : ZMod 5) * (z : ZMod 5) = 0 :=
    huniv _ _ _ hmod
  simpa using hzero

end GoldbachCircleToolkit.PythagoreanDivisibility
