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

import Mathlib.Data.Finset.NatDivisors
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Filtered divisor sums and complementary-divisor reindexing

Elementary identities on finite divisor sums, for weights in any additive commutative
monoid:

* `sum_divisors_filter_dvd`: `∑ e ∈ M.divisors, (if d ∣ e then f e else 0) =
  ∑ t ∈ (M / d).divisors, f (d * t)` for `M ≠ 0` and `d ∣ M`;
* `Nat.sum_div_divisors`: `∑ t ∈ N.divisors, g (N / t) = ∑ t ∈ N.divisors, g t`
  (the complementary-divisor involution, reused from Mathlib);
* `sum_divisors_filter_dvd_div`: `∑ e ∈ M.divisors, (if l ∣ e then f (M / e) else 0) =
  ∑ t ∈ (M / l).divisors, f t` for `M ≠ 0` and `l ∣ M`.

* `sum_divisors_mul_of_coprime` splits a divisor sum over a coprime product
  into a double sum with arbitrary weights.

The identities are pure reindexings of finite sums; they use Mathlib's
`Nat.divisors`, `Nat.div_dvd_div_iff_right`, `Nat.sum_div_divisors`, `Nat.mul_div_cancel'` and
`Nat.div_div_eq_div_mul`.

*References:*
- [Wikipedia: Divisor](https://en.wikipedia.org/wiki/Divisor)
-/

namespace GoldbachCircleToolkit.DivisorFilterReindexKit

/-- Reindexing a divisor sum filtered by divisibility: for `M ≠ 0` and `d ∣ M`,
summing over the divisors of `M` that are multiples of `d` is summing `f (d * t)` over
`t ∣ M / d`.  (The range-based analogue is
`GoldbachCircleToolkit.CoprimeExponentialSum.sum_range_filter_dvd`.) -/
theorem sum_divisors_filter_dvd {A : Type*} [AddCommMonoid A] {M d : ℕ} (hM : M ≠ 0) (hd : d ∣ M) (f : ℕ → A) :
    ∑ e ∈ M.divisors, (if d ∣ e then f e else 0) = ∑ t ∈ (M / d).divisors, f (d * t) := by
  classical
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hM (zero_dvd_iff.mp hd)
  have hprod : d * (M / d) = M := Nat.mul_div_cancel' hd
  have hMd0 : M / d ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact hM hprod.symm
  rw [← Finset.sum_filter]
  have hEq : M.divisors.filter (fun e => d ∣ e) = (M / d).divisors.image (fun t => d * t) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨heM, _⟩, hde⟩
      refine ⟨e / d, ⟨?_, hMd0⟩, Nat.mul_div_cancel' hde⟩
      exact (Nat.div_dvd_div_iff_right hde hd).mpr heM
    · rintro ⟨t, ⟨htd, _⟩, rfl⟩
      refine ⟨⟨?_, hM⟩, dvd_mul_right d t⟩
      rw [← hprod]
      exact mul_dvd_mul_left d htd
  rw [hEq]
  rw [Finset.sum_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) h

/-- The complement version: for `M ≠ 0` and `l ∣ M`, the sum over divisors of `M` that are
multiples of `l`, with weight `f (M / e)`, equals the full divisor sum of `M / l`. -/
theorem sum_divisors_filter_dvd_div {A : Type*} [AddCommMonoid A] {M l : ℕ} (hM : M ≠ 0) (hl : l ∣ M) (f : ℕ → A) :
    ∑ e ∈ M.divisors, (if l ∣ e then f (M / e) else 0) = ∑ t ∈ (M / l).divisors, f t := by
  rw [sum_divisors_filter_dvd hM hl (fun e => f (M / e))]
  simpa only [Nat.div_div_eq_div_mul] using Nat.sum_div_divisors (M / l) f

/-- For coprime `a, b` the divisors of `a * b` are the products `e * t` with `e ∣ a` and `t ∣ b`:
`∑ d ∈ (a * b).divisors, f d = ∑ e ∈ a.divisors, ∑ t ∈ b.divisors, f (e * t)`.
  For a multiplicative `f` this yields
`GoldbachCircleToolkit.SelbergSieve.sum_divisors_mul_of_coprime` (the product of the two
divisor sums); here `f` is an arbitrary weight and the right-hand side is the double sum. -/
theorem sum_divisors_mul_of_coprime {A : Type*} [AddCommMonoid A] {a b : ℕ}
    (hab : Nat.Coprime a b) (f : ℕ → A) :
    ∑ d ∈ (a * b).divisors, f d = ∑ e ∈ a.divisors, ∑ t ∈ b.divisors, f (e * t) := by
  classical
  rw [hab.divisors_mul, Finset.sum_map]
  change ∑ x ∈ (a.divisors ×ˢ b.divisors).attach, f (x.val.1 * x.val.2) = _
  have h := Finset.sum_attach (s := a.divisors ×ˢ b.divisors)
    (f := fun p : ℕ × ℕ => f (p.1 * p.2))
  rw [h, Finset.sum_product]

end GoldbachCircleToolkit.DivisorFilterReindexKit
