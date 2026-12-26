/-
Copyright (c) 2026 PrussianBlueCN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Signed shifts with a periodic multiplier

We pair a finite sum of translates of `f` against `J (π x) * D x` on a
finite window. The multiplier changes under translation. Grouping the
shifts by their image under the additive homomorphism `π` keeps it exact.

* `energy_eq_sum_sq` expresses the signed correlation sum as a sum of
  squares. Both copies of the input vanish outside the original window.
* `pairing_sq_le` charges the squared test weights only on the translated
  window and the shift classes actually used.
* `pairing_sq_le_of_bounded` gives the corresponding uniform bound.

For shifts in one residue class the class count is one, even for a large
modulus. The target group can also be infinite. All sums are unnormalized.
Developed from PrussianBlueCN's work on short binary shifts.
-/

open Finset

namespace GoldbachCircleToolkit.ResidueShift

/-- A finite family of translations. Different indices may give the same shift. -/
structure Stencil (ι G : Type*) where
  support : Finset ι
  shift : ι → G
  weight : ι → ℝ

variable {ι G R : Type*} [AddCommGroup G] [AddCommGroup R]
variable [DecidableEq G] [DecidableEq R]

/-- Zero extension from a finite, possibly disconnected, window. -/
def restrictTo (W : Finset G) (D : G → ℝ) (x : G) : ℝ :=
  if x ∈ W then D x else 0

noncomputable section

/-- Correlation at displacement `h` with both arguments required to lie in `W`. -/
def correlation (W : Finset G) (D : G → ℝ) (h : G) : ℝ :=
  ∑ p ∈ W, D p * restrictTo W D (p + h)

variable (A : Stencil ι G) (W : Finset G) (π : G →+ R)

/-- Union of translates, counted without multiplicity. -/
def outputs : Finset G :=
  (W ×ˢ A.support).image fun z => z.1 + A.shift z.2

/-- Classes represented by the shifts, including shifts with zero weight. -/
def classes : Finset R := A.support.image fun i => π (A.shift i)

/-- The original pairing, with the multiplier evaluated at the input point. -/
def pairing (J : R → ℝ) (D f : G → ℝ) : ℝ :=
  ∑ p ∈ W, J (π p) * D p * ∑ i ∈ A.support, A.weight i * f (p + A.shift i)

/-- Contribution of the shifts with image `r` to the output at `x`. -/
def fiber (D : G → ℝ) (x : G) (r : R) : ℝ :=
  ∑ i ∈ A.support, if π (A.shift i) = r then
    A.weight i * restrictTo W D (x - A.shift i) else 0

/-- All ordered pairs in a common class contribute, including repeated shifts. -/
def energy (D : G → ℝ) : ℝ :=
  ∑ i ∈ A.support, ∑ j ∈ A.support,
    if π (A.shift i) = π (A.shift j) then
      A.weight i * A.weight j * correlation W D (A.shift i - A.shift j) else 0

omit [DecidableEq R] in
theorem sum_translate {i : ι} (hi : i ∈ A.support) (D f : G → ℝ) :
    (∑ p ∈ W, D p * f (p + A.shift i)) =
      ∑ x ∈ outputs A W, restrictTo W D (x - A.shift i) * f x := by
  let S := W.image fun p => p + A.shift i
  have hs : S ⊆ outputs A W := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨(p, i), mem_product.mpr ⟨hp, hi⟩, rfl⟩
  rw [← sum_subset hs (by
    intro x _ hx
    have h : x - A.shift i ∉ W := fun hp =>
      hx (mem_image.mpr ⟨_, hp, sub_add_cancel _ _⟩)
    simp [restrictTo, h])]
  unfold S
  rw [sum_image (by intro p _ y _ h; exact add_right_cancel h)]
  exact sum_congr rfl fun p hp => by simp [restrictTo, hp]

theorem pairing_eq_sum_fiber (J : R → ℝ) (D f : G → ℝ) :
    pairing A W π J D f =
      ∑ x ∈ outputs A W, ∑ r ∈ classes A π,
        J (π x - r) * f x * fiber A W π D x r := by
  have point (x : G) :
      (∑ r ∈ classes A π, J (π x - r) * f x * fiber A W π D x r) =
        ∑ i ∈ A.support,
          restrictTo W (fun p => J (π p) * D p) (x - A.shift i) * (A.weight i * f x) := by
    simp only [fiber, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_eq_single (π (A.shift i))]
    · rw [ite_eq_left rfl]
      unfold restrictTo
      split
      · simp only [map_sub]
        ring
      · ring
    · intro r _ hr
      rw [ite_eq_right (Ne.symm hr), mul_zero]
    · exact fun hn => (hn (mem_image_of_mem _ hi)).elim
  simp only [pairing, mul_sum, point]
  rw [sum_comm, sum_comm (s := outputs A W)]
  exact sum_congr rfl fun i hi =>
    sum_translate A W hi (fun p => J (π p) * D p) (fun x => A.weight i * f x)

theorem energy_eq_sum_sq (D : G → ℝ) :
    energy A W π D =
      ∑ x ∈ outputs A W, ∑ r ∈ classes A π, (fiber A W π D x r) ^ 2 := by
  have point (x : G) :
      (∑ r ∈ classes A π, (fiber A W π D x r) ^ 2) =
        ∑ i ∈ A.support, ∑ j ∈ A.support,
          if π (A.shift i) = π (A.shift j) then
            A.weight i * A.weight j *
              (restrictTo W D (x - A.shift i) * restrictTo W D (x - A.shift j))
          else 0 := by
    simp only [fiber, sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single (π (A.shift i))]
    · rw [ite_eq_left rfl]
      by_cases h : π (A.shift i) = π (A.shift j)
      · rw [ite_eq_left h, ite_eq_left h.symm]
        ring
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]
    · intro r _ hr
      rw [ite_eq_right (Ne.symm hr), zero_mul]
    · exact fun hn => (hn (mem_image_of_mem _ hi)).elim
  simp only [point, energy]
  rw [sum_comm (s := outputs A W)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := outputs A W)]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : π (A.shift i) = π (A.shift j)
  · simp only [ite_eq_left h, ← mul_sum, correlation]
    have hs := sum_translate A W hi D (fun x => restrictTo W D (x - A.shift j))
    simp only [add_sub_assoc] at hs
    rw [hs]
  · simp only [ite_eq_right h, sum_const_zero]

theorem energy_nonneg (D : G → ℝ) : 0 ≤ energy A W π D := by
  rw [energy_eq_sum_sq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- Cauchy on output points and occupied classes with the exact test weights. -/
theorem pairing_sq_le (J : R → ℝ) (D f : G → ℝ) :
    pairing A W π J D f ^ 2 ≤
      (∑ x ∈ outputs A W, ∑ r ∈ classes A π, (J (π x - r) * f x) ^ 2) *
        energy A W π D := by
  rw [pairing_eq_sum_fiber, energy_eq_sum_sq]
  simpa only [sum_product] using
    sum_mul_sq_le_sq_mul_sq (outputs A W ×ˢ classes A π)
      (fun z => J (π z.1 - z.2) * f z.1) (fun z => fiber A W π D z.1 z.2)

/-- No sign, size or normalization hypothesis is needed on the coefficients. -/
theorem pairing_sq_le_of_bounded (J : R → ℝ) (D f : G → ℝ) {B : ℝ}
    (hJ : ∀ r, |J r| ≤ 1) (hf : ∀ x ∈ outputs A W, |f x| ≤ B) :
    pairing A W π J D f ^ 2 ≤
      ((outputs A W).card : ℝ) * (classes A π).card * B ^ 2 * energy A W π D := by
  refine (pairing_sq_le A W π J D f).trans
    (mul_le_mul_of_nonneg_right ?_ (energy_nonneg A W π D))
  calc
    _ ≤ ∑ _x ∈ outputs A W, ∑ _r ∈ classes A π, B ^ 2 := by
      refine sum_le_sum fun x hx => sum_le_sum fun r _ => ?_
      have h : |J (π x - r) * f x| ≤ B := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hJ _)).trans (hf x hx)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by rw [sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul, mul_assoc]

end

end GoldbachCircleToolkit.ResidueShift
