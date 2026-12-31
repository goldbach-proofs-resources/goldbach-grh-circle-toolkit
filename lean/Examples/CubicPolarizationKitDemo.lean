/-
ZanyDReam with OpenAI Codex. Apache-2.0.
-/

import GoldbachCircleToolkit.CubicPolarizationKit
import Mathlib.Data.ZMod.Basic

/-! # Worked examples of cubic coefficients and polarization -/

namespace GoldbachCircleToolkitExamples.CubicPolarizationKit

open GoldbachCircleToolkit.CubicPolarization Polynomial

/-- For an integral arc tangent to 1, the cubic coefficients of
`3 p² + 5 p³ + X⁴ H` are exactly the integers congruent to 5 modulo 6. -/
theorem integral_arcDemo (H : ℤ[X]) (c : ℤ) :
    (∃ p : ℤ[X], (p.coeff 0 = 0 ∧ p.coeff 1 = 1) ∧
      (C 3 * p * p + C 5 * p * p * p + X ^ 4 * H).coeff 3 = c) ↔
      6 ∣ c - 5 := by
  let B : Unit → Unit → ℤ := fun _ _ => 3
  let T : Unit → Unit → Unit → ℤ := fun _ _ _ => 5
  let v : Unit → ℤ := fun _ => 1
  have hr : polarRow B v = fun _ => 6 := by
    funext i
    simp [polarRow, B, v]
  have hc : cubicValue T v = 5 := by simp [cubicValue, T, v]
  have ha := attainable_cubic_iff B T v H c
  rw [hr, hc, Set.range_const, Ideal.mem_span_singleton] at ha
  rw [← ha]
  constructor
  · rintro ⟨p, hp, he⟩
    exact ⟨fun _ => p, fun _ => hp, by simpa [arcPolynomial, B, T] using he⟩
  · rintro ⟨z, hz, he⟩
    exact ⟨z (), hz (), by simpa [arcPolynomial, B, T] using he⟩

/-- In characteristic two the tangent 1 is in the radical of the polar form
of the square, although the quadratic coefficient equals 1. -/
theorem square_in_characteristic_twoDemo (p : (ZMod 2)[X])
    (hp : p.coeff 0 = 0 ∧ p.coeff 1 = 1) :
    (p * p).coeff 2 = 1 ∧ (p * p).coeff 3 = 0 := by
  let B : Unit → Unit → ZMod 2 := fun _ _ => 1
  let T : Unit → Unit → Unit → ZMod 2 := fun _ _ _ => 0
  let v : Unit → ZMod 2 := fun _ => 1
  have hr (i : Unit) : polarRow B v i = 0 := by
    simp [polarRow, B, v, show (1 : ZMod 2) + 1 = 0 by decide]
  have h₂ := (arc_coefficients B T v (fun _ => p) 0 (fun _ => hp)).1
  have h₃ := (radical_iff_fixed_cubic B T v 0).mp hr (fun _ => p) (fun _ => hp)
  simpa [arcPolynomial, B, T, v, cubicValue] using And.intro h₂ h₃

/-- A commutative, possibly nonassociative algebra with vanishing cubes and
injective doubling satisfies the Jacobi identity for its multiplication. -/
theorem jacobiDemo {R : Type*} [NonUnitalNonAssocCommRing R]
    (hd : ∀ a : R, 2 • a = 0 → a = 0) (hcube : ∀ a : R, a * (a * a) = 0) (x y z : R) :
    x * (y * z) + y * (z * x) + z * (x * y) = 0 := by
  apply cyclic_sum_eq_zero (fun a b c : R => a * (b * c)) _ _ _ _ hd hcube x y z
  · intros
    rw [add_mul]
  · intros
    rw [add_mul, mul_add]
  · intros
    rw [mul_add, mul_add]
  · intro a b c
    rw [mul_comm b c]

end GoldbachCircleToolkitExamples.CubicPolarizationKit
