/-
Copyright (c) 2026 TsumiKazu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Units of the golden quadratic order with unit complement

Let `G = QuadraticAlgebra ℤ 1 1 = ℤ[φ]`, where `φ² = 1 + φ`.  This module proves:

* `norm_mk`: the norm of `a + bφ` is `a² + a b - b²`;
* `isUnit_iff_norm`: an element of `G` is a unit exactly when its norm is `1` or `-1`;
* private witness lemmas (`unit_*`, `six_units_with_unit_complement`) give explicit
  inverses showing that the six listed elements and their complements `1 - u` are units;
* `classification`: the complete iff classification

  `IsUnit u ∧ IsUnit (1 - u) ↔ u ∈ {-1 + φ, -φ, φ, 1 - φ, 1 + φ, 2 - φ}`.

The forward direction writes the two unit conditions as four norm-sign cases.  In each
case the norm equation forces a linear relation between the coordinates, and the
remaining integer quadratic equation has only the six solutions listed above.

This is a standalone elementary algebra tool.  It needs only `Mathlib` and has no
dependence on a particular conjecture, task definition, or finite certificate.
-/

namespace GoldbachCircleToolkit
namespace GoldenUnits


open QuadraticAlgebra

abbrev G := QuadraticAlgebra ℤ 1 1

/-- If the norm `a² + a b - b²` is `1`, then `a + bφ` is a unit with inverse `a + b - bφ`. -/
private theorem isUnit_of_norm_one {a b : ℤ} (h : a * a + a * b - b * b = 1) : IsUnit (⟨a, b⟩ : G) := by
  rw [isUnit_iff_exists_inv]
  refine ⟨⟨a + b, -b⟩, ?_⟩
  ext <;> simp <;> nlinarith

/-- If the norm `a² + a b - b²` is `-1`, then `a + bφ` is a unit with inverse `-(a + b) + bφ`. -/
private theorem isUnit_of_norm_neg_one {a b : ℤ} (h : a * a + a * b - b * b = -1) :
    IsUnit (⟨a, b⟩ : G) := by
  rw [isUnit_iff_exists_inv]
  refine ⟨⟨-(a + b), b⟩, ?_⟩
  ext <;> simp <;> nlinarith

private theorem unit_neg_one_one : IsUnit (⟨-1, 1⟩ : G) :=
  isUnit_of_norm_neg_one (by norm_num)

private theorem unit_zero_neg_one : IsUnit (⟨0, -1⟩ : G) :=
  isUnit_of_norm_neg_one (by norm_num)

private theorem unit_zero_one : IsUnit (⟨0, 1⟩ : G) :=
  isUnit_of_norm_neg_one (by norm_num)

private theorem unit_one_neg_one : IsUnit (⟨1, -1⟩ : G) :=
  isUnit_of_norm_neg_one (by norm_num)

private theorem unit_one_one : IsUnit (⟨1, 1⟩ : G) :=
  isUnit_of_norm_one (by norm_num)

private theorem unit_two_neg_one : IsUnit (⟨2, -1⟩ : G) :=
  isUnit_of_norm_one (by norm_num)

/-- The six units `u` whose complement `1 - u` is again a unit. -/
private theorem six_units_with_unit_complement :
    (IsUnit (⟨-1, 1⟩ : G) ∧ IsUnit (1 - ⟨-1, 1⟩ : G)) ∧
    (IsUnit (⟨0, -1⟩ : G) ∧ IsUnit (1 - ⟨0, -1⟩ : G)) ∧
    (IsUnit (⟨0, 1⟩ : G) ∧ IsUnit (1 - ⟨0, 1⟩ : G)) ∧
    (IsUnit (⟨1, -1⟩ : G) ∧ IsUnit (1 - ⟨1, -1⟩ : G)) ∧
    (IsUnit (⟨1, 1⟩ : G) ∧ IsUnit (1 - ⟨1, 1⟩ : G)) ∧
    (IsUnit (⟨2, -1⟩ : G) ∧ IsUnit (1 - ⟨2, -1⟩ : G)) := by
  refine ⟨⟨unit_neg_one_one, ?_⟩, ⟨unit_zero_neg_one, ?_⟩, ⟨unit_zero_one, ?_⟩,
    ⟨unit_one_neg_one, ?_⟩, ⟨unit_one_one, ?_⟩, ⟨unit_two_neg_one, ?_⟩⟩
  · have : (1 - (⟨-1, 1⟩ : G)) = ⟨2, -1⟩ := by ext <;> simp
    rw [this]; exact unit_two_neg_one
  · have : (1 - (⟨0, -1⟩ : G)) = ⟨1, 1⟩ := by ext <;> simp
    rw [this]; exact unit_one_one
  · have : (1 - (⟨0, 1⟩ : G)) = ⟨1, -1⟩ := by ext <;> simp
    rw [this]; exact unit_one_neg_one
  · have : (1 - (⟨1, -1⟩ : G)) = ⟨0, 1⟩ := by ext <;> simp
    rw [this]; exact unit_zero_one
  · have : (1 - (⟨1, 1⟩ : G)) = ⟨0, -1⟩ := by ext <;> simp
    rw [this]; exact unit_zero_neg_one
  · have : (1 - (⟨2, -1⟩ : G)) = ⟨-1, 1⟩ := by ext <;> simp
    rw [this]; exact unit_neg_one_one

/-! ### Unit criterion via the norm

`N(a + bφ) = a² + a b - b²`; an element is a unit exactly when its norm is `±1`. -/

theorem norm_mk (a b : ℤ) :
    QuadraticAlgebra.norm (⟨a, b⟩ : G) = a * a + a * b - b * b := by
  rw [QuadraticAlgebra.norm_def]
  simp

/-- A unit of `ℤ[φ]` has norm `±1`. -/
private theorem norm_eq_pm_one_of_isUnit {u : G} (hu : IsUnit u) :
    QuadraticAlgebra.norm u = 1 ∨ QuadraticAlgebra.norm u = -1 :=
  Int.isUnit_iff.mp (hu.map QuadraticAlgebra.norm)

/-- An element of `ℤ[φ]` whose norm is `±1` is a unit. -/
private theorem isUnit_of_norm {u : G}
    (hu : QuadraticAlgebra.norm u = 1 ∨ QuadraticAlgebra.norm u = -1) : IsUnit u := by
  rcases u with ⟨a, b⟩
  rw [norm_mk] at hu
  rcases hu with h | h
  · exact isUnit_of_norm_one h
  · exact isUnit_of_norm_neg_one h

/-- Unit criterion for the golden ring: `u` is a unit iff its norm is `±1`. -/
theorem isUnit_iff_norm {u : G} :
    IsUnit u ↔ QuadraticAlgebra.norm u = 1 ∨ QuadraticAlgebra.norm u = -1 :=
  ⟨norm_eq_pm_one_of_isUnit, isUnit_of_norm⟩

/-- Complete classification: the units `u` of `ℤ[φ]` whose complement `1 - u` is also a unit. -/
theorem classification (u : G) :
    (IsUnit u ∧ IsUnit (1 - u)) ↔
      (u = ⟨-1, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨1, -1⟩ ∨ u = ⟨1, 1⟩ ∨ u = ⟨2, -1⟩) := by
  constructor
  · rintro ⟨hu, h1u⟩
    rcases u with ⟨a, b⟩
    rw [isUnit_iff_norm] at hu h1u
    rw [norm_mk] at hu
    have h1 : QuadraticAlgebra.norm (1 - (⟨a, b⟩ : G))
        = a * a + a * b - b * b + 1 - 2 * a - b := by
      rw [QuadraticAlgebra.norm_def]
      simp
      ring
    rw [h1] at h1u
    rcases hu with hu | hu <;> rcases h1u with hd | hd
    · -- norm 1 and complement norm 1: 2a + b = 1 -> 5a² - 5a + 2 = 0, no integer solution
      have hb : b = 1 - 2 * a := by linarith
      subst hb
      have h5 : (5 : ℤ) ∣ 2 := ⟨-(a * a - a), by nlinarith⟩
      norm_num at h5
    · -- norm 1 and complement norm -1: 2a + b = 3 -> (a-1)(a-2) = 0
      have hb : b = 3 - 2 * a := by linarith
      subst hb
      have hq : (a - 1) * (a - 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp hq with h | h
      · have ha : a = 1 := by linarith
        subst ha
        decide
      · have ha : a = 2 := by linarith
        subst ha
        decide
    · -- norm -1 and complement norm 1: 2a + b = -1 -> a(a+1) = 0
      have hb : b = -1 - 2 * a := by linarith
      subst hb
      have hq : a * (a + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hq with h | h
      · have ha : a = 0 := h
        subst ha
        decide
      · have ha : a = -1 := by linarith
        subst ha
        decide
    · -- norm -1 and complement norm -1: 2a + b = 1 -> a(a-1) = 0
      have hb : b = 1 - 2 * a := by linarith
      subst hb
      have hq : a * (a - 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hq with h | h
      · have ha : a = 0 := h
        subst ha
        decide
      · have ha : a = 1 := by linarith
        subst ha
        decide
  · rintro (h | h | h | h | h | h) <;> subst h
    · exact six_units_with_unit_complement.1
    · exact six_units_with_unit_complement.2.1
    · exact six_units_with_unit_complement.2.2.1
    · exact six_units_with_unit_complement.2.2.2.1
    · exact six_units_with_unit_complement.2.2.2.2.1
    · exact six_units_with_unit_complement.2.2.2.2.2

end GoldenUnits
end GoldbachCircleToolkit
