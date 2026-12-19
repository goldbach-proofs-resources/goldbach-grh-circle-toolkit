/-
Copyright (c) 2026 zhaojianqing93. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.CollisionEntropyUncertaintyKit

open GoldbachCircleToolkit.CollisionEntropyUncertainty

namespace GoldbachCircleToolkitExamples

/-- Rényi-2 collision energy upper bound under multiplicative fiber multiplicity ceiling. -/
theorem collisionEntropyDemo_upper (A B : Finset ℕ) (pX pY : ℕ → ℝ) (d_max : ℕ)
    (hA : ∀ x ∈ A, 0 < x) (hB : ∀ y ∈ B, 0 < y)
    (hd : ∀ z : ℕ, z ≠ 0 → mulRepCount A B z ≤ d_max) :
    ∑ z ∈ mulSupport A B, (mulConv A B pX pY z) ^ 2 ≤
      (d_max : ℝ) * (∑ x ∈ A, (pX x) ^ 2) * (∑ y ∈ B, (pY y) ^ 2) :=
  renyi2_collision_mul_le A B pX pY d_max hA hB hd

/-- Two-sided Rényi-2 collision entropy inequality under multiplicative folding. -/
theorem collisionEntropyDemo_twoSided (A B : Finset ℕ) (pX pY : ℕ → ℝ) (d_max : ℕ)
    (hd_pos : 0 < d_max)
    (hA : ∀ x ∈ A, 0 < x) (hB : ∀ y ∈ B, 0 < y)
    (hpX : ∀ x ∈ A, 0 ≤ pX x) (hpY : ∀ y ∈ B, 0 ≤ pY y)
    (hEX : 0 < ∑ x ∈ A, (pX x) ^ 2) (hEY : 0 < ∑ y ∈ B, (pY y) ^ 2)
    (hd : ∀ z : ℕ, z ≠ 0 → mulRepCount A B z ≤ d_max) :
    let EX := ∑ x ∈ A, (pX x) ^ 2
    let EY := ∑ y ∈ B, (pY y) ^ 2
    let EXY := ∑ z ∈ mulSupport A B, (mulConv A B pX pY z) ^ 2
    (-Real.log EX) + (-Real.log EY) - Real.log (d_max : ℝ) ≤ -Real.log EXY ∧
      -Real.log EXY ≤ (-Real.log EX) + (-Real.log EY) :=
  renyi2_entropy_mul_bounds A B pX pY d_max hd_pos hA hB hpX hpY hEX hEY hd

end GoldbachCircleToolkitExamples
