/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import GoldbachCircleToolkit.NeumannBootstrapKit

/-!
# Examples for NeumannBootstrapKit

Concrete 2-coordinate application of `residual_contraction` and
`one_step_coordinate_bootstrap`, together with the rational tilt witness `z = 7 / 10`.
-/

open GoldbachCircleToolkit.NeumannBootstrap

namespace GoldbachCircleToolkit.NeumannBootstrapDemo

/-- Concrete 2-coordinate diagonally scaled system `(I + E) b = b₀` with
`E = [[0, 1/2], [1/2, 0]]`, `b₀ = (3/2, 3/2)`, `b = (1, 1)`, and contraction
factor `ρ = 1/2`: illustrates both `residual_contraction` and
`one_step_coordinate_bootstrap`. -/
theorem twoCoordBootstrapDemo :
    let D : Fin 2 → ℝ := fun _ => 1
    let E : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else (1 / 2 : ℝ)
    let b : Fin 2 → ℝ := fun _ => 1
    let b0 : Fin 2 → ℝ := fun _ => 3 / 2
    ((1 - (1 / 2 : ℝ)) * Real.sqrt (∑ q : Fin 2, D q * (b q - b0 q) ^ 2) ≤
      Real.sqrt (∑ q : Fin 2, D q * (firstIterate D E b0 q) ^ 2)) ∧
    (|b 0| ≤ |b0 0| + |firstIterate D E b0 0| +
      (Real.sqrt (∑ r : Fin 2, (normalizedOp D E 0 r) ^ 2) /
        (Real.sqrt (D 0) * (1 - (1 / 2 : ℝ)))) *
        Real.sqrt (∑ r : Fin 2, D r * (firstIterate D E b0 r) ^ 2)) := by
  intro D E b b0
  have hD : ∀ q : Fin 2, 0 < D q := fun _ => by norm_num [D]
  have hsys : ∀ q : Fin 2, D q * b q + ∑ r : Fin 2, E q r * b r = D q * b0 q := by
    intro q
    fin_cases q <;> norm_num [D, E, b, b0, Fin.sum_univ_two]
  have hM : ∀ x : Fin 2 → ℝ,
      ∑ q : Fin 2, (∑ r : Fin 2, normalizedOp D E q r * x r) ^ 2 ≤
        (1 / 2 : ℝ) ^ 2 * ∑ r : Fin 2, (x r) ^ 2 := by
    intro x
    simp only [Fin.sum_univ_two, normalizedOp, D, E]
    norm_num
    ring_nf
    exact le_rfl
  exact ⟨residual_contraction D E b b0 hD hsys hM (by norm_num),
    one_step_coordinate_bootstrap D E b b0 hD hsys hM (by norm_num) (by norm_num) 0⟩

/-- Rational witness `z = 7 / 10` certifying `√2 - 3 / 2 < -857 / 10000`. -/
theorem tiltWitnessDemo : Real.sqrt 2 - 3 / 2 < -(857 / 10000 : ℝ) :=
  lt_of_le_of_lt (tiltExponent_ge_sqrt_two_sub (by norm_num : (0 : ℝ) < 7 / 10))
    tiltExponent_seven_tenths_lt

end GoldbachCircleToolkit.NeumannBootstrapDemo
