/-
Copyright (c) 2026 Moskaunia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.HexCycleKit

open GoldbachCircleToolkit.HexCycle

namespace GoldbachCircleToolkitExamples

/-- The trace identity, with an arbitrary finite index type and real matrix and vector. -/
theorem hexCycleTraceDemo {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    Matrix.trace ((A + Matrix.vecMulVec x x) ^ 3)
      = Z A + J x + 3 * (v A x + z x * w A x) :=
  trace_cube_add_rankOne A x

/-- The variance identity, with an arbitrary finite index type and real data. -/
theorem hexCycleVarianceDemo {α : Type*} [Fintype α] (L : α → ℝ) (B : ℝ) :
    ∑ t, (L t - B) ^ 2
      = (∑ t, (L t) ^ 2) - (Fintype.card α : ℝ) * B ^ 2
        + 2 * B * ((Fintype.card α : ℝ) * B - ∑ t, L t) :=
  variance_identity L B

/-- A concrete instance of the variance identity on two points. -/
theorem hexCycleVarianceTwoPoints :
    (∑ t : Fin 2, ((fun _ : Fin 2 => (1 : ℝ)) t - 1 / 2) ^ 2)
      = (∑ t : Fin 2, ((fun _ : Fin 2 => (1 : ℝ)) t) ^ 2)
        - (Fintype.card (Fin 2) : ℝ) * (1 / 2) ^ 2
        + 2 * (1 / 2) *
          ((Fintype.card (Fin 2) : ℝ) * (1 / 2) - ∑ t : Fin 2, (fun _ : Fin 2 => (1 : ℝ)) t) := by
  rw [variance_identity]

end GoldbachCircleToolkitExamples
