/-
Copyright (c) 2026 Goldbach Proofs Third-Party Resources Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked examples for MellinInverseBasicKit: the pole Riesz kernel as an inverse Mellin
transform, vertical integrability of its transform, and the half-line integrability criteria.
-/
import GoldbachCircleToolkit.MellinInverseBasicKit

open Complex MeasureTheory Set
open GoldbachCircleToolkit.MellinInverseBasic

namespace GoldbachCircleToolkit.MellinInverseBasicDemo

/-- The pole Riesz kernel inverts `1 / ((s - 1) s (s + 1))` on the line `Re s = 2`. At
`y = 1 / 10` the closed form `poleRieszKernel_inv` gives `x / 2 - 1 + 1 / (2 x)` with `x = 10`,
that is `81 / 20`. -/
theorem mellinInverseBasicDemo :
    mellinInv 2 (fun s : ℂ => 1 / ((s - 1) * s * (s + 1))) (1 / 10) = ((81 / 20 : ℝ) : ℂ) := by
  rw [poleRiesz_mellinInv (by norm_num) (by norm_num), poleRieszKernel_inv (by norm_num)]
  norm_num

/-- `1 / ((s - 1) s (s + 1))` is vertically integrable on the line `Re s = 2`. -/
theorem poleRieszVerticalDemo :
    VerticalIntegrable (fun s : ℂ => 1 / ((s - 1) * s * (s + 1))) 2 :=
  poleRiesz_verticalIntegrable (by norm_num)

/-- The real-exponent criterion on `Ioi 1`: `x ↦ x * x ^ (-3)` is integrable, since
`|x| ≤ 1 * x ^ 1` there and `1 + 1 < 3`. -/
theorem integrableOnIoiDemo : IntegrableOn (fun x : ℝ => x * x ^ (-(3 : ℝ))) (Ioi 1) :=
  integrableOn_Ioi_mul_rpow_neg_of_abs_le (c := 1) (B := 1) (a := 1) (s := 3) (by norm_num)
    (by norm_num) (measurable_id : Measurable (id : ℝ → ℝ))
    (fun x hx => by rw [Real.rpow_one, one_mul, abs_of_pos (zero_lt_one.trans hx)])

/-- The complex-exponent criterion on `Ioi 1`: `x ↦ x ^ 2 * x ^ (-5)` is integrable, since
`‖x ^ 2‖ ≤ 1 * x ^ 2` there and `2 + 1 < 5`. -/
theorem integrableOnIoiCpowDemo :
    IntegrableOn (fun x : ℝ => ((x : ℝ) ^ 2 : ℂ) * (x : ℂ) ^ (-(5 : ℂ))) (Ioi 1) := by
  refine integrableOn_Ioi_mul_cpow_of_norm_le (c := 1) (B := 1) (a := 2) (s := 5) (by norm_num)
    (by norm_num) ?_ ?_
  · exact (by fun_prop : Continuous (fun x : ℝ => ((x : ℝ) ^ 2 : ℂ))).measurable
  · intro x _
    simp

/-- The real criterion with a constant function: `x ↦ x ^ (-5 / 2)` is integrable on `Ioi 2`
(here `a = 0`, `B = 1`, `s = 5 / 2`). -/
theorem integrableOnIoiPowerDemo : IntegrableOn (fun x : ℝ => x ^ (-(5 / 2 : ℝ))) (Ioi 2) := by
  have h := integrableOn_Ioi_mul_rpow_neg_of_abs_le (c := 2) (B := 1) (a := 0) (s := 5 / 2)
    (by norm_num) (by norm_num) (measurable_const : Measurable (fun _ : ℝ => (1 : ℝ)))
    (fun x _ => by simp)
  simpa using h

end GoldbachCircleToolkit.MellinInverseBasicDemo
