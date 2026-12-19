/-
Copyright (c) 2026 Moskaunia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.GammaVerticalModulusKit

open Real Complex
open GoldbachCircleToolkit.GammaVerticalModulus

namespace GoldbachCircleToolkitExamples

/-- The modulus of `Γ(iw)` on the imaginary axis. -/
theorem gammaVerticalImaginaryAxisDemo (w : ℝ) (hw : w ≠ 0) :
    ‖Complex.Gamma ((w : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / (|w| * Real.sinh (Real.pi * |w|)) :=
  by rw [norm_Gamma_I_sq w hw, ← mul_sinh_pi_eq_abs w]

/-- The modulus of `Γ(1 - it)` on the vertical line `Re = 1`. -/
theorem gammaVerticalOneSubDemo (t : ℝ) (ht : t ≠ 0) :
    ‖Complex.Gamma (1 - (t : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi * |t| / Real.sinh (Real.pi * |t|) :=
  norm_Gamma_one_sub_I_sq t ht

/-- The two exact moduli on the vertical lines `Re = ±1/2`. -/
theorem gammaVerticalHalfLinesDemo (z : ℝ) :
    ‖Complex.Gamma ((1 : ℂ) / 2 + (z : ℂ) * Complex.I)‖ ^ 2 =
        Real.pi / Real.cosh (Real.pi * z) ∧
      ‖Complex.Gamma (-(1 : ℂ) / 2 + (z : ℂ) * Complex.I)‖ ^ 2 =
        Real.pi / ((1 / 4 + z ^ 2) * Real.cosh (Real.pi * z)) :=
  ⟨norm_Gamma_half_add_I_sq z, norm_Gamma_neg_half_add_I_sq z⟩

/-- The two square-root bounds used in the Mellin–Barnes majorant. -/
theorem gammaVerticalSqrtEstimatesDemo (t w : ℝ) :
    Real.sqrt (|t| / Real.sinh (Real.pi * |t|)) ≤
        Real.sqrt 2 * Real.sqrt (1 + |t|) * Real.exp (-(Real.pi * |t| / 2)) ∧
      Real.sqrt (|w| * Real.sinh (Real.pi * |w|)) ≤
        Real.sqrt |w| * Real.exp (Real.pi * |w| / 2) :=
  ⟨sqrt_abs_div_sinh_le t, sqrt_abs_mul_sinh_le w⟩

/-- The phase is nonpositive, and on `r > 0`, `t > 0` it equals `-t`. -/
theorem gammaVerticalPhaseDemo (r t : ℝ) (hr : 0 < r) (ht : 0 < t) :
    |2 * r + t| / 2 - |t| / 2 - |r + t| ≤ 0 ∧
      |2 * r + t| / 2 - |t| / 2 - |r + t| = -t :=
  ⟨phi_nonpos r t, phi_eq_pos hr.le ht⟩

end GoldbachCircleToolkitExamples
