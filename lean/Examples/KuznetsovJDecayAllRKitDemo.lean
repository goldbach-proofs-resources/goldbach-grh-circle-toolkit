import GoldbachCircleToolkit.KuznetsovJDecayAllRKit

/-!
# Worked example for `KuznetsovJDecayAllRKit`

Concrete instances of the two estimates at a spectral parameter below `1`, where the
`1 ≤ r` form of `KuznetsovJDecayKit` does not apply.  The module proves both estimates for
every `0 < r`; they are stated for an arbitrary positive argument and an arbitrary
continuous weight, so only the shape is instantiated here.
-/

namespace GoldbachCircleToolkitExamples

open MeasureTheory Set
open GoldbachCircleToolkit.KuznetsovBesselTransforms
open GoldbachCircleToolkit.BesselJDecayAllR

/-- `norm_besselJ_maass_difference_div_sinh_le_all_r` at `r = 1/2` and `x = 1`. -/
theorem norm_besselJ_maass_difference_div_sinh_le_all_rDemo :
    ‖Complex.besselJ ((2 * (1 / 2 : ℝ) : ℝ) * Complex.I) ((1 : ℝ) : ℂ) -
        Complex.besselJ ((-(2 * (1 / 2 : ℝ)) : ℝ) * Complex.I) ((1 : ℝ) : ℂ)‖ /
      (2 * Real.sinh (Real.pi * (1 / 2))) ≤
      Real.exp (((1 : ℝ) / 2) ^ 2) *
        √(Real.cosh (Real.pi * (1 / 2)) /
          (Real.pi * (1 / 2) * Real.sinh (Real.pi * (1 / 2)))) :=
  norm_besselJ_maass_difference_div_sinh_le_all_r (r := 1 / 2) (x := 1)
    (by norm_num) (by norm_num)

/-- `norm_maassJTransform_le_spectral_all_r` at `r = 1/2`, on the window `[1, 2]`, with
the constant weight `φ = 1`. -/
theorem norm_maassJTransform_le_spectral_all_rDemo :
    ‖maassJTransform (1 / 2) (by norm_num) (fun _ => (1 : ℂ)) 1 2‖ ≤
      (Real.pi * Real.exp (((2 : ℝ) / 2) ^ 2) *
        √(Real.cosh (Real.pi * (1 / 2)) /
          (Real.pi * (1 / 2) * Real.sinh (Real.pi * (1 / 2)))) / 1) *
        ∫ _x in Icc (1 : ℝ) 2, ‖(1 : ℂ)‖ :=
  norm_maassJTransform_le_spectral_all_r (r := 1 / 2) (a := 1) (b := 2)
    (by norm_num) (by norm_num) (by norm_num) continuous_const

end GoldbachCircleToolkitExamples
