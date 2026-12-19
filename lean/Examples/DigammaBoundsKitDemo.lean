import GoldbachCircleToolkit.DigammaBoundsKit

namespace GoldbachCircleToolkitExamples

open Complex

/-- The `s = 1` case of the digamma bound: `‖ψ(1)‖ ≤ γ + 4 + π² / 6`. -/
theorem digammaBoundsDemo :
    ‖Complex.digamma (1 : ℂ)‖ ≤
      Real.eulerMascheroniConstant + 4 + Real.pi ^ 2 / 6 * ‖(1 : ℂ)‖ :=
  GoldbachPsi.norm_digamma_le (by norm_num)

/-- The Euler product for `1 / Γ` at `s = 1`, in terms of the elementary factor
`weierstrassE1` from `ZetaCriticalLineHadamardKit`. -/
theorem invGammaProductDemo :
    1 / Complex.Gamma (1 : ℂ)
      = (1 : ℂ) * Complex.exp ((1 : ℂ) * ((Real.eulerMascheroniConstant : ℝ) : ℂ))
        * ∏' j : ℕ,
            ZetaZeroDensityFoundation.weierstrassE1 ((1 : ℂ) / (-(((j : ℂ) + 1)))) :=
  GoldbachPsi.inv_Gamma_eq_tprod (by norm_num)

end GoldbachCircleToolkitExamples
