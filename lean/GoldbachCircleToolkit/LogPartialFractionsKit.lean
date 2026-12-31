import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Definite integrals with two separated linear poles. -/

namespace GoldbachCircleToolkit.LogPartialFractions
open Set

/-- Evaluate the partial-fraction integral on an interval avoiding both poles. -/
theorem integral_inv_mul_sub {a c b : ℝ} (ha : 0 < a) (hac : a ≤ c) (hcb : c < b) :
    (∫ u in a..c, 1 / (u * (b-u))) =
      ((Real.log c - Real.log (b-c)) - (Real.log a - Real.log (b-a))) / b := by
  have hb : 0 < b := by linarith
  let F (u : ℝ) := (Real.log u - Real.log (b-u)) / b
  have hDeriv (u : ℝ) (hu : u ∈ Icc a c) :
      HasDerivAt F (1 / (u * (b-u))) u := by
    have hu0 : 0 < u := lt_of_lt_of_le ha hu.1
    have hbu : 0 < b - u := by linarith [hu.2]
    have h1 := Real.hasDerivAt_log hu0.ne'
    have h2 : HasDerivAt (fun x : ℝ => Real.log (b-x)) ((b-u)⁻¹ * (0-1)) u :=
      (Real.hasDerivAt_log hbu.ne').comp u ((hasDerivAt_const u b).sub (hasDerivAt_id u))
    convert (h1.sub h2).div_const b using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun u : ℝ => 1 / (u * (b-u))) (Icc a c) := by
    apply continuousOn_const.div (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
    intro u hu
    have h1 : 0 < u := lt_of_lt_of_le ha hu.1
    have h2 : 0 < b-u := by linarith [hu.2]
    exact (mul_pos h1 h2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hDeriv u (by rwa [uIcc_of_le hac] at hu))
    (hcont.intervalIntegrable_of_Icc hac)]
  dsimp [F]
  ring

end GoldbachCircleToolkit.LogPartialFractions
