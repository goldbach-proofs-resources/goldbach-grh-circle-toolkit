/- Copyright (c) 2027 StudyingFather. Released under Apache-2.0. -/
import GoldbachCircleToolkit.FiniteJumpChainRuleKit

open MeasureTheory
open GoldbachCircleToolkit.FiniteJump

namespace GoldbachCircleToolkit.FiniteJumpChainRuleKitDemo

/-- A test function sees the derivative of the indicator of phase `c` as the
weighted difference of the two indicators of that phase at the traces. -/
theorem phase_indicator (D : Context) (hr : D.Rule Complex.re) (hi : D.Rule Complex.im)
    (c : ℂ) (f : ℂ → ℝ) (hf : Test D.O f) :
    (∫ z in {z | D.u z = c}, fderiv ℝ f z D.v) =
      -(∫ z, D.d z * ((if D.a z = c then (1 : ℝ) else 0) -
          (if D.b z = c then 1 else 0)) * f z ∂D.μ) := by
  classical
  have hm : MeasurableSet {z | D.u z = c} := D.hu.meas (measurableSet_singleton c)
  rw [← integral_indicator hm]
  have h := Context.chain_rule hr hi (fun x => if x = c then 1 else 0) f hf
  simpa only [Context.jump, Set.indicator, Set.mem_ofPred_eq, ite_mul, one_mul, zero_mul] using h

end GoldbachCircleToolkit.FiniteJumpChainRuleKitDemo
