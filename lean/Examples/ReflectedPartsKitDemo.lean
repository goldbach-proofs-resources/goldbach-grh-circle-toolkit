import GoldbachCircleToolkit.ReflectedPartsKit

/-!
# Reflected summation and integration by parts

A linear ramp gives a discrete tail sum. A quadratic and an exponential
illustrate both boundary values on an arbitrary real interval.
-/

open Finset

namespace GoldbachCircleToolkit.ReflectedPartsDemo

open GoldbachCircleToolkit.ReflectedParts

theorem rampSumDemo (g : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ range n, g (n - i)) =
      n * g 0 + ∑ i ∈ range n, ((n - i : ℕ) : ℤ) * (g (i + 1) - g i) := by
  simpa using sum_reflected_sub_mul (fun i => (i : ℤ)) g n

theorem quadraticExpDemo (a b : ℝ) (hab : a ≤ b) :
    (∫ x in a..b, (2 * x) * Real.exp (a + b - x)) =
      b^2 * Real.exp a - a^2 * Real.exp b +
        ∫ x in a..b, (a + b - x)^2 * Real.exp x := by
  apply integral_reflected_deriv_mul (f := fun x => x^2) (g := Real.exp)
    (p := fun x => 2 * x) (q := Real.exp) hab
  · fun_prop
  · exact Real.continuous_exp.continuousOn
  · intro x _
    simpa [Pi.pow_def] using (hasDerivAt_id' x).pow 2
  · exact fun x _ => Real.hasDerivAt_exp x
  · exact (continuous_const.mul continuous_id).intervalIntegrable a b
  · exact Real.continuous_exp.intervalIntegrable a b

end GoldbachCircleToolkit.ReflectedPartsDemo
