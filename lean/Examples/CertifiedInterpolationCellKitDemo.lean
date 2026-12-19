/-
Worked numerical instances for `GoldbachCircleToolkit.CertifiedInterpolation`: one concrete
instance per public theorem of `CertifiedInterpolationCellKit`, together with evaluations of
the public definitions.  Every statement is a Lean theorem checked by the kernel.
-/
import GoldbachCircleToolkit.CertifiedInterpolationCellKit

open scoped BigOperators
open Polynomial

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.CertifiedInterpolation

private theorem quartic_iteratedDeriv_four (z : ℝ) :
    iteratedDeriv 4 (fun v : ℝ => v ^ 4) z = 24 := by
  simp

private theorem quartic_fourth_deriv_bound :
    ∀ z ∈ Set.Icc (-1 : ℝ) 2, |iteratedDeriv 4 (fun v : ℝ => v ^ 4) z| ≤ 24 := by
  intro z _
  rw [quartic_iteratedDeriv_four]
  norm_num

private theorem erase_one_pair : ({0, 1} : Finset ℝ).erase 1 = {0} := by
  ext x
  by_cases h : x = 1
  · subst h
    simp
  · simp [Finset.mem_erase, h]

private theorem interpolate_sq_half :
    (Lagrange.interpolate ({0, 1} : Finset ℝ) id (fun x : ℝ => x ^ 2)).eval (1 / 2) =
      (1 / 2 : ℝ) := by
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  simp only [eval_mul, eval_C]
  norm_num [Finset.sum_insert, Finset.sum_singleton, Lagrange.basis_pair_right,
    Lagrange.basisDivisor]

/-- `interp4` at the node `0`: `interp4 2 3 5 7 0 = 3`. -/
theorem interp4ZeroDemo : interp4 2 3 5 7 0 = 3 := by
  norm_num [interp4]

/-- `interp4` at the node `1`: `interp4 2 3 5 7 1 = 5`. -/
theorem interp4OneDemo : interp4 2 3 5 7 1 = 5 := by
  norm_num [interp4]

/-- Left control value at the samples `0, 2, 2, 0`: `7/3`. -/
theorem controlLeftDemo : controlLeft 0 2 2 0 = 7 / 3 := by
  norm_num [controlLeft]

/-- Right control value at the samples `0, 2, 2, 0`: `7/3`. -/
theorem controlRightDemo : controlRight 0 2 2 0 = 7 / 3 := by
  norm_num [controlRight]

/-- `interpolatePhase` on the singleton node `0`: every weight is `1` and the phase is `1`. -/
theorem interpolatePhaseDemo :
    interpolatePhase ({0} : Finset ℝ) 1 0 = 1 := by
  simp [interpolatePhase, weight, Lagrange.basis,
    GoldbachCircleToolkit.PhasePerturbation.phase]

/-- `interpolant_bound` at `a = 0`, `b = 2`, `c = 2`, `d = 0`, `M = 7/3`, `t = 1/2`. -/
theorem interpolantBoundDemo :
    interp4 0 2 2 0 (1 / 2 : ℝ) ≤ (7 / 3 : ℝ) := by
  refine interpolant_bound (a := 0) (b := 2) (c := 2) (d := 0) (t := (1 / 2 : ℝ))
    (M := 7 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · norm_num [controlLeft]
  · norm_num [controlRight]

/-- `interpolant_error` for `f z = z ^ 4`, `K = 24`, `t = 1/2`, where
`f (-1) = 1`, `f 0 = 0`, `f 1 = 1`, `f 2 = 16`. -/
theorem interpolantErrorDemo :
    |(1 / 2 : ℝ) ^ 4 - interp4 1 0 1 16 (1 / 2)| ≤ (9 / 16 : ℝ) := by
  have h := interpolant_error (f := fun z : ℝ => z ^ 4) (by fun_prop)
    (t := (1 / 2 : ℝ)) (K := 24) (by norm_num) (by norm_num) quartic_fourth_deriv_bound
  norm_num at h ⊢
  exact h

/-- `upper_on_cell` for `f z = z ^ 4` with the exact samples `1, 0, 1, 16`, `ε = 0`,
`K = 24`, `M = 1`, `t = 1/2`. -/
theorem upperOnCellDemo :
    (1 / 2 : ℝ) ^ 4 ≤ 1 + (9 / 16 : ℝ) := by
  have h := upper_on_cell (f := fun z : ℝ => z ^ 4) (by fun_prop)
    (a := 1) (b := 0) (c := 1) (d := 16) (ε := 0) (K := 24) (M := 1) (t := (1 / 2 : ℝ))
    (ht₀ := by norm_num) (ht₁ := by norm_num)
    (ha := by norm_num) (hb := by norm_num) (hc := by norm_num) (hd := by norm_num)
    (hbM := by norm_num) (hcM := by norm_num)
    (hlM := by norm_num [controlLeft]) (hrM := by norm_num [controlRight])
    (hK := quartic_fourth_deriv_bound)
  norm_num at h ⊢

/-- `real_interpolation_error` for `s = {0, 1}`, `f x = x ^ 2`, `B = 2`, `x = 1/2`:
the interpolant has value `1/2`, so `|1/4 - 1/2| ≤ 1/4`. -/
theorem realInterpolationErrorDemo :
    |(1 / 4 : ℝ) - (1 / 2 : ℝ)| ≤ (1 / 4 : ℝ) := by
  have hB : ∀ y : ℝ,
      |iteratedDeriv ({0, 1} : Finset ℝ).card (fun x : ℝ => x ^ 2) y| ≤ 2 := by
    intro y
    rw [show ({0, 1} : Finset ℝ).card = 2 by norm_num]
    rw [show iteratedDeriv 2 (fun x : ℝ => x ^ 2) y = 2 by simp]
    norm_num
  have h := real_interpolation_error (s := ({0, 1} : Finset ℝ))
    (f := fun x : ℝ => x ^ 2) (B := 2) (by fun_prop) hB (x := 1 / 2)
  rw [interpolate_sq_half] at h
  norm_num [Finset.prod_insert, Finset.prod_singleton] at h
  norm_num at h ⊢

/-- `weight_eq_product` at `s = {0, 1}`, `y = 1`, `x = 1/2`. -/
theorem weightEqProductDemo :
    weight ({0, 1} : Finset ℝ) 1 (1 / 2) = (1 / 2 : ℝ) := by
  rw [weight_eq_product, erase_one_pair]
  norm_num [Finset.prod_singleton]

/-- `phase_interpolation_error` at `s = {0, 1}`, `a = 1`, `x = 1/2`:
the error is at most `2 * (1^2 / 2!) * (1/2 * 1/2) = 1/4`. -/
theorem phaseInterpolationErrorDemo :
    ‖GoldbachCircleToolkit.PhasePerturbation.phase (1 / 2 : ℝ) -
        interpolatePhase ({0, 1} : Finset ℝ) 1 (1 / 2)‖ ≤ (1 / 4 : ℝ) := by
  have h := phase_interpolation_error ({0, 1} : Finset ℝ) 1 (1 / 2)
  norm_num [Finset.prod_insert, Finset.prod_singleton] at h
  norm_num at h ⊢
  exact h

end GoldbachCircleToolkitExamples
