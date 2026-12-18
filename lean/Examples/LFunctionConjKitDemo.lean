import GoldbachCircleToolkit.LFunctionConjKit

/-!
# Consumers of `LFunctionConjKit`

Four independent uses of conjugation symmetry for a real non-principal Dirichlet character mod `5`:

* `im_at_half`: `χ.LFunction` is real at `x = 1/2`, inside the critical strip.
* `im_at_three`: the same at `x = 3`, beyond the abscissa of convergence.
* `im_at_zero`: the same at `x = 0`.
* `conj_LFunction_half`: the conjugate of `χ.LFunction (1/2)` equals `χ.LFunction (1/2)`.

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.
-/

noncomputable section

open scoped ComplexConjugate

namespace GoldbachCircleToolkitExamples.LFunctionConjKitDemo

open GoldbachCircleToolkit.LFunctionConj

/-- Realness of `χ.LFunction` at `x = 1/2`: the analytically continued value in the critical
strip, where the naive `LSeries` is the junk value `0`. -/
theorem im_at_half (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    (hreal : ∀ a, (χ a).im = 0) : (χ.LFunction ((1 / 2 : ℝ) : ℂ)).im = 0 :=
  im_LFunction_ofReal_eq_zero χ hχ hreal (1 / 2)

/-- Realness of `χ.LFunction` at `x = 3`, in the half-plane of absolute convergence. -/
theorem im_at_three (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    (hreal : ∀ a, (χ a).im = 0) : (χ.LFunction (3 : ℂ)).im = 0 :=
  im_LFunction_ofReal_eq_zero χ hχ hreal 3

/-- Realness of `χ.LFunction` at `x = 0`. -/
theorem im_at_zero (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    (hreal : ∀ a, (χ a).im = 0) : (χ.LFunction (0 : ℂ)).im = 0 :=
  im_LFunction_ofReal_eq_zero χ hχ hreal 0

/-- The `conj` form in action: moving the conjugation from the value to the argument, then
removing it because `1 / 2` is real. -/
theorem conj_LFunction_half (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    (hreal : ∀ a, (χ a).im = 0) :
    conj (χ.LFunction ((1 / 2 : ℝ) : ℂ)) = χ.LFunction ((1 / 2 : ℝ) : ℂ) := by
  rw [LFunction_conj_apply χ hχ hreal, Complex.conj_ofReal]

end GoldbachCircleToolkitExamples.LFunctionConjKitDemo
