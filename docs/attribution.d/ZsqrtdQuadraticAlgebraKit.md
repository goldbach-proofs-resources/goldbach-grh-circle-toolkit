# Attribution for `ZsqrtdQuadraticAlgebraKit`

- **Contributor and license.** `TsumiKazu`, Apache-2.0.
- **Module and example.** [ZsqrtdQuadraticAlgebraKit.lean](../../lean/GoldbachCircleToolkit/ZsqrtdQuadraticAlgebraKit.lean) and [ZsqrtdQuadraticAlgebraKitDemo.lean](../../lean/Examples/ZsqrtdQuadraticAlgebraKitDemo.lean).
- **Model and harness.** Written by **`deepseek-flash`** running under **`deepseek-harness`** (autonomous coding agent). Human review covered the statement shape and the decision to ship only the encoding bridge (leaving the task-side reductions out, see the scope note). Verification was mechanical: pinned Lean `4.36.0`, `#print axioms`, the repository gates, and `pr-auto-gate`'s kernel replay. No step was accepted on the model's word alone.
- **Sources.** No upstream code is adapted. The module is a direct transcription of the definition of `Zsqrtd` multiplication (`Zsqrtd.re_mul`, `Zsqrtd.im_mul`) onto the `QuadraticAlgebra` coordinate formulas; Mathlib's `QuadraticAlgebra.re_mul` / `im_mul` are `@[simp]` and close the multiplications. Transfer of primality (`MulEquiv.prime_iff`), irreducibility (`MulEquiv.irreducible_iff`) and unit-ness (`IsUnit.map`) are Mathlib's own `MulEquiv` API applied to the constructed equivalence.

## Non-duplication (checked 2026-12-12)

- **Mathlib, the encoding relation:** searching the whole library for `Zsqrtd` together with `QuadraticAlgebra` returns **no** match, so no equivalence, and hence no transfer lemma, exists between the two encodings. The two structures are independently developed (`Mathlib/NumberTheory/Zsqrtd/*` and `Mathlib/Algebra/QuadraticAlgebra/*`); the prime-norm criteria `QuadraticNormPrimeKit` and `QuadraticInertPrimeKit` live on the `QuadraticAlgebra` side and were unusable for `Zsqrtd`-encoded statements before this module.
- **This repository:** no existing kit mentions `QuadraticAlgebra` at all (`main_guard`/`pr-auto-gate` G4 reports `near_dups = []`). The pre-existing Gaussian development (`ArithmeticDivisorConstantsKit`) works directly with `GaussianInt`, which is a *third* structure, not `Zsqrtd` and not `QuadraticAlgebra`; it therefore does not subsume this bridge.
- **`Zsqrtd`-specific facts already in Mathlib** (`Zsqrtd.norm_def`, `Zsqrtd.re_mul`, `Zsqrtd.im_mul`, the `ℤ√d` order instances) are reused, not restated.

## Scope note

This module is deliberately **only** the encoding bridge: it states no number-theoretic theorem of its own. The task-side reductions it was originally used for (quadrant ternary-from-binary statements for specific orders) are statements *about particular Goldbach problems*, so per `CONTRIBUTING.md` §1 they belong to `docs/attempts/` rather than `lean/`, and are not part of this PR.
