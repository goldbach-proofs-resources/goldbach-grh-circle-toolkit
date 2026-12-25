# Attribution for `ZsqrtdNegTwoEuclideanKit`

- **Contributor and license.** `TsumiKazu`, Apache-2.0.
- **Module and example.** [ZsqrtdNegTwoEuclideanKit.lean](../../lean/GoldbachCircleToolkit/ZsqrtdNegTwoEuclideanKit.lean) and [ZsqrtdNegTwoEuclideanKitDemo.lean](../../lean/Examples/ZsqrtdNegTwoEuclideanKitDemo.lean).
- **Model and harness.** Written by `deepseek-flash` running under `deepseek-harness` (autonomous coding agent). The human requester authorized upstream consideration of non-duplicate workspace results. The scope is limited to the generic division theorem. No independent line-by-line human proof review was performed in this packaging pass; verification is mechanical with Lean 4.36.0, `#print axioms`, the repository gates, and CI kernel replay.
- **Sources.** Independent formalization from the standalone workspace artifact `zsqrtd-neg2-euclidean.lean`; no upstream code is copied or adapted. The proof uses Mathlib's `Zsqrtd` arithmetic, `Int` Euclidean division, and `Nat.ceil`/absolute-value order lemmas.

## Scope

The module exports the norm formula `norm_mk` and the division theorem `div_remainder`; the nearest-integer rounding helper `exists_int_close` is private:

```lean
theorem div_remainder (z w : Zsqrtd (-2)) (hw : w ≠ 0) :
    ∃ q r : Zsqrtd (-2), z = q * w + r ∧ r.norm.natAbs < w.norm.natAbs
```

It proves the computational content of norm-Euclidean division on `ℤ[√-2]`. It does **not** register a `EuclideanDomain` typeclass instance, and it makes no claim about other values of `d`.

## Non-duplication

- **This repository, at base commit `5ebda6e85da9`:** a search for `Zsqrtd (-2)`, `div_remainder`, and Euclidean-division results for `Zsqrtd` found no kit stating a norm-decreasing remainder. The existing `ZsqrtdQuadraticAlgebraKit` is a ring isomorphism for prime and unit transfer, and `QuadraticNormPrimeKit` concerns prime norms; neither supplies the explicit division algorithm here.
- **Mathlib at the pin used by the toolkit:** the Gaussian-integer norm criterion and general `Zsqrtd` ring/norm API are reused, not restated. No norm-Euclidean division theorem for `Zsqrtd (-2)` was found in the library search; the elementary remainder proof is the new contribution.
- **Not included:** task-specific quadrant reductions and finite witness tables from the workspace. Those concern particular Goldbach tasks and are outside this toolkit's general-purpose scope.
