# Attribution for `QuadraticInertPrimeKit`

- **Contributor and license.** `TsumiKazu`, Apache-2.0.
- **Module and example.** [QuadraticInertPrimeKit.lean](../../lean/GoldbachCircleToolkit/QuadraticInertPrimeKit.lean) and [QuadraticInertPrimeKitDemo.lean](../../lean/Examples/QuadraticInertPrimeKitDemo.lean).
- **Model and harness.** Written by **`deepseek-flash`** running under **`deepseek-harness`** (autonomous coding agent). Human review covered: the statement shape, the `ZMod p` base-change reduction, and the decision to use the `IsField` structure projection instead of constructing typeclass instances. Verification was done mechanically (pinned Lean `4.36.0` + `#print axioms` + the repository's gates); no step was accepted on the model's word alone.
- **Sources.** The argument is the standard base change for a quadratic order: push the order along `ℤ → ZMod p`, identify the kernel with the principal ideal `(p)`, and use that the base-changed algebra is a field exactly when the discriminant is not a square modulo `p`. The per-coordinate computation of `QuadraticAlgebra.mapRingHom` used here (`mapRingHom_re_apply`, `mapRingHom_im_apply`, `mapRingHom_eq_zero_iff`) is proved from the definition; Mathlib states `norm_mapRingHom` and `trace_mapRingHom` but not the coordinate pair.

## Non-duplication (checked 2026-12-12)

- **Mathlib, `QuadraticAlgebra`:** there is **no** primality result for `QuadraticAlgebra` at all — searching `Mathlib/Algebra/QuadraticAlgebra/**` for `Prime|Irreducible` returns only a single `import` line, and a repository-wide search for `QuadraticAlgebra.*Prime` returns nothing. The merged sibling module `QuadraticNormPrimeKit` handles the `norm = p` branch; neither it nor Mathlib covers the `p`-inert branch.
- **Mathlib, Gaussian integers (overlap, but only for `ℤ[i]`):** `Mathlib/NumberTheory/Zsqrtd/QuadraticReciprocity.lean` has
  - `prime_of_nat_prime_of_mod_four_eq_three : p.Prime → p % 4 = 3 → Prime (p : ℤ[i])`,
  - `prime_iff_mod_four_eq_three_of_nat_prime : Prime (p : ℤ[i]) ↔ p % 4 = 3`,

  and `Mathlib/NumberTheory/Zsqrtd/GaussianInt.lean` has `sq_add_sq_of_nat_prime_of_not_irreducible`. For `ℤ[i]` the hypothesis `discr = -4` is not a square modulo `p` is **equivalent** to `p % 4 = 3`, so in that single order this module specialises to the Mathlib statement; it adds nothing there. Its content is the passage to an **arbitrary** quadratic order `QuadraticAlgebra ℤ a b`, for which Mathlib has no such principle and no factorization instance.
- **This repository:** `ArithmeticDivisorConstantsKit` contains a Gaussian-only `private` lemma `gaussianInt_prime_of_norm_prime` (a `norm = p` statement, `private`, and not transferable to other orders). It does not cover this module's branch and cannot be imported.
- **Scope note.** This module is *not* a proof of the quadrant Goldbach statements: it supplies the prime-element side of those reductions, and its `p = 2` case is deliberately excluded (the field criterion `isField_iff_not_isSquare_discr` needs `2 ≠ 0` in `ZMod p`).
