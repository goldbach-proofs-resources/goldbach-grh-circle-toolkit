# RoughPermutationMobiusKit

Original Lean formalization by `@Asaiuta`, contributed under Apache-2.0.

## Scope

The [module](../../lean/GoldbachCircleToolkit/RoughPermutationMobiusKit.lean)
formalizes the exact relationship between discrete Dickman smooth-permutation densities
and signed rough-permutation Möbius cycle-index sums:

- **Recurrences and bounds**: `discreteDickman` (`e_r(d)`) and `roughMobiusDensity` (`a_m(d)`),
  with `discreteDickman_ge_inv_factorial` (`1 / r! ≤ e_r(d)`), `discreteDickman_pos`,
  `discreteDickman_eq_one_of_le`, and `discreteDickman_le_one`.
- **Exact closed-form identity and universal negativity**:
  `discreteDickman_diff_eq_neg_div`, `sum_roughMobiusDensity_eq_discreteDickman`,
  `roughMobiusDensity_eq_neg_discreteDickman_div` (`a_m(d) = -e_{m - d - 1}(d) / m`),
  `roughMobiusDensity_le_neg_inv_mul_factorial`, and `perFibreDrift_strictly_neg`
  (`a_{n - d}(d) < 0` for all `1 ≤ d` with `2 * d + 1 ≤ n`).
- **Formal power series identities**: `roughMobiusSeries_eq_one_sub_X_mul`
  (`A_d(X) = (1 - X) * E_d(X)`) and `one_sub_X_mul_derivative_discreteDickmanSeries`
  (`(1 - X) * E_d'(X) = (1 - X ^ d) * E_d(X)`).

The [examples](../../lean/Examples/RoughPermutationMobiusKitDemo.lean)
instantiate the closed form at `(m, d) = (5, 1)`, strict negativity at `(6, 1)` and `(10, 2)`,
and the generating-series factorization at `d = 2`.

## Provenance and checks

Self-contained pure-Mathlib formalization; no external proof code was adapted.
Drafted with AI assistance and packaged for contribution by `@Asaiuta`.
Compilation and standard-axiom checks (`propext`, `Classical.choice`, `Quot.sound`)
are automated on Lean 4.36.0. No manual human proof review is claimed.
