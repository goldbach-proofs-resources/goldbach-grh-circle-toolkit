# TwoRootSelbergLocalKit

Original Lean formalization by `@Asaiuta`, contributed under Apache-2.0.

## Scope

The [module](../../lean/GoldbachCircleToolkit/TwoRootSelbergLocalKit.lean)
provides elementary sieve infrastructure for two linear forms and truncated Euler products:

- **Exact two-linear-form root count**: `two_linear_form_root_count` classifies the exact
  number of roots in `ZMod ℓ` of `(p₀ + q * k) * (q₀ - m * k) = 0` under `q * q₀ + m * p₀ = N`
  and `ℓ ∤ q` (`ℓ`, `1`, or `2` according to divisibility of `m` and `N` by `ℓ`).
- **Local Selberg factor comparisons**: `replace_one_factor_lower`,
  `odd_prime_two_root_local_ratio`, and `iterate_local_replacements`.
- **Uniform Rankin–Markov truncated Euler-product bounds**: `powerset_prod_eq_prod_one_add`,
  `powerset_rankin_moment_eq_prod`, `euler_truncation_tail_markov`,
  `euler_truncation_lower_bound`, and `euler_truncation_ratio_lower_bound`.

The [examples](../../lean/Examples/TwoRootSelbergLocalKitDemo.lean)
instantiate the root count modulo `5`, the odd-prime ratio at `p = 5`, and the Rankin–Markov
truncation bound on `{2, 3}` with `D = 5`.

## Provenance and checks

Self-contained pure-Mathlib formalization; no external proof code was adapted.
Drafted with AI assistance and packaged for contribution by `@Asaiuta`.
Compilation and standard-axiom checks (`propext`, `Classical.choice`, `Quot.sound`)
are automated on Lean 4.36.0. No manual human proof review is claimed.
