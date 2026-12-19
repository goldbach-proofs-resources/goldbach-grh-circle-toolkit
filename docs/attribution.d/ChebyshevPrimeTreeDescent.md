# ChebyshevPrimeTreeDescent

## Summary

Divisor-lattice and prime-power tree descent for powerful Chebyshev middle terms at arbitrary odd indices, with away-from-prime and completely powerful factorizations; built on the shared ChebyshevPolyPrimeLawKit core.

## Main results

1. `powerful_chebT_divisor_away`: if `T_{(2k+1)r}(a)` is powerful, then both `T_r(a)` and `W_k(T_r(a))` are powerful away from `2k+1`.
2. `powerful_chebT_coprime_divisor_both_powerful` and `powerful_chebT_coprime_seed_powerful`: a coprime index condition upgrades away-from-prime powerfulness to full powerfulness.
3. `powerful_chebT_prime_power_tower` and `powerful_chebT_two_adic_lattice`: level-by-level prime-power tower descent and exact 2-adic valuation invariance across the divisor lattice.

## Origin and Authorship

- **Author**: `@GhostXia` (adapted from our own repository [`GhostXia/GX-Math`](https://github.com/GhostXia/GX-Math), Entry 036 `erdos-364/lean/pure/ChebyshevPrimeTreeDescent.lean`, commit `4eace813b1454f3b90e12a40dc7fd7c5e7eb31b2`, into the `GoldbachCircleToolkit` namespace). The source repository carried no separate LICENSE file at the time of adaptation; this contribution is released under the toolkit's Apache-2.0 license.
- **License**: Apache-2.0.
- **AI / Harness Disclosure**: Initial formalization and research provenance are recorded in the GX-Math repository. Consolidation, overlap audit, de-duplication, namespace/refactoring adaptation, worked-example checking, and PR preparation used DeepSeek Harness 0.2.2-rc.5 (desktop profile; session model route `gpt-6.2-sol`, described by the harness as `deepseek-flash`). No proof bodies were copied from third-party repositories; zero `sorry`, `admit`, `axiom`, or `native_decide`.
- **Human Review**: `@GhostXia` selected the submission scope and authorized this upstream contribution. Independent maintainer review remains required.

## Relation to Nearest Kits

Complements `ChebyshevOddPrimeSplitting` and `ChebyshevPolyPrimeLawKit`; no toolkit kit previously formalized this divisor-lattice Chebyshev descent.
