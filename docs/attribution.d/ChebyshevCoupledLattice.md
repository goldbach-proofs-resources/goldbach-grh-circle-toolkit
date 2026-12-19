# ChebyshevCoupledLattice

## Summary

Endpoint and middle-term coupled divisor-lattice theorems for consecutive powerful triples (T_m(a)-1, T_m(a), T_m(a)+1), including exact endpoint factorization and defect-prime descent; built on the shared ChebyshevPolyPrimeLawKit core.

## Main results

1. `chebT_odd_sub_one_eq_mul_sq` and `chebT_odd_add_one_eq_mul_sq`: `T_{2k+1}(y) ± 1 = (y ± 1) * S_k(y)^2` or `R_k(y)^2`.
2. `powerful_triple_divisor_projection`: if three consecutive values around `T_m(a)` are powerful, the triple around `T_r(a)` is powerful away from the outer prime.
3. `powerful_triple_coprime_divisor_descent` and `powerful_triple_defect_prime_dvd_quotient`: coprime collapse and defect-prime quotient descent for coupled triples.

## Origin and Authorship

- **Author**: `@GhostXia` (adapted from our own repository [`GhostXia/GX-Math`](https://github.com/GhostXia/GX-Math), Entry 037 `erdos-364/lean/pure/ChebyshevCoupledLattice.lean`, commit `4eace813b1454f3b90e12a40dc7fd7c5e7eb31b2`, into the `GoldbachCircleToolkit` namespace). The source repository carried no separate LICENSE file at the time of adaptation; this contribution is released under the toolkit's Apache-2.0 license.
- **License**: Apache-2.0.
- **AI / Harness Disclosure**: Initial formalization and research provenance are recorded in the GX-Math repository. Consolidation, overlap audit, de-duplication, namespace/refactoring adaptation, worked-example checking, and PR preparation used DeepSeek Harness 0.2.2-rc.5 (desktop profile; session model route `gpt-6.2-sol`, described by the harness as `deepseek-flash`). No proof bodies were copied from third-party repositories; zero `sorry`, `admit`, `axiom`, or `native_decide`.
- **Human Review**: `@GhostXia` selected the submission scope and authorized this upstream contribution. Independent maintainer review remains required.

## Relation to Nearest Kits

Shares core Chebyshev infrastructure with `ChebyshevPolyPrimeLawKit` and the other new Chebyshev modules, but adds new endpoint square-factorization (`S_k`, `R_k`) and coupled-triple theorems not present in the existing toolkit.
