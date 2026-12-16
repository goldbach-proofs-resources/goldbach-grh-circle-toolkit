# ChebyshevOddPrimeSplitting

## Summary

Unified coprime powerful splitting and recursive descent for prime-index Chebyshev quotients T_q(y) = y * W_{(q-1)/2}(y) at every odd prime q = 2k+1, including the composite-index step-down; built on the shared ChebyshevPolyPrimeLawKit core.

## Main results

1. `powerful_chebT_prime_not_dvd`: for any odd prime `q = 2k+1`, if `q ∤ y` and `T_q(y)` is powerful, then both `y` and `W_k(y)` are powerful.
2. `chebW_div_odd_of_dvd` and `powerful_chebT_odd_dvd`: for `y = q * z`, `W_k(q*z) = q * Q` with `gcd(q^2*z, Q) = 1`; if `T_q(q*z)` is powerful, then both `q*y` and `Q` are powerful.
3. `powerful_chebT_composite_step_down`: for every odd prime `q = 2k+1` dividing `m = q*r`, a powerful `T_m(a)` descends to powerful `T_r(a)` and either `T_r(a)` or `W_k(T_r(a))/q`.

## Origin and Authorship

- **Author**: `@GhostXia` (adapted from our own repository [`GhostXia/GX-Math`](https://github.com/GhostXia/GX-Math), Entry 034 `erdos-364/lean/pure/ChebyshevOddPrimeSplitting.lean`, commit `4eace813b1454f3b90e12a40dc7fd7c5e7eb31b2`, into the `GoldbachCircleToolkit` namespace). The source repository carried no separate LICENSE file at the time of adaptation; this contribution is released under the toolkit's Apache-2.0 license.
- **License**: Apache-2.0.
- **AI / Harness Disclosure**: Initial formalization and research provenance are recorded in the GX-Math repository. Consolidation, overlap audit, de-duplication, namespace/refactoring adaptation, worked-example checking, and PR preparation used DeepSeek Harness 0.2.2-rc.5 (desktop profile; session model route `gpt-6.2-sol`, described by the harness as `deepseek-flash`). No proof bodies were copied from third-party repositories; zero `sorry`, `admit`, `axiom`, or `native_decide`.
- **Human Review**: `@GhostXia` selected the submission scope and authorized this upstream contribution. Independent maintainer review remains required.

## Relation to Nearest Kits

The analytic `Chebyshev*` kits concern prime-counting functions; this module is algebraic Chebyshev quotient arithmetic. Its shared core is `ChebyshevPolyPrimeLawKit` (this same submission).
