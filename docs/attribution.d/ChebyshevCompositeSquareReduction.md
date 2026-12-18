# ChebyshevCompositeSquareReduction

## Summary

Composite odd-index reduction for square values of odd Chebyshev quotients W_k(y), including multiplicative splitting, gcd-square structure, mod-8/mod-16 obstructions, and prime outer-index exclusions; built on the shared ChebyshevPolyPrimeLawKit core.

## Main results

1. `chebW_mul`: `W_{(2k+1)(2l+1)}(y) = W_{2k+1}(T_{2l+1}(y)) * W_{2l+1}(y)`.
2. `common_dvd_chebW_mul` and `chebW_composite_square_structure`: gcd restrictions and square decomposition for composite square values.
3. Mod-8/16 obstructions such as `chebW_not_square_of_even_y_mod4`, `chebW_odd_index_not_square_of_even_y`, and `chebW_odd_prime_outer_not_square_of_even_y`.

## Origin and Authorship

- **Author**: `@GhostXia` (adapted from our own repository [`GhostXia/GX-Math`](https://github.com/GhostXia/GX-Math), Entry 056 `erdos-364/lean/pure/ChebyshevCompositeSquareReduction.lean`, commit `4eace813b1454f3b90e12a40dc7fd7c5e7eb31b2`, into the `GoldbachCircleToolkit` namespace). The source repository carried no separate LICENSE file at the time of adaptation; this contribution is released under the toolkit's Apache-2.0 license.
- **License**: Apache-2.0.
- **AI / Harness Disclosure**: Initial formalization and research provenance are recorded in the GX-Math repository. Consolidation, overlap audit, de-duplication, namespace/refactoring adaptation, worked-example checking, and PR preparation used DeepSeek Harness 0.2.2-rc.5 (desktop profile; session model route `gpt-6.2-sol`, described by the harness as `deepseek-flash`). No proof bodies were copied from third-party repositories; zero `sorry`, `admit`, `axiom`, or `native_decide`.
- **Human Review**: `@GhostXia` selected the submission scope and authorized this upstream contribution. Independent maintainer review remains required.

## Relation to Nearest Kits

Extends the core's prime-index mod-8 results to composite odd indices and square-value exclusions; no existing toolkit kit matched the Chebyshev quotient composite-square theorem set.
