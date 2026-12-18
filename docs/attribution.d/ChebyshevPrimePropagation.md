# ChebyshevPrimePropagation

## Summary

Exact 2-adic rigidity and general odd-index prime propagation for Chebyshev/Pell orbits, including arbitrary powers 2^e and the mod-16 non-residue law; built on the shared ChebyshevPolyPrimeLawKit core.

## Main results

1. `chebT_even_is_odd`: `T_{2k}(a)` is odd for every integer `a` and `k`.
2. `chebT_odd_two_pow_dvd_iff` and `chebT_no_mod16_eight_of_dvd16`: exact 2-adic valuation rigidity for odd-index Chebyshev values; `T_n(a) % 16` is never `8`.
3. `chebT_prime_propagation` and `chebT_powerful_prime_propagation`: if `T_m(a)` is powerful for odd `m`, every prime-power defect at a divisor index `r` forces `r*p ∣ m`.

## Origin and Authorship

- **Author**: `@GhostXia` (adapted from our own repository [`GhostXia/GX-Math`](https://github.com/GhostXia/GX-Math), Entry 027 `erdos-364/lean/pure/ChebyshevPrimePropagation.lean`, commit `4eace813b1454f3b90e12a40dc7fd7c5e7eb31b2`, into the `GoldbachCircleToolkit` namespace). The source repository carried no separate LICENSE file at the time of adaptation; this contribution is released under the toolkit's Apache-2.0 license.
- **License**: Apache-2.0.
- **AI / Harness Disclosure**: Initial formalization and research provenance are recorded in the GX-Math repository. Consolidation, overlap audit, de-duplication, namespace/refactoring adaptation, worked-example checking, and PR preparation used DeepSeek Harness 0.2.2-rc.5 (desktop profile; session model route `gpt-6.2-sol`, described by the harness as `deepseek-flash`). No proof bodies were copied from third-party repositories; zero `sorry`, `admit`, `axiom`, or `native_decide`.
- **Human Review**: `@GhostXia` selected the submission scope and authorized this upstream contribution. Independent maintainer review remains required.

## Relation to Nearest Kits

No direct duplicate in the toolkit; `ChebyshevThetaKit` and `ChebyshevOperatorKit` treat different analytic objects.
