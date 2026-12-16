# ZSqrt2UFD

## Summary

Self-contained UFD and norm-Euclidean machinery for Z[sqrt 2], with Bezout, irreducibility, coprime cube-square splitting, and unconditional B1 factorization/mod-8 corollaries.

## Main results

1. `ZSqrt2` structure and `zsqrt2_euclid_div`: norm-Euclidean division in `Z[sqrt 2]`.
2. `zsqrt2_bezout`, `zsqrt2_irred_dvd_mul`, and `zsqrt2_coprime_mul_eq_cube_sq`: Bezout/UFD and coprime cube-square structure.
3. `zsqrt2_b1_unconditional_factorization` and `zsqrt2_b1_unconditional_mod8`: unconditional B1 factorization and mod-8 consequences.

## Origin and Authorship

- **Author**: `@GhostXia` (adapted from our own repository [`GhostXia/GX-Math`](https://github.com/GhostXia/GX-Math), Entry 026 `erdos-364/lean/pure/ZSqrt2UFD.lean`, commit `4eace813b1454f3b90e12a40dc7fd7c5e7eb31b2`, into the `GoldbachCircleToolkit` namespace). The source repository carried no separate LICENSE file at the time of adaptation; this contribution is released under the toolkit's Apache-2.0 license.
- **License**: Apache-2.0.
- **AI / Harness Disclosure**: Initial formalization and research provenance are recorded in the GX-Math repository. Consolidation, overlap audit, de-duplication, namespace/refactoring adaptation, worked-example checking, and PR preparation used DeepSeek Harness 0.2.2-rc.5 (desktop profile; session model route `gpt-6.2-sol`, described by the harness as `deepseek-flash`). No proof bodies were copied from third-party repositories; zero `sorry`, `admit`, `axiom`, or `native_decide`.
- **Human Review**: `@GhostXia` selected the submission scope and authorized this upstream contribution. Independent maintainer review remains required.

## Relation to Nearest Kits

`PolynomialEnergyKit` has an `EisensteinInt Z[ω]` Euclidean/UFD layer, a different ring and theorem set; `ZsqrtdQuadraticAlgebraKit` bridges generic `Zsqrtd` to Mathlib, while this module supplies a self-contained UFD proof for the specific ring `Z[sqrt 2]`.
