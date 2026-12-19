# ZPhiW5CubicReduction

## Summary

Self-contained UFD and unit-descent machinery for Z[phi], with norm-Euclidean division, coprime cube splitting, unit reduction modulo cubes, and reduction of W_5(y) = v^3 to a cubic Thue equation.

## Main results

1. `ZPhi` and `zphi_euclid_div`: norm-Euclidean division in `Z[phi]`.
2. `zphi_coprime_mul_eq_cube`, `zphi_irred_dvd_mul`, and `zphi_unit_mod_cubes`: UFD/coprime cube splitting and unit cube-coset classification.
3. `W5_cube_implies_thue`: for even `y` with `5 ∤ y`, `W_5(y) = v^3` reduces to a cubic Thue equation.

## Origin and Authorship

- **Author**: `@GhostXia` (adapted from our own repository [`GhostXia/GX-Math`](https://github.com/GhostXia/GX-Math), Entry 035 `erdos-364/lean/pure/ZPhiW5CubicReduction.lean`, commit `4eace813b1454f3b90e12a40dc7fd7c5e7eb31b2`, into the `GoldbachCircleToolkit` namespace). The source repository carried no separate LICENSE file at the time of adaptation; this contribution is released under the toolkit's Apache-2.0 license.
- **License**: Apache-2.0.
- **AI / Harness Disclosure**: Initial formalization and research provenance are recorded in the GX-Math repository. Consolidation, overlap audit, de-duplication, namespace/refactoring adaptation, worked-example checking, and PR preparation used DeepSeek Harness 0.2.2-rc.5 (desktop profile; session model route `gpt-6.2-sol`, described by the harness as `deepseek-flash`). No proof bodies were copied from third-party repositories; zero `sorry`, `admit`, `axiom`, or `native_decide`.
- **Human Review**: `@GhostXia` selected the submission scope and authorized this upstream contribution. Independent maintainer review remains required.

## Relation to Nearest Kits

`PolynomialEnergyKit`'s `EisensteinInt` and `ZSqrt2UFD` are analogous self-contained UFD developments for other quadratic rings, not duplicates. No existing toolkit module contained the `Z[phi]` unit-descent/W5 reduction.
