# QuadRingDescentEngine

## Summary

Generic pure-integer class-number-2 descent engine for Z[sqrt D]: ring/conjugation/norm, primitive two-generator ideals, inIdeal_gen, unit reduction modulo cubes, and modulo-9 cubic-form helpers.

## Main results

1. `QR.Zs D`: ring `Z[sqrt D]` with norm and conjugation laws.
2. `QR.inIdeal_gen`: generic class-number-2 ideal reduction with a two-element ideal basis and parameterized base cases.
3. `QR.unit_mod_cubes`: every norm-`±1` unit is `c * w^3` with `c ∈ {1, eps, eps^2}` under the stated descent inequality.
4. `QR.cubic9_mod9`: finite kernel-checked modulo-9 obstruction engine for cubic forms.

## Origin and Authorship

- **Author**: `@GhostXia` (adapted from our own repository [`GhostXia/GX-Math`](https://github.com/GhostXia/GX-Math), Entry 060 `erdos-364/lean/pure/QuadRingDescentEngine.lean`, commit `4eace813b1454f3b90e12a40dc7fd7c5e7eb31b2`, into the `GoldbachCircleToolkit` namespace). The source repository carried no separate LICENSE file at the time of adaptation; this contribution is released under the toolkit's Apache-2.0 license.
- **License**: Apache-2.0.
- **AI / Harness Disclosure**: Initial formalization and research provenance are recorded in the GX-Math repository. Consolidation, overlap audit, de-duplication, namespace/refactoring adaptation, worked-example checking, and PR preparation used DeepSeek Harness 0.2.2-rc.5 (desktop profile; session model route `gpt-6.2-sol`, described by the harness as `deepseek-flash`). No proof bodies were copied from third-party repositories; zero `sorry`, `admit`, `axiom`, or `native_decide`.
- **Human Review**: `@GhostXia` selected the submission scope and authorized this upstream contribution. Independent maintainer review remains required.

## Relation to Nearest Kits

Nearest existing kits are `ZsqrtdQuadraticAlgebraKit` (generic ring bridge to Mathlib's `Zsqrtd`), `QuadraticNormPrimeKit` and `QuadraticInertPrimeKit` (prime-norm/inert-prime statements), which have different theorem content and no ideal-descent engine. `ZsqrtdQuadraticAlgebraKit` can be used as a downstream bridge, not as a duplicate.
