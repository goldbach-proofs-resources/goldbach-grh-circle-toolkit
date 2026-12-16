# TwoLatticeIdealDescent

## Summary

Unconditional two-lattice principalization and d=2 parity criterion for powerful pairs (n, n+d), packaged as a generic algebraic number theory descent engine for quadratic orders Z[sqrt(-B)] with no endpoint closure claimed.

## Main results

1. `QElem B` ring and conjugation/norm layer for quadratic integers `Z[sqrt(-B)]`.
2. `ideal_product_full` and `ideal_of_reduced_param_full`: full ideal product and reduced-parameter ideal structure.
3. `two_lattice_factorization`: unconditional two-lattice principalization and `d=2` parity criterion for powerful pairs.

## Origin and Authorship

- **Author**: `@GhostXia` (adapted from our own repository [`GhostXia/GX-Math`](https://github.com/GhostXia/GX-Math), Entry 070 `erdos-364/lean/pure/TwoLatticeIdealDescent.lean`, commit `4eace813b1454f3b90e12a40dc7fd7c5e7eb31b2`, into the `GoldbachCircleToolkit` namespace). The source repository carried no separate LICENSE file at the time of adaptation; this contribution is released under the toolkit's Apache-2.0 license.
- **License**: Apache-2.0.
- **AI / Harness Disclosure**: Initial formalization and research provenance are recorded in the GX-Math repository. Consolidation, overlap audit, de-duplication, namespace/refactoring adaptation, worked-example checking, and PR preparation used DeepSeek Harness 0.2.2-rc.5 (desktop profile; session model route `gpt-6.2-sol`, described by the harness as `deepseek-flash`). No proof bodies were copied from third-party repositories; zero `sorry`, `admit`, `axiom`, or `native_decide`.
- **Human Review**: `@GhostXia` selected the submission scope and authorized this upstream contribution. Independent maintainer review remains required.

## Relation to Nearest Kits

No existing toolkit module formalizes ideal-lattice principalization or this two-lattice engine. It is adjacent to `CubicThueEngine`/`QuadRingDescentEngine` in theme but has distinct objects and theorem goals. Its header explicitly disclaims solving Erdős Problem 364 or any finite height cutoff.
