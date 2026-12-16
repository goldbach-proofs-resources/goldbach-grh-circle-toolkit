# CubicThueEngine

## Summary

Reusable two-parameter cubic ring T^3 = P + Q T with norm multiplicativity, weighted positive-definite ternary form, well-founded height descent, and cubic-form modular obstruction templates for cubic Thue workflows.

## Main results

1. `Cubic P Q` and its ring/norm layer: multiplication for `T^3 = P + Q T`, associative/commutative laws, powers, and `norm_mul`.
2. `WeightedSos3.nonneg` and the descent interface `exists_small_of_descent`.
3. `cubicForm_emod` and `cubicForm_no_value_of_residue_check`: local residue certification for cubic forms.

## Origin and Authorship

- **Author**: `@GhostXia` (adapted from our own repository [`GhostXia/GX-Math`](https://github.com/GhostXia/GX-Math), Entry 051 `erdos-364/lean/pure/CubicThueEngine.lean`, commit `4eace813b1454f3b90e12a40dc7fd7c5e7eb31b2`, into the `GoldbachCircleToolkit` namespace). The source repository carried no separate LICENSE file at the time of adaptation; this contribution is released under the toolkit's Apache-2.0 license.
- **License**: Apache-2.0.
- **AI / Harness Disclosure**: Initial formalization and research provenance are recorded in the GX-Math repository. Consolidation, overlap audit, de-duplication, namespace/refactoring adaptation, worked-example checking, and PR preparation used DeepSeek Harness 0.2.2-rc.5 (desktop profile; session model route `gpt-6.2-sol`, described by the harness as `deepseek-flash`). No proof bodies were copied from third-party repositories; zero `sorry`, `admit`, `axiom`, or `native_decide`.
- **Human Review**: `@GhostXia` selected the submission scope and authorized this upstream contribution. Independent maintainer review remains required.

## Relation to Nearest Kits

No direct duplicate in the toolkit. Existing `Cubic*` kits are additive-energy/counting or anisotropy results, not this generic cubic ring/norm/descent layer. Entry 051 is a reusable layer; it does not claim a generic unit-group classification.
