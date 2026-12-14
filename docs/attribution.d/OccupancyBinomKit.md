- **Contributor and license.** `nickname-debug-friend`, Apache-2.0 (see [LICENSE](../../LICENSE)).
- **Module, example and catalog.** [OccupancyBinomKit.lean](../../lean/GoldbachCircleToolkit/OccupancyBinomKit.lean), the worked examples [OccupancyBinomKitDemo.lean](../../lean/Examples/OccupancyBinomKitDemo.lean), and the catalog shard [OccupancyBinomKit.json](../catalog.d/OccupancyBinomKit.json).
- **Nature and sources (adapted or not).** This module is an **adapted Lean formalisation, not an independent rewrite**. Its twelve public statements, and the ten private helpers that carry their proofs, are the corresponding declarations of the upstream Apache-2.0 Lean formalisation's `Conjectures/HashCollisionLab/` module family, restated in the namespace `GoldbachCircleToolkit.OccupancyBinom` and proved by the upstream proof scripts, with the namespace, the binder structure (upstream states most declarations as `∀ …, let size := …; …`, which is restated here with the fibres written out in the conclusion) and the docstrings changed. No upstream file is copied wholesale, no platform task identifier, no `RedB`-style name and no residue table appears in the module or the demo, and both files import only `Mathlib`. Each upstream file begins at line 1 with `import Mathlib` and carries **no separate copyright header**; the upstream repository is released under Apache-2.0, the same licence as this repository, so the repository [LICENSE](../../LICENSE) governs this adaptation and there is no additional notice to reproduce.

Adapted public declarations (upstream `File:line` is the line of the `theorem` statement):

| Declaration here | Upstream module |
| --- | --- |
| `sum_fiber_card` | `Conjectures/HashCollisionLab/BucketPartition.lean:3` |
| `collisionPairs_eq_sum_mul_pred` | `Conjectures/HashCollisionLab/OrderedPairIdentity.lean:28` |
| `collisionPairs_lower_bound` | `Conjectures/HashCollisionLab/BalancedMinimum.lean:72` |
| `balanced_iff_all_fibers_eq` | `Conjectures/HashCollisionLab/BalancedEquality.lean:123` |
| `fiber_profile_sum` | `Conjectures/HashCollisionLab/BalancedProfile.lean:3` |
| `balance_step_energy_lt` | `Conjectures/HashCollisionLab/BalancingPotential.lean:3` |
| `choose_tangent_lower` | `Conjectures/HashCollisionLab/ChooseTangentLeft.lean:29` |
| `choose_tangent_upper` | `Conjectures/HashCollisionLab/ChooseTangentRight.lean:26` |
| `choose_tangent_aggregate` | `Conjectures/HashCollisionLab/ChooseTangentAggregate.lean:59` |
| `affineFibre_card` | `Conjectures/HashCollisionLab/AffineFibreSize.lean:3` |
| `affineCollision_distinct_coords` | `Conjectures/HashCollisionLab/AffineOneCoordinateBound.lean:5` |
| `affineShift_moves_and_preserves` | `Conjectures/HashCollisionLab/AffineCoordinateShift.lean:3` |

Adapted private helpers (not exported; upstream names in parentheses):

| Helper here | Upstream module |
| --- | --- |
| `fiberwise_offDiag_card` (`aux_pairs`) | `Conjectures/HashCollisionLab/OrderedPairIdentity.lean:3` |
| `le_mul_self` (`aux_le_sq`) | `Conjectures/HashCollisionLab/BalancedMinimum.lean:37` |
| `sum_tsub_size_eq_pairs` (`aux_vecsq`) | `Conjectures/HashCollisionLab/BalancedEquality.lean:40-55`, with the same identity inlined in `Conjectures/HashCollisionLab/BalancedMinimum.lean:54-64` |
| `var_sum_eq_zero` (`aux_var`) | `Conjectures/HashCollisionLab/BalancedEquality.lean:63-79` |
| `fibers_const_of_collision_max` (`aux_fwd`) | `Conjectures/HashCollisionLab/BalancedEquality.lean:81-108` |
| `fibers_const_imp_collision_max` (`aux_bwd`) | `Conjectures/HashCollisionLab/BalancedEquality.lean:110-121` |
| `pascal` | `Conjectures/HashCollisionLab/ChooseTangentAggregate.lean:4`, also `ChooseTangentLeft.lean:4` and `ChooseTangentRight.lean:4` |
| `tangent_left` | `Conjectures/HashCollisionLab/ChooseTangentAggregate.lean:11`, also `ChooseTangentLeft.lean:11` |
| `tangent_right` | `Conjectures/HashCollisionLab/ChooseTangentAggregate.lean:30`, also `ChooseTangentRight.lean:11` |
| `per_index` | `Conjectures/HashCollisionLab/ChooseTangentAggregate.lean:46` |

What the adaptation changes, and what it does not:

* The upstream fibre-size identity `aux_sum` is not restated as a helper: its statement is the public `sum_fiber_card`, which the two proofs that need it now call. The upstream minimum argument `aux_min` is likewise not a separate helper; its body is unfolded inside the proof of `collisionPairs_lower_bound`, so that every non-public declaration of the module is one of the ten listed above.
* The upstream cast helper `aux_cast_sum_sq` (`BalancedEquality.lean:57-61`) is inlined as a `have` inside `var_sum_eq_zero`.
* The integer variance argument of `balanced_iff_all_fibers_eq` is upstream's: the squares `(size − q) ^ 2` are summed in `ℤ`, `Finset.sum_sq_eq_zero_iff` gives every term zero, and `Nat.cast_injective` returns to `ℕ`. The `ℤ`/`ℕ` cast round trip is unchanged.
* `affineFibre_card` is restated with `v` before the hypothesis `(a, b) ≠ (0, 0)`; upstream quantifies `v` after the hypothesis. The two branches of the proof (parametrise by `x` when `a ≠ 0`, by `y` when `b ≠ 0`) are upstream's bijections `t ↦ (a⁻¹ (v − c − b t), t)` and `t ↦ (t, b⁻¹ (v − c − a t))`; only `Finset.card_image_of_injective` and `ZMod.card` are used besides field algebra.
* Every proof term was checked by the pinned compiler; nothing is re-proved by a different argument, and no `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or `implemented_by` appears in the module or the demo.
* Deliberately **not** included, as overlapping with already merged kits or with Mathlib: the `HeavyBuckets` choose-3 moment, the `Triple*` family, the quadratic spectrum `QuadraticBucketSpectrum`/`QuadraticPairTotal` (quadratic fibres, covered by `FiniteQuadraticFibersKit`), and the `SevenThresholds`/`CapCertificate`/`OrderedProduct`/`PairShell` numeric instances. The kit keeps only the affine (`ZMod p`) part of the fibre material.
- **Model / harness.** Module, demo, catalog and attribution written with model `deepseek-v4.1-flash` on the DeepSeek Harness agent runtime, via the friend route. Review covered every upstream line reference in the two tables against the source files, the catalog fields against the actual `import` header, and the demo: each of the twelve public theorems is instantiated at explicit finite maps or explicit `ZMod` parameters, and the numeric values asserted alongside are computed by `decide`.
- **Numerical evidence, and what it is not.** None is needed for soundness: all twenty-two statements are proved. The demo checks small cases only — `Fin 4 → Fin 3` (fibres `2, 1, 1`), `Fin 9 → Fin 3` (collision count `18`), `Fin 4 → Fin 2` against the constant map, the profile `2, 2, 2, 3, 3`, the tangent readings `10 ≤ 13`, `9 ≤ 10`, `21 ≤ 22`, the fibre of `x + 2 y = 3` over `ZMod 5`, the collision `(1, 2)`, `(2, 1)` of `x + y = 3` over `ZMod 7`, and the shift `(3, 4) ↦ (0, 3)` over `ZMod 5`. It enumerates nothing larger.
- **Verification.** Verified with the toolkit's official pruned-tree verifier (`scripts/verify-kit.ps1`, i.e. `verify.py`: strict LF, module and demo compilation, and the standard-axiom audit) against pinned Lean `4.36.0` and the repository's pinned Mathlib: exit 0 with `RESULT: ALL CHECKS PASSED … 45 public declarations + 27 auxiliary declarations verified; standard axioms only`. For the module alone the audit counts `12 public declarations, 23 auxiliary`; the twenty-three are the ten hand-written private helpers above plus thirteen compiler-generated `_proof_*`/`_simp_*` auxiliary declarations, and the twelve public ones are exactly the `symbols` of the catalog shard. The audit reports the standard axioms `[propext, Classical.choice, Quot.sound]` only, and the module and the demo compile with zero compiler or linter warnings. The repository offline gates `.github/scripts/main_guard.py`, `scripts/check_tool_catalog.py`, `scripts/check_links.py` and `python -m unittest discover -s tests` all exit 0 on the four added shard files.
