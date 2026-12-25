# Attribution for `MeshCeilingKit`

- **Contributors and license.** Original public proof by `Dts0` (GitHub `Dts0`, commit author `dts0`); toolkit extraction, namespace adaptation, API framing, examples and notes by `TsumiKazu`. Apache-2.0.
- **Module and example.** [MeshCeilingKit.lean](../../lean/GoldbachCircleToolkit/MeshCeilingKit.lean) and [MeshCeilingKitDemo.lean](../../lean/Examples/MeshCeilingKitDemo.lean).
- **Sources: adapted, not an independent rewrite.** The module is adapted from the public, verified `goldbach-proofs` module `Conjectures.Goldbach.FixedEvenJointProductOnCommonThresholdGrid`, blob at commit `6805be36aee17b5bd8c5836198b9fe441d00e44e` (2026-12-13). The upstream repository is Apache-2.0. Its recorded contribution metadata attributes the proof to `dts0` with model `gpt-6.3-astra`. The adaptation expands the `let` binders into a direct conjunction, renames the theorem `mesh_ceiling_sandwich`, moves the declarations into `GoldbachCircleToolkit.MeshCeiling`, and rewrites the module documentation. The mathematical argument and proof steps follow the public source; the upstream license notice is preserved in the new module header.
- **Packaging model and harness.** The adaptation, demo, catalog card, and verification were produced by `deepseek-flash` running under `deepseek-harness` (autonomous coding agent). The human requester authorized upstream consideration of non-duplicate workspace results. No independent line-by-line human proof review was performed in this packaging pass; verification is mechanical with Lean 4.36.0, `#print axioms`, the repository gates, and CI kernel replay.

## What is reusable

`mesh_ceiling_sandwich` is a general two-sided approximation bound. For any finite index type `Fin n`, subset `S`, nonnegative factors `x i`, `y i`, weights `w i`, and `h > 0`, if every `x i * y i <= M * h` on `S`, then the staircase sum `V` over the first `M` mesh levels and the weighted product sum `U` satisfy

```lean
0 <= V - U ∧ V - U <= h * ∑ i ∈ S, w i
```

with no requirement that the products lie on grid points. The auxiliary theorem `card_filter_lt` isolates the exact identity that the number of levels with `m * h < t` is `Nat.ceil (t / h)`.

## Scope

Only the two generic finite-sum theorems and their supporting proof are included. No platform task statement, task score, finite certificate, or application-specific threshold grid is part of the PR. The module depends only on `Mathlib`.

## Non-duplication

- **This repository, at base `5ebda6e85da9`:** catalog searches for mesh, ceiling, staircase and step-function tools found no matching weighted sandwich module. The local G4 related-results index raised one advisory relation: `mesh_ceiling_sandwich` scored 0.488 against `SignedFoldedLagsKit.FrequencyBlocks.weighted_sum_le_threshold_add_mul_filter`; `card_filter_lt` was not flagged. The related theorem is a one-sided generic threshold-to-cap bound. It does not state a two-sided exact-ceiling approximation by a finite mesh staircase and does not supply this module's quantifier over a common mesh width `h` or its lower bound. It is therefore related technique, not a duplicate; the advisory result is disclosed rather than suppressed.
- **The public proof catalogue:** the original accepted statement is public at the upstream commit cited above. This PR does not submit another task proof or claim a new discovery. It packages that already-public general estimate as a standalone reusable toolkit module, with the upstream attribution and Apache-2.0 header preserved, which is the intended purpose of the Tier-1 library.
- **Mathlib:** the proof reuses Mathlib's `Nat.le_ceil`, `Nat.ceil_lt_add_one`, `Nat.lt_ceil`, `Finset.sum_filter`, `Finset.sum_comm` and real arithmetic. No existing named mesh-sandwich lemma was identified in the targeted search at the pinned revision, so the reusable composition is not knowingly duplicating a Mathlib declaration.
