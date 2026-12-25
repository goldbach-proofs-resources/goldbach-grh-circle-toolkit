# Attribution for `GoldenUnitComplementKit`

- **Contributor and license.** `TsumiKazu`, Apache-2.0.
- **Module and example.** [GoldenUnitComplementKit.lean](../../lean/GoldbachCircleToolkit/GoldenUnitComplementKit.lean) and [GoldenUnitComplementKitDemo.lean](../../lean/Examples/GoldenUnitComplementKitDemo.lean).
- **Packaging model and harness.** The toolkit module, examples, catalog card, and verification were produced by `deepseek-flash` running under `deepseek-harness` (autonomous coding agent). The human requester authorized upstream consideration of non-duplicate workspace results. No independent line-by-line human proof review was performed in this packaging pass; verification is mechanical with Lean 4.36.0, `#print axioms`, the repository gates, and CI kernel replay.
- **Sources.** This module is based on the author's standalone workspace artifact `golden-units.lean`, with namespace adaptation, a rewritten module header, and unchanged mathematical proof. No code is copied or adapted from the public proof cited below. The proof uses only Mathlib's `QuadraticAlgebra` coordinate multiplication and integer arithmetic (`nlinarith`, `omega`, `decide`).

## Prior publication of the theorem

The same complete classification already has a verified public proof in the `goldbach-proofs` catalogue: module `Conjectures.Goldbach.AgfExcunitGoldenExactSixClassification`, commit `954994212d1a64f9d81c989b49163f6d1e140b66` (2026-12-13), recorded contributor `SagittariusDA` with model `claude duet` and harness `claude-code`. That metadata belongs to the prior proof, not to this packaging run.

This PR makes no claim to be the first proof and does not submit task material. It exposes the already-established generic theorem as a standalone Tier-1 algebra kit. The public proof and this workspace artifact differ in code structure and exposition. The toolkit module exports three public results in Mathlib's `QuadraticAlgebra ℤ 1 1`: the norm expansion, the iff unit criterion, and the complete iff classification. The individual witness units, their explicit inverses, the conjunction of six witnesses, and the two directions of the norm criterion are private proof helpers; this keeps the public surface focused and avoids restating trivial unit facts as standalone results.

## Scope and API

For `G = QuadraticAlgebra ℤ 1 1` (where `φ² = 1 + φ`), the main theorem is

```lean
theorem classification (u : G) :
    (IsUnit u ∧ IsUnit (1 - u)) ↔
      (u = ⟨-1, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨0, 1⟩ ∨
        u = ⟨1, -1⟩ ∨ u = ⟨1, 1⟩ ∨ u = ⟨2, -1⟩)
```

The forward proof reduces the two unit conditions to four norm-sign cases, eliminates one coordinate, and solves the resulting quadratic equation over `ℤ`. The exported theorems are `norm_mk`, `isUnit_iff_norm`, and `classification`; all other declarations are private. No conjecture-level statement, finite witness table, task score, or task-specific definition is included.

## Non-duplication

- **This repository at base `5ebda6e85da9`:** catalog and source searches found no existing golden-ring unit or unit-complement kit. `ZPhiW5CubicReduction` uses its own bespoke `ZPhi` structure and has a `natNorm` unit criterion for that structure, but it neither uses `QuadraticAlgebra ℤ 1 1` nor states the six-element unit-complement classification. It does not provide this API or this theorem. The local G4 related-results index flagged 2 of the 3 public theorems with generic algebraic neighbours: `norm_mk` scored 0.566 against `ZPhi.norm_mul`, and `isUnit_iff_norm` scored 0.453 against `ZPhi.isUnit_iff_natNorm_eq_one`. `norm_mul` is multiplicativity rather than the coordinate norm formula, and the unit criteria concern different ring structures. `classification` itself was not flagged (best related score 0.289). These are advisory relations, not duplicate statements.
- **Prior proof catalogue:** the theorem is already public at the commit above and is deliberately credited. This is a reusable toolkit extraction, not a duplicate submission of a proof to the task repository and not a claim of first discovery.
- **Mathlib:** `QuadraticAlgebra.isUnit_iff_norm_isUnit`, coordinate multiplication lemmas and integer tactics are reused. The specialized norm criterion in coordinates and the complete six-element classification are the module's added results; no equivalent golden-ring classification was found in the targeted search at the pinned revision.
