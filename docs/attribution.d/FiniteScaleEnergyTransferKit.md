# Finite scale energy transfer

Prepared for hongwei-2026 with OpenAI gpt-6.1-sol and Warp/Oz. Harness version was not exposed. Licensed under Apache-2.0 as part of this repository. The initial version has a [public mathematical review by JasperHuwww](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/990#pullrequestreview-6521862499); this revision addresses that review and awaits re-review.

The [module](../../lean/GoldbachCircleToolkit/FiniteScaleEnergyTransferKit.lean) combines elementary finite Cauchy-Schwarz inequalities and norm identities with the existing [SignedFoldedLagsKit](../../lean/GoldbachCircleToolkit/SignedFoldedLagsKit.lean) theorem SparseRows.sq_norm_sum_le_card_mul_sum_sq_norm. Its weighted block bound is a private corollary of that theorem, and its norm-to-Cauchy-Schwarz helper is also private. No third-party proof file is adapted and no literature priority is claimed. Direct imports are SignedFoldedLagsKit and focused Mathlib modules for natural-number logarithms and tactics; the allowed axioms are propext, Classical.choice and Quot.sound.

For each row, the scale set, label supports, complex entries and positive scale weights may vary. Sample weights must be at least one on each label support. The row estimate uses the exact cost equal to the sum of label cardinalities times scale weights, multiplied by the normalized weighted sample energy. The pairing theorem sums these row energies and puts the individual row costs into a dual energy for an arbitrary complex right signal. No separation or symmetry of the entries is required.

The uniform-cost corollary is available when an application has a common bound for the individual row costs. A scale-count bound from per-scale label budgets can be obtained directly from Mathlib Finset.sum_le_card_nsmul; this module does not export a duplicate wrapper. Keeping labelCost itself can avoid paying for empty supports.

For integer dyadic label ranges, dyadicCost uses the exact sum of floor(Q / 2^s) times 2^s. The truncation theorem removes all indices above log base two of Q and bounds the cost using the smaller of the supplied scale count and the active scale count. The zero-budget case is included.

The [examples](../../lean/Examples/FiniteScaleEnergyTransferKitDemo.lean) apply the row and pairing theorems to unequal positive weights and shrinking label supports, allow arbitrary complex entries, show a nonzero equality case, and compute a strict improvement from discarding empty high scales.

These are absolute finite energy estimates. Arithmetic source identification, reconstruction errors, and any analytic cancellation estimates remain separate obligations. Importing this module does not establish a Goldbach conjecture or a task-specific cancellation bound.

Verification scope is compilation and declaration-by-declaration axiom auditing of this module and its examples, plus repository static, catalog, link and unit-test checks. A remote CI result is separate from local verification.
