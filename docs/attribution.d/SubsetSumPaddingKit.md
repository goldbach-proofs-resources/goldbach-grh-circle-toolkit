# SubsetSumPaddingKit

- Author and copyright holder: `@Tsuihanxx`.
- License: Apache-2.0; see [LICENSE](../../LICENSE).
- Module: [SubsetSumPaddingKit.lean](../../lean/GoldbachCircleToolkit/SubsetSumPaddingKit.lean).
- Example: [SubsetSumPaddingKitDemo.lean](../../lean/Examples/SubsetSumPaddingKitDemo.lean).
- Source: adapted from the contributor's own draft `scratch/p1100/assembled.lean` (namespace `T`) in
  the local ProofMesh research workspace. The draft is an untracked scratch file and was never
  committed, so there is no commit SHA to cite; the authoritative record of the original statement
  is the ProofMesh node `p1100_borrow14_weight_family` (status `VERIFIED`). No third-party code is
  reproduced here.
- What was reused and what changed: the draft's `lin_decomp`, `sum_digit_shift`, `base_inj`,
  `finset_pow_inj`, `geom_sum_succ` and `pad` were renamed (`mul_add_decomp`, `sum_mul_pow_succ`,
  `sum_digits_injective`, `sum_pow_injective`, `geom_sum_mul_pow_succ`, `exists_padding`), the padding
  step was restated for an abstract weighted family instead of the problem-specific
  `(7, 4, 14, 16)` block construction, the six preserved properties were packaged in the structure
  `SubsetSumPairFamily`, and `geom_sum_pred_mul_pow` / `nonempty_padding` / `pad` were added.
- Relation to existing kits: [`MixedRadixRepresentationKit`](../../lean/GoldbachCircleToolkit/MixedRadixRepresentationKit.lean)
  already covers mixed-radix encoding and its injectivity; `sum_digits_injective` here is the fixed-radix
  special case needed as a lemma, and the new content is the subset-sum form `sum_pow_injective` plus the
  padding extension. [`SelbergSieveWheelKit`](../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)
  has an existence lemma for binary subset sums, but no uniqueness statement.
- Key results: `∑ i ∈ Y, b ^ i` is injective on `Finset (Fin n)` for `2 ≤ b`
  (`sum_pow_injective`); a `SubsetSumPairFamily k₀ m` extends to `SubsetSumPairFamily k m` for every
  `k ≥ k₀` with all six properties preserved and both pair sums unchanged (`exists_padding`).

## Model and tooling provenance

生成模型: GPT-6（Codex，`reasoningEffort=high`）
Harness: Codex desktop app
Validation toolchain: Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

Review scope:
1. The upstream statement `p1100_borrow14_weight_family` is a verified ProofMesh node; this module keeps
   only the problem-independent lemmas and was restated so no problem-specific constant remains.
2. Local checks in this pass: `lake env lean -j 2` on the module and on the demo, both with zero errors,
   zero `sorry`, and `#print axioms` reporting only `propext`, `Classical.choice`, `Quot.sound`.
3. Independent human line-by-line proof review has not yet been performed (AI/automated audits are not
   claimed as human mathematical proof review).
