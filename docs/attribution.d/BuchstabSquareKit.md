# Attribution for `BuchstabSquareKit`

- **Contributor and license.** `Moskaunia`, Apache-2.0 (`CONTRIBUTING.md:277` — same licence as upstream `CGandGameEngineLearner/goldbach-proofs`). Full copyright and licence notice is kept in the module header, as `CONTRIBUTING.md:279` requires for adapted code; `scripts/to_delivery_fragment.py --drop-header` strips that header when a delivery fragment is cut (`CONTRIBUTING.md:280`).
- **Module.** [BuchstabSquareKit.lean](../../lean/GoldbachCircleToolkit/BuchstabSquareKit.lean) — 101 lines adapted from upstream plus two new theorems, in the module-local namespace `GoldbachCircleToolkit.BuchstabSquare`.
- **Worked example.** [BuchstabSquareKitDemo.lean](../../lean/Examples/BuchstabSquareKitDemo.lean) — `buchstabSquareDemo` states the two-sided bound as a single conjunction, assembled from both main theorems.

## Adapted block — explicitly ADAPTED, not an independent rewrite

- **Origin.** `CGandGameEngineLearner/goldbach-proofs`, `lean/Conjectures/TwinPrimes/ChenTailGrh.lean`, lines 7–107: the whole `section … namespace ChenSections.EulerGamma … end … end` block (`log_step`, `lowerApprox`, `upperApprox`, `lower_mono`, `upper_anti`, `harmonic_enclosure`, `harmonic_512`, `gamma_bounds`, `exp_gamma_bounds`).
- **Upstream revision.** File last touched by `558fb0971` (`Merge proof train #8565`, 2026-12-07Z); upstream tree read at `722abc6c33c72285598d8aad5aa9d22627fc705b`. The individual authorship of that block and its originating PR/discussion number are **not** recoverable from the file itself — it carries **no** copyright or author header — so no upstream notice text is quoted verbatim here; the licence obligation is carried by the upstream repo `LICENSE` (Apache-2.0, 11,560 B) and by the header of this module.
- **Byte identity.** In the upstream CRLF form the block is 101 lines / 4,605 B, `sha256 a175e87d7a1ce16a726facef1607596d8e098b58f160d17197e24c4949c78f99`, and it occurs **exactly once** in the upstream file (so it is one contiguous excerpt, not a spliced copy). Here the same 101 lines appear verbatim at lines 27–127 with CRLF → LF normalisation (4,505 B, `sha256 86f160c5bad849a1229f85a6fed07eb83d74c7d062fd78b2221d5bc30933105b`); LF is forced by `main_guard.py:273` and `verify.py:221`. No token, order, indentation or comment was changed: comparing the module block line by line against lines 7–107 of the named revision `722abc6c` and of the current upstream HEAD (byte-identical for this file) reports **0 differing lines**.
- **Namespace kept.** The upstream enclosing namespace `ChenSections.EulerGamma` is preserved, so the block stays byte-identical and can be diffed against upstream.

## New in this contribution

- Only two declarations: `GoldbachCircleToolkit.BuchstabSquare.buchstab_sq_gt` (`1.01017 < (exp γ · (1 + log 2) / 3) ^ 2`) and `GoldbachCircleToolkit.BuchstabSquare.buchstab_sq_lt` (`(exp γ · (1 + log 2) / 3) ^ 2 < 1.01070`). Both consume `ChenSections.EulerGamma.exp_gamma_bounds` from the adapted block plus `Real.log_two_gt_d9` / `Real.log_two_lt_d9` and `nlinarith`; nothing outside `Mathlib` is imported.
- Axiom footprint: expected `[propext, Classical.choice, Quot.sound]`, to be confirmed by `verify.py` / `scripts/verify_full_mathlib.py --allowed-axioms propext,Classical.choice,Quot.sound` at PR time and pasted into the PR body. The module body intentionally carries **no** `#print axioms` commands (261 modules in the repo, 0 of them keep one).

## Model and harness (`CONTRIBUTING.md:265` format)

```
生成模型: DeepSeek-V4.1-Flash-1017
Harness: deepseek harness 0.3.0-rc.1
```

- Prepared inside a DeepSeek Harness session, with the model id and harness version above. Both Tier-1 modules were built in a standalone Lake project mirroring the pinned CI workspace (`lean-toolchain` `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e…`): `lake build GoldbachCircleToolkit.BuchstabSquareKit` and `lake build Examples.BuchstabSquareKitDemo`, exit code 0 for each, the latter only possible inside a tree where the `GoldbachCircleToolkit` module prefix exists. `#print axioms` on `buchstab_sq_gt`, `buchstab_sq_lt` and `buchstabSquareDemo` reports `[propext, Classical.choice, Quot.sound]` for all three.

## PR shard status

1. `lean/GoldbachCircleToolkit/BuchstabSquareKit.lean` — present.
2. `lean/Examples/BuchstabSquareKitDemo.lean` — present, and listed in `references` of `docs/catalog.d/BuchstabSquareKit.json`.
3. `docs/catalog.d/BuchstabSquareKit.json` — present (`id` / file name / `import` all `BuchstabSquareKit`).
4. `docs/attribution.d/BuchstabSquareKit.md` — this file.

PR-time checks, all run at `e5668a6` + this shard, with the outputs pasted in the PR body: `python .github/scripts/main_guard.py` (PASS), `python scripts/check_tool_catalog.py` (PASS, schema_version 1), `python scripts/check_links.py` (0 broken of 4,053 links in 740 files), `python -m unittest discover -s tests` (905 pass / 5 fail, and the same five `test_scan_open_gaps` / `test_check_guards` / `test_lit_index` cases fail identically on an unmodified `origin/main` tree, so they are pre-existing Windows path issues rather than fallout from this shard). `verify.py` rebuilds all Tier-1 modules and was therefore not run end to end here; the per-declaration axiom audit above is the substitute, and CI gate G1 re-runs the full tree.
