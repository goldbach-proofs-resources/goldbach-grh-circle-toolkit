# Attribution for `DensityBridgeKit`

- **Contributor and license.** `Moskaunia`, Apache-2.0 (`CONTRIBUTING.md:277` — same licence as upstream `CGandGameEngineLearner/goldbach-proofs`). The full copyright and licence notice is kept in the module header, as `CONTRIBUTING.md:279` requires; `scripts/to_delivery_fragment.py --drop-header` strips that header when a delivery fragment is cut (`CONTRIBUTING.md:280`).
- **Module.** [DensityBridgeKit.lean](../../lean/GoldbachCircleToolkit/DensityBridgeKit.lean) — 100 lines / 5,211 B, module-local namespace `GoldbachCircleToolkit.DensityBridge`, three declarations. Pure Mathlib: one `import Mathlib`, nothing else.
- **Worked example.** [DensityBridgeKitDemo.lean](../../lean/Examples/DensityBridgeKitDemo.lean) — `densityBridgeDemo` restates the main bridge with every hypothesis explicit and pairs it with the `1 / 1000` density bound.

## Provenance — independent development

- **Nature: independent.** All three declarations are new code written against `Mathlib`. The module contains no copied, adapted or reformatted third-party text, so there is no upstream block and no byte-identity hash is claimed.
- **No upstream counterpart is cited.** The construction is the elementary three-step chain (density × ambient cardinality ≤ sub-cardinality; per-point lower bound summed over the subset; monotonicity of the sum under `S ⊆ W` for a nonnegative weight) closed with `Finset.sum_le_sum`, `Finset.sum_le_sum_of_subset_of_nonneg` and `mul_le_mul_of_nonneg_right`. No named theorem outside `Mathlib` is used.
- **Where the constant comes from.** `132301 / 100000` is a decimal form of the exponent `1.32301` in a "large prime factor" slice, so that `P > n ^ 1.32301` with `n ≥ X` gives `log P ≥ 1.32301 * log X`; the kit is written so that any such constant can be substituted. `1 / 132301` then follows from `(10 ^ (-5)) / 1.32301`.
- **Name check.** None of the three declaration names is declared anywhere in `Mathlib` or in the upstream `goldbach-proofs` tree (word-boundary search: 0 hits for `hbig_of_density`, `hbig_of_density_log`, `density_needed`), and none occurs elsewhere in this repository.

## New in this contribution

All three declarations are in `GoldbachCircleToolkit.DensityBridge`:

- `hbig_of_density` — for `1 ≤ X`, `S ⊆ W`, `0 ≤ σ`, `σ * |W| ≤ |S|`, a weight `large : ℕ → ℝ` that is at least `(132301/100000) * log X` on `S` and nonnegative on `W`: `(σ * (132301/100000)) * |W| * log X ≤ ∑ n ∈ W, large n`.
- `hbig_of_density_log` — the same chain with coefficient `1` in place of `132301/100000`, for use when only `log P ≥ log X` is available.
- `density_needed` — `(1/100000) / (132301/100000) = 1/132301`, the same quotient as `(100000)⁻¹ * (100000/132301)`, and `< 1/1000`; closed by `norm_num`.

Kernel footprint: `[propext, Classical.choice, Quot.sound]` for all three declarations and for `densityBridgeDemo` — the output of `#print axioms` is pasted in the PR body. The module body intentionally carries **no** `#print axioms` command (the axiom audit is run from a probe file outside the module, as none of the existing kits keeps the command in its body).

## Model and harness (`CONTRIBUTING.md:289-292` format)

```
生成模型: DeepSeek-V4.1-Flash-1017
Harness: deepseek harness 0.3.0-rc.1
```

- Prepared inside a DeepSeek Harness session, with the model id and harness version above. Both files were built in a standalone Lake project mirroring the pinned CI workspace (`lean-toolchain` `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `LEAN_NUM_THREADS=1`): `lake build GoldbachCircleToolkit.DensityBridgeKit` and `lake build Examples.DensityBridgeKitDemo`, exit code 0 for each; the demo target is only buildable inside a tree where the `GoldbachCircleToolkit` module prefix exists. `#print axioms` covers the three module declarations and `densityBridgeDemo`, all `[propext, Classical.choice, Quot.sound]`.

## PR shard status

1. `lean/GoldbachCircleToolkit/DensityBridgeKit.lean` — present.
2. `lean/Examples/DensityBridgeKitDemo.lean` — present, and listed in `references` of `docs/catalog.d/DensityBridgeKit.json`.
3. `docs/catalog.d/DensityBridgeKit.json` — present (`id` / file name / `import` all `DensityBridgeKit`; `imports` is `["Mathlib"]`, matching the single direct import of the source).
4. `docs/attribution.d/DensityBridgeKit.md` — this file.

PR-time checks, all run at `ca5a019` + this shard, with the outputs pasted in the PR body: `python .github/scripts/main_guard.py` (PASS, exit 0), `python scripts/check_tool_catalog.py` (PASS, schema_version 1, exit 0), `python scripts/check_links.py` (4,080 links in 756 files, broken 0, exit 0). `verify.py` rebuilds every Tier-1 module and was therefore not run end to end here; the per-declaration axiom audit above is the substitute, and CI gate G1 re-runs the full tree.
