# Attribution for `InverseCyclicWindowVarianceKit`

- **Contributor and license.** `Moskaunia`, Apache-2.0 (see [LICENSE](../../LICENSE)).
- **Module, example and catalog.** [InverseCyclicWindowVarianceKit.lean](../../lean/GoldbachCircleToolkit/InverseCyclicWindowVarianceKit.lean), the worked example [InverseCyclicWindowVarianceKitDemo.lean](../../lean/Examples/InverseCyclicWindowVarianceKitDemo.lean), and the catalog shard [InverseCyclicWindowVarianceKit.json](../catalog.d/InverseCyclicWindowVarianceKit.json).
- **Nature and sources (adapted).** Adapted from `goldbach-proofs`, `lean/Conjectures/Goldbach/InverseCyclicWindowVariance.lean`, last touched by commit `21c9434b4` ("Verify L-goldbach-inverse-cyclic-window-variance (Conjectures.Goldbach.InverseCyclicWindowVariance)", 2026-12-13; Apache-2.0, same license as this repository). The upstream file carries no copyright or author header; the license obligation is carried by the upstream `LICENSE` and by the module header here. Changes from upstream: moved into namespace `GoldbachCircleToolkit.InverseCyclicWindow`, renamed the main theorem to `inverseCyclicWindowVariance`, replaced the `(by classical exact ...)` gap-template wrapper by a direct theorem statement, exposed the three upstream `private` helper theorems `cyc_res`, `cyc_one` and `cyc_pair`, and reformatted whitespace. The proof body is the upstream proof. The module imports only `Mathlib`.
- **New in this contribution.** The public exposure of the three window-counting helpers and the worked example with four demonstration theorems (remainder identity, single-window count, pair-window overlap, and the full variance/aggregation statement).
- **Verification.** Module and demo compile with `lake env lean` exit code 0 and zero compiler warnings; the module has no `sorry`, `admit`, `axiom`, `unsafe` or `native_decide`. Offline gates `.github/scripts/main_guard.py`, `scripts/check_tool_catalog.py` and `scripts/check_links.py` pass on the four shard files.

## Model and harness

```
生成模型: (见 PR 提交记录)
Harness: DeepSeek Harness
```
