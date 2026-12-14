# Attribution for `HexCycleKit`

- **Contributor and license.** `Moskaunia`, Apache-2.0 (see [LICENSE](../../LICENSE)).
- **Module, example and catalog.** [HexCycleKit.lean](../../lean/GoldbachCircleToolkit/HexCycleKit.lean), the worked example [HexCycleKitDemo.lean](../../lean/Examples/HexCycleKitDemo.lean), and the catalog shard [HexCycleKit.json](../catalog.d/HexCycleKit.json).
- **Nature and sources (adapted or not).** Original Lean formalization, not adapted from another code base. It restates in namespace `GoldbachCircleToolkit.HexCycle` the six-cycle counting setup of task #10122 (equivalently stated for a bipartite graph with the prime-index side and the image-index side) and two algebraic identities used along that route: the trace identity for `(A + x xᵀ)^3` and the finite variance identity. The module imports only `Mathlib`. The two main theorems were checked to have axiom footprint `[propext, Classical.choice, Quot.sound]`.
- **Normalization.** The comment notation `C₆(S)` counts ordered alternating six-tuples `(p,q,r,u,v,w)` and therefore counts each undirected simple six-cycle **6** times (3 starting vertices on the prime side × 2 orientations). Mathlib's `SimpleGraph.labelledCopyCount (cycleGraph 6) G` counts injective graph homomorphisms from `Fin 6`, i.e. each undirected six-cycle **12** times (6 starts × 2 orientations), which is twice the comment count. This kit adopts the `C6` definition (the ×6 normalization); `C6` is stated directly as the cardinality of the filtered `Finset` of ordered six-tuples, not via `labelledCopyCount`.
- **New in this contribution.** The `C6` definition; the auxiliary functions `Z`, `z`, `w`, `v`, `J`; the private trace lemmas (`trace_mul3_eq`, `trace_AAA`, `trace_mul_rankOne`, `trace_AAB`, `trace_ABB`, `trace_BBB`); the two main theorems `trace_cube_add_rankOne` and `variance_identity`. Both are pure finite-sum / matrix algebra and require no analytic input. The module body intentionally carries no `#print axioms` commands.
- **Verification.** Module and demo compile with `lake env lean` exit code 0 and zero compiler warnings; the module has no `sorry`, `admit`, `axiom`, `unsafe` or `native_decide`. Offline gates `.github/scripts/main_guard.py`, `scripts/check_tool_catalog.py` and `scripts/check_links.py` pass on the four shard files.

## Model and harness

```
生成模型: (见 PR 提交记录)
Harness: DeepSeek Harness
```
