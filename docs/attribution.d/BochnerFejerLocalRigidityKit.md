# Attribution for `BochnerFejerLocalRigidityKit`

- **Contributor and license.** `zhaojianqing93`, Apache-2.0.
- **Module and example.** [BochnerFejerLocalRigidityKit.lean](../../lean/GoldbachCircleToolkit/BochnerFejerLocalRigidityKit.lean) and [BochnerFejerLocalRigidityKitDemo.lean](../../lean/Examples/BochnerFejerLocalRigidityKitDemo.lean).
- **Sources.** Independent pure-Mathlib formalization of squared and quartic (`k = 4`) Fejér convolution kernels, `(H * distInt θ)^(-8)` off-diagonal decay, main-lobe lower bounds `(4 / π²)^4`, Bochner non-negative autocorrelation shift maximization, and local window energy rigidity. Reuses `GoldbachCircleToolkit.ContinuousParseval` (`ContinuousParsevalTrigKit`) and `GoldbachCircleToolkit.distInt` / `fejerWeight` (`FejerSamplingKit`). Contains no task-specific spoilers or external axioms.
- **Verification.** Verified against pinned Lean 4.36.0 + Mathlib with `.olean` build, per-declaration axiom audit (standard axioms `[propext, Classical.choice, Quot.sound]` only), delivery fragment checks, and repository offline gates (`main_guard.py`, `check_tool_catalog.py`, `check_links.py`, `ci_pr_gate.py`, `unittest`).
