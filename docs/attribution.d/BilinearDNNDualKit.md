# Attribution for `BilinearDNNDualKit`

- **Contributor and license.** `zhaojianqing93`, Apache-2.0.
- **Module and example.** [BilinearDNNDualKit.lean](../../lean/GoldbachCircleToolkit/BilinearDNNDualKit.lean) and [BilinearDNNDualKitDemo.lean](../../lean/Examples/BilinearDNNDualKitDemo.lean).
- **Sources.** Independent pure-Mathlib formalization of bilinear doubly-nonnegative (`DNN`) spectral dual quadratic form bounds, absolute and diagonal-preserving Gershgorin inequalities for symmetric matrices, and Diophantine near-collision bounds `|k₁ p₂ - k₂ p₁| ≤ C` on 4D boxes. Contains no task-specific spoilers or external axioms.
- **Verification.** Verified against pinned Lean 4.36.0 + Mathlib with `.olean` build, per-declaration axiom audit (standard axioms `[propext, Classical.choice, Quot.sound]` only), `to_delivery_fragment.py` clean export, and repository offline gates (`main_guard.py`, `check_tool_catalog.py`, `check_links.py`, `ci_pr_gate.py`, `unittest`).
