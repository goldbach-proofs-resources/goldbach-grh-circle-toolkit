# Attribution for `DyadicShiftOperatorSpectralInverseKit`

- **Contributor and license.** `zhaojianqing93`, Apache-2.0.
- **Module and example.** [DyadicShiftOperatorSpectralInverseKit.lean](../../lean/GoldbachCircleToolkit/DyadicShiftOperatorSpectralInverseKit.lean) and [DyadicShiftOperatorSpectralInverseKitDemo.lean](../../lean/Examples/DyadicShiftOperatorSpectralInverseKitDemo.lean).
- **Sources.** Independent pure-Mathlib formalization of the binary run-boundary count `bitRunBoundaries`, parity-isolated jump subsets `isolatedJumpIndices`, dyadic shift distance lower bound `distInt_dyadicShift_ge_sixth`, and the spectral inverse lower bound `dyadicShiftOp_eigen_realPart_lower`. Reuses `GoldbachCircleToolkit.distInt` from `FejerSamplingKit`. Contains no task-specific spoilers or external axioms.
- **Verification.** Verified against pinned Lean 4.36.0 + Mathlib with `.olean` build, per-declaration axiom audit (standard axioms `[propext, Classical.choice, Quot.sound]` only), `to_delivery_fragment.py` clean export, and repository offline gates (`main_guard.py`, `check_tool_catalog.py`, `check_links.py`, `ci_pr_gate.py`, `unittest`).
