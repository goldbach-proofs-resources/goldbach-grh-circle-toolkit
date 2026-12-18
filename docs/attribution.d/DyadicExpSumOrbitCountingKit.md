# Attribution for `DyadicExpSumOrbitCountingKit`

- **Contributor and license.** `zhaojianqing93`, Apache-2.0.
- **Module and example.** [DyadicExpSumOrbitCountingKit.lean](../../lean/GoldbachCircleToolkit/DyadicExpSumOrbitCountingKit.lean) and [DyadicExpSumOrbitCountingKitDemo.lean](../../lean/Examples/DyadicExpSumOrbitCountingKitDemo.lean).
- **Sources.** Independent pure-Mathlib formalization of dyadic exponential sum two-block decomposition, Lipschitz cell oscillation bounds, dyadic Hoeffding exponential moment and continuous Lebesgue Gaussian tail measure bounds, exception-free odd-modulus sparse large-value counting, and `×2` orbit retention inequalities. Contains no task-specific spoilers or external axioms.
- **Verification.** Verified against pinned Lean 4.36.0 + Mathlib with `.olean` build, per-declaration axiom audit (standard axioms `[propext, Classical.choice, Quot.sound]` only), `to_delivery_fragment.py` (`local_check_proof` pass), and repository offline gates (`main_guard.py`, `check_tool_catalog.py`, `check_links.py`, `ci_pr_gate.py`, `unittest`).
