# Attribution for `CollisionEntropyUncertaintyKit`

- **Contributor and license.** `zhaojianqing93`, Apache-2.0.
- **Module and example.** [CollisionEntropyUncertaintyKit.lean](../../lean/GoldbachCircleToolkit/CollisionEntropyUncertaintyKit.lean) and [CollisionEntropyUncertaintyKitDemo.lean](../../lean/Examples/CollisionEntropyUncertaintyKitDemo.lean).
- **Sources.** Independent pure-Mathlib formalization of Cauchy–Schwarz Rényi-2 collision energy upper bounds (`renyi2_collision_mul_le`), diagonal lower bounds (`renyi2_diagonal_lower`), and two-sided collision entropy bounds under multiplicative convolution (`renyi2_entropy_mul_bounds`). Contains no task-specific spoilers or external axioms.
- **Verification.** Verified against pinned Lean 4.36.0 + Mathlib with `.olean` build, per-declaration axiom audit (standard axioms `[propext, Classical.choice, Quot.sound]` only), `to_delivery_fragment.py` clean export, and repository offline gates (`main_guard.py`, `check_tool_catalog.py`, `check_links.py`, `ci_pr_gate.py`, `unittest`).
