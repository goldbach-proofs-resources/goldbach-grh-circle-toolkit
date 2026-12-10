# Attribution for `DyadicMultiplicativeFourierL1Kit`

- **Contributor and license.** `zhaojianqing93`, Apache-2.0.
- **Module and example.** [DyadicMultiplicativeFourierL1Kit.lean](../../lean/GoldbachCircleToolkit/DyadicMultiplicativeFourierL1Kit.lean) and [DyadicMultiplicativeFourierL1KitDemo.lean](../../lean/Examples/DyadicMultiplicativeFourierL1KitDemo.lean).
- **Sources.** Independent pure-Mathlib formalization of the exact cosine-product DFT factorization and the 2-step Cauchy–Schwarz `L¹` Fourier compression `∑_{ξ < 2^m} ‖ĝ(ξ)‖ ≤ √2 · (2 + √2)^(m/4)` (`exponent ≈ 0.442885 < 1/2`) for arbitrary 0-cutwidth `2`-multiplicative phase functions on `ℤ / 2^m ℤ`. Reuses `GoldbachCircleToolkit.ContinuousParseval.eChar` from `ContinuousParsevalTrigKit`. Contains no task-specific spoilers or external axioms.
- **Verification.** Verified against pinned Lean 4.36.0 + Mathlib with `.olean` build, per-declaration axiom audit (standard axioms `[propext, Classical.choice, Quot.sound]` only), `to_delivery_fragment.py` clean export, and repository offline gates (`main_guard.py`, `check_tool_catalog.py`, `check_links.py`, `ci_pr_gate.py`, `unittest`).
