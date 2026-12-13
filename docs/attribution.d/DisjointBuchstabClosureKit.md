# Attribution for `DisjointBuchstabClosureKit`

- **Contributor and license.** `zhaojianqing93`, Apache-2.0.
- **Module and example.** [DisjointBuchstabClosureKit.lean](../../lean/GoldbachCircleToolkit/DisjointBuchstabClosureKit.lean) and [DisjointBuchstabClosureKitDemo.lean](../../lean/Examples/DisjointBuchstabClosureKitDemo.lean).
- **Sources.** Independent pure-Mathlib formalization of the pairwise-disjoint `Nat.minFac` fiber partition of `z₀`-rough composites, disjoint Buchstab `L²` energy upper bounds, and measure-theoretic Cauchy–Schwarz `M_{2,4}` support-size criteria. Reuses `DiscreteMomentAndCarryDecoherenceKit.finset_cs_support_lower`. Contains no task-specific spoilers or external axioms.
- **Verification.** Verified against pinned Lean 4.36.0 + Mathlib with `.olean` build, per-declaration axiom audit (standard axioms `[propext, Classical.choice, Quot.sound]` only), `to_delivery_fragment.py` clean export, and repository offline gates (`main_guard.py`, `check_tool_catalog.py`, `check_links.py`, `ci_pr_gate.py`, `unittest`).
