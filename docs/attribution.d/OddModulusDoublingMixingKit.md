# OddModulusDoublingMixingKit

- **Nature**: Original pure-Mathlib unification and formalisation (zero external axioms, zero `sorry`).
- **License**: Apache-2.0.
- **Builds on**: `ContinuousParsevalTrigKit`, `DyadicExpSumOrbitCountingKit`, `DyadicAlmostInvariantSpectralKit`, and `DyadicTotientMomentKit` in `lean/GoldbachCircleToolkit/`.
- **Axioms**: strictly a subset of `[propext, Classical.choice, Quot.sound]`; verified on Lean `v4.36.0` with pinned Mathlib `fc4f59e5` via per-declaration axiom audit and `leanchecker -v`.
- **Generated with**: Antigravity (Gemini) assisting `@fenglihpj`; all proofs compiled locally with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` and verified by `ci_pr_gate.py`.
