# StepanovSubgroupMixingKit

- **Nature**: Original pure-Mathlib formalisation of the polynomial Wronskian, Heath-Brown--Konyagin / Stepanov subgroup shift-intersection method, sub-square-root subgroup exponential sum fourth moment, and prime-density-1 doubling spectral gap (zero external axioms, zero `sorry`).
- **License**: Apache-2.0.
- **Builds on**: `OddModulusDoublingMixingKit` in `lean/GoldbachCircleToolkit/` and classical Stepanov / Heath-Brown--Konyagin (2000) polynomial method ideas.
- **Axioms**: strictly a subset of `[propext, Classical.choice, Quot.sound]`; verified on Lean `v4.36.0` with pinned Mathlib `fc4f59e5` via per-declaration axiom audit and `leanchecker -v`.
- **Generated with**: Antigravity (Gemini) assisting `@fenglihpj`; all proofs compiled locally with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` and verified by `ci_pr_gate.py`.
