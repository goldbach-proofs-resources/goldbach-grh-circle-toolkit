# KloostermanWeilPrimeKit

- **Nature**: Original pure-Mathlib elementary proof of the prime-modulus Kloosterman Weil bound `|S(a, b; p)| <= 2 * sqrt(p)` via Hasse derivatives, Stepanov Artin--Schreier trace-fiber polynomials, and Carlitz degree-2 L-function logarithmic differentiation (zero étale cohomology, zero external axioms, zero `sorry`).
- **License**: Apache-2.0.
- **Builds on**: `KloostermanDispersionKit` in `lean/GoldbachCircleToolkit/` and the elementary Stepanov--Bombieri / Carlitz (1969) method.
- **Axioms**: strictly a subset of `[propext, Classical.choice, Quot.sound]`; verified on Lean `v4.36.0` with pinned Mathlib `fc4f59e5` via per-declaration axiom audit and `leanchecker -v`.
- **Generated with**: Antigravity (Gemini) assisting `@fenglihpj`; all proofs compiled locally with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` and verified by `ci_pr_gate.py`.
