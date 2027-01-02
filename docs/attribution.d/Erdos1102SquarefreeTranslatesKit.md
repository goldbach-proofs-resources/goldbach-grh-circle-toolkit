# Erdos1102SquarefreeTranslatesKit

- **Nature**: Original pure-Mathlib zero-PNT formalisation of the internal research record `docs/attempts/2026-12-24-erdos1102-squarefree-translates.md` (zero external axioms, zero `sorry`).
- **License**: Apache-2.0.
- **Inspired by**: `docs/attempts/2026-12-24-erdos1102-squarefree-translates.md` and van Doorn--Tao, arXiv:2512.01087 (2025), using `BrunPureSieveKit`, `ChebyshevThetaKit`, `MertensElementaryKit`, and `SquarefreeMobiusSieveKit` in `lean/GoldbachCircleToolkit/`.
- **Axioms**: strictly a subset of `[propext, Classical.choice, Quot.sound]`; verified on Lean `v4.36.0` with pinned Mathlib `fc4f59e5` via per-declaration axiom audit and `leanchecker -v`.
- **Generated with**: Antigravity (Gemini) assisting `@fenglihpj`; all proofs compiled locally with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` and verified by `ci_pr_gate.py`.
