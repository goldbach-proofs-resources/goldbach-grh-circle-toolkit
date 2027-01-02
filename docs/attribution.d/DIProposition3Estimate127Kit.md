# DIProposition3Estimate127Kit

- **Nature**: Original pure-Mathlib assembly discharging Deshouillers--Iwaniec (1982) Proposition 3 estimate `(1.27)` across the full range `0 < theta < 2`, `1 <= c < N` (zero external axioms, zero `sorry`).
- **License**: Apache-2.0.
- **Builds on**: `DIProposition3RangeKit`, `DIProposition3CauchySchwarzKit`, `DIPoissonSummationKit`, `DIIntegrationByPartsKit`, `DIProposition3DualIntegralKit`, `DIZeroFrequencyEpsKit`, and `DIProposition3RowSumEpsilonKit` in `lean/GoldbachCircleToolkit/`, following Deshouillers--Iwaniec, *Invent. Math.* **70** (1982), 219--288, Proposition 3.
- **Axioms**: strictly a subset of `[propext, Classical.choice, Quot.sound]`; verified on Lean `v4.36.0` with pinned Mathlib `fc4f59e5` via per-declaration axiom audit and `leanchecker -v`.
- **Generated with**: Antigravity (Gemini) assisting `@fenglihpj`; all proofs compiled locally with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` and verified by `ci_pr_gate.py`.
