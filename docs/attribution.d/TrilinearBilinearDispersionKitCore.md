# TrilinearBilinearDispersionKitCore

## Summary

`GoldbachCircleToolkit.TrilinearBilinearDispersionKitCore` supplies the finite Type III
trilinear machinery that complements the bilinear dispersion engine of
`GoldbachCircleToolkit.LargeSieveDispersionKitCore`. Everything is stated over finite
sets with complex weights and is unconditional: no analytic conjecture, background
hypothesis, external axiom, or upstream proof body is assumed. Every declaration is
proved in Lean 4.36.0 from Mathlib only, with standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`).

1. **Type III regrouping identities** (`trilinear_sum_regroup_first`,
   `trilinear_sum_regroup_pair`):
   - For finite sets `X, Y, Z`, weights `a : α → ℂ`, `b : β → ℂ`, `c : γ → ℂ`, and a
     trilinear kernel `K : α → β → γ → ℂ`,
     `∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, a x * b y * c z * K x y z` equals
     `∑ x ∈ X, a x * ∑ p ∈ Y ×ˢ Z, (b p.1 * c p.2) * K x p.1 p.2` (grouping
     `(α, β × γ)`), and also equals
     `∑ p ∈ X ×ˢ Y, (a p.1 * b p.2) * ∑ z ∈ Z, c z * K p.1 p.2 z` (grouping
     `(α × β, γ)`).
2. **Row-correlation kernel and trilinear dispersion** (`trilinearCorrelation`,
   `trilinear_dispersion_bound`):
   - `trilinearCorrelation X K y₁ z₁ y₂ z₂ = ∑ x ∈ X, K x y₁ z₁ * star (K x y₂ z₂)`.
   - Applying `LargeSieveDispersion.bilinear_dispersion_bound` to the product index
     `Y × Z` with combined weight `(y, z) ↦ b y * c z` gives
     `‖∑ x ∈ X, a x * ∑ y ∈ Y, ∑ z ∈ Z, b y * c z * K x y z‖ ^ 2 ≤
     (∑ x ∈ X, ‖a x‖ ^ 2) *
     (∑ y₁ y₂ z₁ z₂, b y₁ * star (b y₂) * c z₁ * star (c z₂) *
     ∑ x ∈ X, K x y₁ z₁ * star (K x y₂ z₂)).re`.
3. **Iterated dispersion and fourth-power energy** (`iterated_bilinear_dispersion_fourth_pow`,
   `trilinear_dispersion_diag_offdiag_split`):
   - A second Cauchy–Schwarz step in the product variable bounds the square of the row
     energy by `(∑ y, ‖b y‖ ^ 2) * (∑ z, ‖c z‖ ^ 2)` times the real part of the
     quadruple correlation kernel
     `∑ y₂ z₂ y₃ z₃, star (b y₂) * b y₃ * star (c z₂) * c z₃ *
     ∑ y₁ z₁, trilinearCorrelation X K y₁ z₁ y₂ z₂ *
     star (trilinearCorrelation X K y₁ z₁ y₃ z₃)`.
     Consequently `‖∑ x, ∑ y, ∑ z, a x * b y * c z * K x y z‖ ^ 4 ≤
     (∑ x, ‖a x‖ ^ 2) ^ 2 * (∑ y, ‖b y‖ ^ 2) * (∑ z, ‖c z‖ ^ 2)` times the same
     kernel sum.
   - `trilinear_dispersion_diag_offdiag_split` writes the kernel sum as the diagonal
     contribution `∑ y₂ z₂, ‖b y₂‖ ^ 2 * ‖c z₂‖ ^ 2 *
     ∑ y₁ z₁, ‖trilinearCorrelation X K y₁ z₁ y₂ z₂‖ ^ 2` plus the off-diagonal
     contribution over `(y₂, z₂) ≠ (y₃, z₃)`, with the `if` condition displayed
     explicitly.
4. **Hyperbolic product kernel** (`hyperbolicProductKernel`,
   `trilinear_hyperbolic_dispersion_bound`):
   - `hyperbolicProductKernel N F x y z = if x * y * z ≤ N then F (x * y * z) else 0`
     on `ℕ`, and `trilinear_hyperbolic_dispersion_bound` specializes
     `trilinear_dispersion_bound` to this kernel over finite sets `X, Y, Z : Finset ℕ`,
     giving the dispersion interface for the hyperbolic region `x * y * z ≤ N`
     (the triple-term shape used by the `K = 3` Heath-Brown decomposition).

## Origin and independent authorship

Independently authored by `@ClaydenPyridine`; Apache-2.0; Mathlib only.

The module was written from scratch in this repository. The only imported toolkit
result is the public bilinear dispersion engine of
`GoldbachCircleToolkit.LargeSieveDispersionKitCore`; all new regrouping, correlation,
and iterated-dispersion statements are proved in this file. No proof bodies were
copied from external repositories.

## Relation to nearest kits

- `LargeSieveDispersionKitCore` (merged) provides the single bilinear dispersion step
  (`bilinear_dispersion_bound`, `bilinear_dispersion_energy_eq`) and the large-values
  engine. This kit reuses that public theorem and adds the trilinear regrouping,
  the trilinear bound, the second dispersion step to the fourth power, and the
  hyperbolic kernel specialization; it does not redefine any helper of that module.
- `VaughanLargeSieveBridgeKitCore` covers the Vaughan Type I/II decomposition and
  its two-variable `[u * v ≤ N] F (u * v)` kernel. This kit handles the genuinely
  three-variable kernel `K x y z`, the product index `Y × Z`, and the quadratic
  correlation kernel needed for the iterated fourth-power bound.
- `KloostermanDispersionKit`, `WeilDispersionKit`, `BilinearDNNDualKit`, and
  `ReflectionParityGramKit` treat arithmetic dispersion, dual quadratic forms, and
  parity Gram kernels; none of them defines a trilinear finite sum or the hyperbolic
  triple-product kernel.
- Every new definition and theorem lives in the dedicated namespace
  `GoldbachCircleToolkit.TrilinearDispersion`, so there is no root-namespace collision.
- Companion demo file: `lean/Examples/TrilinearBilinearDispersionKitCoreDemo.lean`.

## Verification

- Locally compiled `lean/GoldbachCircleToolkit/TrilinearBilinearDispersionKitCore.lean`
  and `lean/Examples/TrilinearBilinearDispersionKitCoreDemo.lean` under Lean 4.36.0
  (`leanprover/lean4:v4.36.0`) with the pinned Mathlib; zero `sorry`, zero compiler
  warnings, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) via
  `#print axioms` for all six main theorems.
- Imports are minimal and precise (`Mathlib.Analysis.Complex.Basic`,
  `Mathlib.Algebra.Order.BigOperators.Ring.Finset`,
  `Mathlib.Algebra.BigOperators.Group.Finset.Sigma`, `Mathlib.Data.Finset.Erase`,
  `Mathlib.Tactic`, and `GoldbachCircleToolkit.LargeSieveDispersionKitCore`); there is
  no full `import Mathlib`.
- Passed the repository gates: `scripts/audit_statements.py --fail-on high`,
  `scripts/check_tool_catalog.py`, `scripts/check_links.py`,
  `scripts/check_tier1_imports.py`, `scripts/olean_budget.py`,
  `.github/scripts/main_guard.py`, `scripts/ci_pr_gate.py evaluate`, and
  `python -m unittest discover -s tests`.
