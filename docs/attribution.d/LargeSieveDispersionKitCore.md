# LargeSieveDispersionKitCore

## Summary

`GoldbachCircleToolkit.LargeSieveDispersionKitCore` provides the finite-dimensional linear-algebraic engines used by the large sieve, the Schur test, the Halász–Montgomery large-values inequality, and the bilinear dispersion method. All statements are finite-sum and unconditional: no analytic conjecture, background hypothesis, external axiom, or upstream proof body is assumed. Every theorem is proved in Lean 4.36.0 from Mathlib only, with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Finite `L²` duality principle** (`duality_principle_l2`):
   - For a matrix `C : ι → κ → ℂ` and `Δ ≥ 0`, the operator bound
     `∑ i, ‖∑ j, C i j * a j‖ ^ 2 ≤ Δ * ∑ j, ‖a j‖ ^ 2` for every `a` is equivalent to the
     conjugate-transpose bound `∑ j, ‖∑ i, star (C i j) * b i‖ ^ 2 ≤ Δ * ∑ i, ‖b i‖ ^ 2` for every `b`.
   - The proof normalizes the adjoint weights and uses the exact pairing identity
     `∑ i, (C a) i * star (b i) = ∑ j, a j * star ((C* b) j)`.
2. **Schur test** (`schur_test_l2`):
   - If every row absolute sum of `C` is at most `R` and every column absolute sum is at most `S`, then
     `∑ i, ‖∑ j, C i j * a j‖ ^ 2 ≤ R * S * ∑ j, ‖a j‖ ^ 2`.
   - Proved by a weighted Cauchy–Schwarz inequality `(∑ √u_j √u_j v_j)^2 ≤ (∑ u_j)(∑ u_j v_j^2)`.
3. **Halász–Montgomery large values** (`halasz_montgomery_large_values`, `gramEntry`,
   `largeValueSet`, `halasz_montgomery_offdiag_split`, `halasz_montgomery_row_max`,
   `halasz_montgomery_diag_offdiag`):
   - With the Gram entries `gramEntry C i₁ i₂ = ∑ j, C i₁ j * star (C i₂ j)` and the large-value set
     `largeValueSet C a V = {i : V ≤ ‖∑ j, C i j * a j‖}`, one has
     `V ^ 2 * |R| ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * ∑ i₁ ∈ R, ∑ i₂ ∈ R, ‖gramEntry C i₁ i₂‖`.
   - `halasz_montgomery_offdiag_split` separates the diagonal contribution `∑ j, ‖C i j‖ ^ 2` from
     the off-diagonal Gram terms summed over `(largeValueSet C a V).erase i₁`.
   - `halasz_montgomery_row_max` bounds the Gram sum by a maximum row sum `M`:
     `V ^ 2 * |R| ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * (|R| * M)`.
   - `halasz_montgomery_diag_offdiag` gives the explicit diagonal/off-diagonal scalar bound
     `V ^ 2 * |R| ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * (|R| * D + |R| * (|R| - 1) * δ)`.
4. **Bilinear dispersion bound** (`bilinear_dispersion_bound`, `bilinear_dispersion_energy_eq`):
   - For finite sets `M, N`, weights `a : μ → ℂ`, `b : ν → ℂ`, and a kernel `K : μ → ν → ℂ`,
     Cauchy–Schwarz in `m` followed by expansion of the row energy in `n` yields
     `‖∑ m ∈ M, a m * ∑ n ∈ N, b n * K m n‖ ^ 2 ≤ (∑ m ∈ M, ‖a m‖ ^ 2) *
     (∑ n₁ ∈ N, ∑ n₂ ∈ N, b n₁ * star (b n₂) * ∑ m ∈ M, K m n₁ * star (K m n₂)).re`.
   - The identity `bilinear_dispersion_energy_eq` shows that the complex dispersion double sum is
     exactly the real row energy `∑ m ∈ M, ‖∑ n ∈ N, b n * K m n‖ ^ 2` cast into `ℂ`; this is why
     the bound takes the real part of the complex sum. It is the finite form of the
     diagonal/off-diagonal decorrelation step used in dispersion estimates for Type II bilinear sums.

## Origin and independent authorship

Independently authored by `@ClaydenPyridine`; Apache-2.0; Mathlib only.

This kit was written from scratch in this repository. The statements and proofs are standard
finite-dimensional arguments (conjugate-transpose duality, weighted Cauchy–Schwarz, Gram
expansion, and Cauchy–Schwarz in the dispersion variable); no proof bodies were copied from
external repositories.

## Relation to nearest kits

- Complements the large-sieve and large-values line: `MixedLargeSieveKit` (certificate-based mixed
  large-sieve bounds), `CrossSchurKit` (cross-Gram Schur bounds), and
  `LargeValuesRankinSieveKit` (weighted Halász–Montgomery duality with a separate coefficient
  family and arbitrary finite index set). The present kit is the unweighted operator/duality core
  with an exact large-value set and explicit scalar corollaries; its
  `halasz_montgomery_large_values` is the finite `L²` specialisation of
  `LargeValuesRankinSieve.halasz_montgomery_large_values` and is stated in terms of the matrix
  `C` alone, so downstream Type II and large-sieve arguments can invoke it without auxiliary
  coefficient families.
- `WeilDispersionKit` and `KloostermanDispersionKit` provide arithmetic dispersion estimates;
  `bilinear_dispersion_bound` is the general finite bilinear Cauchy–Schwarz reduction underlying
  such estimates.
- Does not duplicate any existing symbol in the root namespace: every definition and theorem is
  inside `GoldbachCircleToolkit.LargeSieveDispersion`.
- Companion demo file: `lean/Examples/LargeSieveDispersionKitCoreDemo.lean`.

## Verification

- Locally compiled both `lean/GoldbachCircleToolkit/LargeSieveDispersionKitCore.lean` and
  `lean/Examples/LargeSieveDispersionKitCoreDemo.lean` under Lean 4.36.0 (`leanprover/lean4:v4.36.0`)
  with the pinned Mathlib; verified zero `sorry`, zero compiler warnings, and standard axioms only
  (`propext`, `Classical.choice`, `Quot.sound`) via `#print axioms` for all main theorems.
- Imports are minimal (`Mathlib.Analysis.Complex.Basic`,
  `Mathlib.Algebra.Order.BigOperators.Ring.Finset`,
  `Mathlib.Algebra.BigOperators.Group.Finset.Basic`, `Mathlib.Tactic`); there is no full
  `import Mathlib`.
- Passed `scripts/audit_statements.py`, `scripts/check_guards.py`, `scripts/check_tool_catalog.py`,
  `scripts/check_links.py`, `scripts/check_tier1_imports.py`, `scripts/olean_budget.py`, and
  `.github/scripts/main_guard.py`.
