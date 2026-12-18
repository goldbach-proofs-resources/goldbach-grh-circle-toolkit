# VaughanHeathBrownKitCore

## Summary

`GoldbachCircleToolkit.VaughanHeathBrownKitCore` is a pure-Mathlib Lean 4.36.0 toolkit for the Vaughan identity and its finite weighted-sum expansions. It contains:

1. `trunc` and its support lemmas `trunc_apply_of_le` / `trunc_apply_of_gt` (no global `@[simp]` attributes).
2. `vaughan_identity`: the Dirichlet-convolution decomposition
   `Λ = Λ_{≤V} + μ_{≤U} * log - (μ_{≤U} * Λ_{≤V}) * ζ + (μ - μ_{≤U}) * (Λ - Λ_{≤V}) * ζ`.
3. The finite sums `vaughanShortTerm`, `vaughanTypeISum`, `vaughanTypeI2Sum`, `vaughanTypeIISum`, their arithmetic-function identities, and `vaughan_finite_sum` for arbitrary `F : Nat → Real`.
4. `vaughan_typeI_double_sum`: explicit reindexing of `vaughanTypeISum` to
   `∑ d ∈ Icc 1 (min U N), ∑ m ∈ Icc 1 (N / d), μ(d) * log(m) * F(d * m)`.
5. `vaughan_typeII_double_sum`: explicit bilinear reindexing of `vaughanTypeIISum` to
   `∑ m ∈ Ioc U N, ∑ k ∈ Ioc V (N / m), ∑ c ∈ Icc 1 (N / (m * k)), μ(m) * Λ(k) * F(m * k * c)`.

The Type I and Type II reindexings are proved with finite Finset bijections between `Nat.divisorsAntidiagonal` and product-filtered ranges; they do not assume analytic estimates, GRH, or any unproved number-theory input.

## Origin and independent authorship

Independently authored by `@ClaydenPyridine`; Apache-2.0. No proof bodies were copied from external repositories. The module imports only the minimal Mathlib modules `Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt`, `Mathlib.NumberTheory.Divisors`, and `Mathlib.Tactic` (no full `import Mathlib`).

## Relation to nearest kits and digests

- Complements `VaughanSumRegroupKit` (coefficient-sum regrouping and truncated Möbius complement duality) and `MontgomeryTheorem1973Kit` (Montgomery-Vaughan mean-value bounds) by providing the arithmetic-function Vaughan identity and explicit Type I/II double-sum forms.
- Does not duplicate the `VaughanSumRegroupKit` declarations; symbol names are under `GoldbachCircleToolkit.VaughanHeathBrownKitCore`.
- Companion worked examples: `lean/Examples/VaughanHeathBrownKitCoreDemo.lean`.

## Verification

- The module and demo are compiled under Lean 4.36.0 with Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; both have zero `sorry`, zero custom axioms, and the demo `#print axioms` shows only `[propext, Classical.choice, Quot.sound]` for the main theorems.
- Offline gates: `.github/scripts/main_guard.py`, `scripts/audit_statements.py` (zero HIGH), `scripts/check_tool_catalog.py`, `scripts/check_links.py`, `scripts/check_guards.py`, `scripts/check_tier1_imports.py`, `scripts/olean_budget.py`, and `scripts/ci_pr_gate.py` are run locally; CI `pr-auto-gate` is the final authority.
- Static guard scan: no `sorry`, `admit`, custom `axiom`, `unsafe`, `native_decide`, forbidden positivity-lemma spelling, double quotes in Lean sources, or full-`Mathlib` import.
