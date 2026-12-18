# HeathBrownIdentityKitCore

## Summary

`GoldbachCircleToolkit.HeathBrownIdentityKitCore` proves the general Heath-Brown identity for
the von Mangoldt function on the Dirichlet convolution ring `ArithmeticFunction ℝ`, its
classical `K = 2` and `K = 3` specialisations, the support vanishing of the remainder below
`(U + 1) ^ K`, and the weighted finite-sum decomposition with and without the remainder.
The truncated Möbius function is the public `trunc` from
`GoldbachCircleToolkit.VaughanHeathBrownKitCore`. Every theorem is proved in Lean 4.36.0 from
Mathlib plus that Tier-1 kit, with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

For `K ≥ 1` and `U : ℕ`, with `M_U = trunc U μ`, `D_U = μ - M_U`, `ζ` the constant-one
arithmetic function and `log` the arithmetic function `n ↦ log n`, the main identity is

```
Λ = -∑_{j=1}^{K} (-1)^j * C(K,j) * M_U^j * ζ^(j-1) * log
      + D_U^K * ζ^(K-1) * log.
```

The proof shows `D_U * ζ = 1 - M_U * ζ`, hence `(1 - M_U * ζ)^K = (D_U * ζ)^K`,
multiplies both sides by `Λ`, expands the left side by the binomial theorem, and uses
`ζ * Λ = log` (the `R`-valued von Mangoldt/zeta relation).

## Important correction to the remainder term

The natural `Λ`-form of the remainder, `(-1)^K * D_U^K * ζ^(K-1) * Λ`, is **not** the
remainder of the identity. The correct remainder is the `log` form above. The `Λ`-form
formula with the factor `(-1)^K` is false: for `K = 1`, `U = 1`, `n = 6` the left side is
`Λ 6 = 0`, while the right side of the false formula is `2 * log 6` (equivalently, the main
terms and the `Λ`-remainder do not cancel at `n = 6`). The formula was checked numerically
for `K = 1, 2, 3, 4` and `U = 1, 2, 3`; the `log` form has no mismatches up to `n = 80`.

For this reason `heath_brown_identity` states the `log` remainder. The specification's
`heath_brown_remainder_zero_of_lt` statement with the `Λ` remainder is kept verbatim: it is
a true support statement (any convolution with `D_U^K` vanishes below `(U + 1)^K`), and the
matching `log`-remainder statement used by the finite-sum theorems is
`heath_brown_remainder_zero_of_lt_log`.

## Main declarations

1. **`heath_brown_identity`** — the general `K ≥ 1` identity above.
2. **`heath_brown_k2_identity`** — explicit `K = 2` expansion:
   `Λ = 2 • (M_U * log) - (M_U^2 * ζ * log) + (D_U^2 * ζ * log)`.
3. **`heath_brown_k3_identity`** — explicit `K = 3` expansion:
   `Λ = 3 • (M_U * log) - 3 • (M_U^2 * ζ * log) + (M_U^3 * ζ^2 * log) + (D_U^3 * ζ^2 * log)`.
4. **`heath_brown_remainder_zero_of_lt`** — for `n < (U + 1)^K`,
   `((D_U^K * ζ^(K-1)) * Λ) n = 0`.
5. **`heath_brown_remainder_zero_of_lt_log`** — for `n < (U + 1)^K`,
   `((D_U^K * ζ^(K-1)) * log) n = 0`.
6. **`heath_brown_finite_sum`** — for any weight `F : ℕ → ℝ` and `N`,
   `∑_{n ≤ N} Λ n * F n = -∑_{j=1}^K (-1)^j C(K,j) * ∑_{n ≤ N} (M_U^j * ζ^(j-1) * log) n * F n
   + ∑_{n ≤ N} (D_U^K * ζ^(K-1) * log) n * F n`.
7. **`heath_brown_finite_sum_of_lt`** — the same pure main-term decomposition with the
   remainder dropped when `N < (U + 1)^K`.

## Origin and independent authorship

Independently authored by `@ClaydenPyridine`; Apache-2.0; Mathlib plus the in-repository
Tier-1 kit `VaughanHeathBrownKitCore` (only its public `trunc` and its two support lemmas
are reused). The statements and proofs are standard analytic-number-theory arguments
(Dirichlet-series algebra and support induction); no proof bodies were copied from external
repositories.

## Relation to nearest kits

- `VaughanHeathBrownKitCore` (adjacent Vaughan machinery, not the `k ≥ 2` Heath-Brown
  identity) supplies the public truncated-Möbius definition `trunc` and
  `trunc_apply_of_le`/`trunc_apply_of_gt`; the present kit reuses them instead of declaring
  a duplicate truncation helper.
- `TruncatedLinnikDirichletKit` provides truncated Linnik convolution identities and
  `pow_succ_apply_eq_zero_of_support_ge`; the present kit is specific to the Heath-Brown
  decomposition of `Λ` with `M_U` and the remainder `D_U^K`.
- Does not duplicate any existing symbol: every declaration lives under
  `GoldbachCircleToolkit.HeathBrownIdentity`; the binomial, reindexing, and support lemmas
  are private.
- Companion demo file: `lean/Examples/HeathBrownIdentityKitCoreDemo.lean`.

## Verification

- Locally compiled `lean/GoldbachCircleToolkit/HeathBrownIdentityKitCore.lean` and
  `lean/Examples/HeathBrownIdentityKitCoreDemo.lean` under Lean 4.36.0
  (`leanprover/lean4:v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) with the
  pinned Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`); the `VaughanHeathBrownKitCore`
  ancestor was compiled in the same isolated output directory.
- `#print axioms` reports `[propext, Classical.choice, Quot.sound]` for both the six
  requested main theorems and the `log`-remainder companion; no `sorryAx`, `ofReduceBool`,
  or `trustCompiler` appears.
- No `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, global `@[simp]`, or
  full `import Mathlib`; imports are the three Mathlib modules used for `Λ`/`log`, divisors,
  and tactics plus the Tier-1 kit `GoldbachCircleToolkit.VaughanHeathBrownKitCore`.
- Passed `scripts/audit_statements.py`, `scripts/check_tool_catalog.py`,
  `scripts/check_links.py`, `scripts/check_tier1_imports.py`, `scripts/olean_budget.py`,
  `.github/scripts/main_guard.py`, and `scripts/ci_pr_gate.py` (G1–G5).
