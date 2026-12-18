# VaughanLargeSieveBridgeKitCore

## Summary

`GoldbachCircleToolkit.VaughanLargeSieveBridgeKitCore` bridges the finite
Vaughan decomposition of `VaughanHeathBrownKitCore` to the finite-dimensional
large-sieve and dispersion engines of `LargeSieveDispersionKitCore`. It is a
genuine composition: the module directly imports both endpoint kits and uses
their declarations, while adding the missing Type II regrouping and
large-values interfaces. The namespace is
`GoldbachCircleToolkit.VaughanLargeSieveBridge`.

1. **Type I norm bounds.**
   - `vaughanTypeIComplex` is the complex double sum
     `∑ d ∈ (0, min U N], μ(d) * ∑ m ∈ (0, N / d], log(m) * F(d * m)`.
   - `vaughan_typeI_norm_bound` is the outer triangle inequality keeping the
     exact Moebius modulus: the norm is at most
     `∑ d ∈ (0, min U N], ‖μ(d)‖ * ‖inner d‖`.
   - `vaughan_typeI_norm_bound_expanded` removes the Moebius factor using
     `‖μ(d)‖ ≤ 1` and brings the triangle inequality inside each inner sum.
   - `vaughan_typeI_bound_of_inner_bound` turns any uniform inner bound
     `‖inner d‖ ≤ B d` into `‖Type I‖ ≤ ∑ d, B d`.
   - `vaughan_typeI_ofReal` identifies the complex sum of a real-valued `F`
     with the cast of `VaughanHeathBrownKitCore.vaughanTypeISum`, whose double
     sum is `vaughan_typeI_double_sum` of that kit.

2. **Type II bilinear regrouping.**
   - `vaughanTypeIITriple` is the complex triple sum over
     `m ∈ (U, N]`, `k ∈ (V, N / m]`, `c ∈ [1, N / (m * k)]` with weight
     `μ(m) Λ(k) F(m * k * c)`.
   - `vaughanTypeIIDivisorCoeff V v = ∑ k ∈ divisors v, V < k, Λ(k)` is the
     divisor-convolution coefficient `b_V(v)`.
   - `vaughan_typeII_bilinear_regroup` proves the exact identity
     `vaughanTypeIITriple U V N F = vaughanTypeIIBilinear U V N F`, where the
     right side is
     `∑ u ∈ (U, N], ∑ v ∈ (V, N / u], μ(u) b_V(v) F(u * v)`.
     The proof reindexes `v = k * c` by a bijection between divisor-filtered
     sigma sets; it does not rely on the earlier real-valued triple sum.
   - `vaughan_typeII_ofReal` identifies the complex triple sum of a
     real-valued `F` with the cast of `VaughanHeathBrownKitCore.vaughanTypeIISum`
     (normal form `vaughan_typeII_double_sum`).

3. **Dispersion bounds for Type II.**
   - `vaughanTypeIIKernel N F u v = if u * v ≤ N then F (u * v) else 0` turns
     the triangular weight `u * v ≤ N` into a rectangle kernel.
   - `vaughan_typeII_dispersion_bound` applies
     `LargeSieveDispersion.bilinear_dispersion_bound` on the rectangles
     `(U, N]` and `(V, N]` and gives the Gram-form bound
     `‖Type II‖ ^ 2 ≤ (∑ u, ‖μ(u)‖ ^ 2) * Re Gram`.
   - `vaughan_typeII_dispersion_bound_card` replaces the Moebius square mass by
     the cardinality `|(U, N]|` using `‖μ(u)‖ ≤ 1`.
   - `vaughan_typeII_energy_bound` and `vaughan_typeII_energy_bound_card` use
     `LargeSieveDispersion.bilinear_dispersion_energy_eq` to rewrite the Gram
     double sum as the row energy
     `∑ u ∈ (U, N], ‖∑ v ∈ (V, N / u], b_V(v) F(u * v)‖ ^ 2`; since
     `b_V` expands into `k > V` and `c ≥ 1`, this is the squared
     `(∑_{k, c} |Λ(k) F(m k c)|)` row mass, and taking square roots gives the
     `‖μ‖_2`-times-`row energy` square-root form of the large-sieve dual bound.

4. **Dyadic decomposition and dyadic dispersion.**
   - `vaughanDyadicBlock i = [2 ^ i, 2 ^ (i + 1))` and
     `vaughanTypeIIDyadicSet U N i = (U, N] ∩ [2 ^ i, 2 ^ (i + 1))`.
   - `vaughan_typeII_dyadic_decomposition` is the exact partition of the Type II
     bilinear sum into the pieces `vaughanTypeIIDyadicBlock U V N F i` for
     `i < Nat.log 2 N + 1`.
   - `vaughan_typeII_dyadic_dispersion_bound` applies the dispersion bound on
     each block. A block has at most `2 ^ i` elements and `2 ^ i ≤ u` on the
     block, so the block contributions telescope to
     `‖Type II‖ ^ 2 ≤ (Nat.log 2 N + 1) * ∑ u ∈ (U, N], u * ‖inner u‖ ^ 2`.
     The factor `Nat.log 2 N + 1` is the number of dyadic blocks; it is the
     explicit clean constant replacing a cruder `log ^ 2` dyadic loss.

5. **Halász–Montgomery large values.**
   - For a finite family of frequencies `r : ι`,
     `vaughanTypeIIFrequencyMatrix U V N F` has entries
     `C(r, u) = ∑ v ∈ (V, N], b_V(v) K_{F r}(u, v)` for
     `u : {u : Nat // u ∈ (U, N]}`.
   - `vaughanTypeIILargeValueSet U V N F V₀` is
     `LargeSieveDispersion.largeValueSet` for this matrix and the Moebius
     coefficient vector.
   - `mem_vaughanTypeIILargeValueSet` identifies membership with
     `V₀ ≤ ‖vaughanTypeIIBilinear U V N (F r)‖`.
   - `vaughan_typeII_large_values_bound` applies
     `LargeSieveDispersion.halasz_montgomery_large_values` and yields
     `V₀ ^ 2 * |R| ^ 2 ≤ (∑ u, ‖μ(u)‖ ^ 2) * ∑ r₁, r₂ ∈ R, ‖gramEntry C r₁ r₂‖`.
     `vaughan_typeII_large_values_bound_card` bounds the coefficient mass by
     `|(U, N]|`.

## Origin and independent authorship

Independently authored by `@ClaydenPyridine`; Apache-2.0; targeted Mathlib
imports plus the two toolkit endpoint modules. The module was written from
scratch for this repository. No proof bodies were copied from external
repositories. It assumes no unproved conjecture, GRH hypothesis, or full
`Mathlib` import, and uses no `sorry`, `admit`, custom `axiom`,
`native_decide`, or global `@[simp]` attribute.

## Relation to nearest kits

- `VaughanHeathBrownKitCore` (endpoint, imported): supplies the arithmetic
  function truncation, `vaughan_identity`, `vaughanTypeISum`, `vaughanTypeIISum`,
  and the real double-sum normal forms `vaughan_typeI_double_sum` and
  `vaughan_typeII_double_sum`. The bridge adds complex Type I/II sums,
  `vaughan_typeI_ofReal`, `vaughan_typeII_ofReal`, and the new bilinear
  regrouping; it does not restate the real double sums.
- `LargeSieveDispersionKitCore` (endpoint, imported): supplies
  `gramEntry`, `largeValueSet`, `mem_largeValueSet`,
  `bilinear_dispersion_bound`, `bilinear_dispersion_energy_eq`, and
  `halasz_montgomery_large_values`. The bridge specialises these engines to the
  Type II kernel and coefficients rather than reproving any engine.
- `VaughanWeightedBoundKit.first_typeI_sum_bound` is an adjacent specific
  weighted/prefix-sum Type I bound with a `2 * log N` loss and prefix-sum
  hypotheses. The present Type I theorems use the full inner sum directly and
  give the sharp triangle-inequality form `∑ ‖μ(d)‖ * ‖inner d‖` and the
  inner-bound wrapper; they do not duplicate that prefix-sum estimate.
- `PrescribedResiduePacketsAC.apVaughanHead_norm_le` is an arithmetic
  progression head bound for a specific truncated von Mangoldt sum; it is not
  used or restated here.
- `VaughanSumRegroupKit` provides algebraic coefficient-sum bookkeeping; the
  regrouping here is the specific Type II `(m, k, c) ↦ (u, v)` divisor
  convolution identity with `b_V`, proved by an explicit sigma-set bijection.
- `LargeValuesRankinSieve` has its own weighted Halász–Montgomery family; the
  Type II large-values theorem here is a direct specialization of the
  `LargeSieveDispersionKitCore` engine through the frequency matrix rather
  than a restatement of that weighted family.

## Companion example

`lean/Examples/VaughanLargeSieveBridgeKitCoreDemo.lean` contains concrete
instantiations at `U, V, N` such as `(3, 10)`, `(2, 6)`, and `(2, 8)`, checks
the dyadic blocks `[2, 4)` and `[4, 8)`, shows that the zero frequency family
has an empty large-value set, and prints `#print axioms` for every public
theorem of the module.

## Verification

- Compiled the module and the demo under Lean 4.36.0 with the pinned Mathlib
  (`leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`),
  with zero compiler errors and zero warnings.
- All 15 public `#print axioms` outputs are
  `[propext, Classical.choice, Quot.sound]`.
- Passed `scripts/audit_statements.py`, `scripts/check_tool_catalog.py`,
  `scripts/check_links.py`, `scripts/check_tier1_imports.py`,
  `scripts/olean_budget.py check`, `.github/scripts/main_guard.py`, the
  repository unittest suite with a clean temporary directory, and
  `scripts/ci_pr_gate.py evaluate` gates G1–G5 with `near_dups=0`.
