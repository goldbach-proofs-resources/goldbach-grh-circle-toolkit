# BombieriVinogradovLevelKitCore

## Summary

`GoldbachCircleToolkit.BombieriVinogradovLevelKitCore` supplies a finite,
unconditional interface for the Bombieri–Vinogradov distribution level. It
defines arithmetic-progression errors against a supplied main term, their
maximum over the reduced residue classes, and the accumulated error over
moduli `q ∈ [1, Q]`. On top of these definitions it proves weighted remainder
bounds, the exact dyadic block decomposition of `[1, Q]`, a truncated Type I
convolution model with exact congruence and error rearrangements and an
accumulated distribution bound, and a weighted Cauchy–Schwarz `L¹`/`L²`
transfer. The namespace is
`GoldbachCircleToolkit.BombieriVinogradovLevel`.

## Contents

1. **Progression errors and reduced residues.**
   - `reducedResidues q = (Finset.Ico 0 q).filter (Nat.Coprime · q)`.
   - `apError f mainTerm X q a` is
     `(∑ n ∈ [1, X], if n % q = a % q then f n else 0) - mainTerm X q a`.
   - `apMaxError f mainTerm X q` is
     `(reducedResidues q).sup' _ (fun a => |apError f mainTerm X q a|)` when
     the reduced residue set is nonempty, and `0` otherwise. Only `q = 0`
     makes it empty; for `q = 1` the set is `{0}` and for `q ≥ 2` it contains
     `1` (`reducedResidues_nonempty`).
   - `bvAverageError f mainTerm X Q = ∑ q ∈ [1, Q], apMaxError f mainTerm X q`.
   - `coprime_mod` keeps coprimality under reduction of the residue modulo `q`;
     `apMaxError_nonneg` and `apError_abs_le_apMaxError` bound an individual
     reduced-residue error by the maximum.

2. **Weighted remainder bounds.**
   - `bv_weighted_remainder_bound` proves
     `|∑ q ∈ [1, Q], λ q * apError f mainTerm X q (a q)| ≤
      ∑ q ∈ [1, Q], L q * apMaxError f mainTerm X q`
     under `|λ q| ≤ L q`, `Nat.Coprime (a q) q`, and invariance of the main
     term under replacing `a q` by `a q % q`.
   - `bv_weighted_remainder_bound_const` specialises to weights bounded by a
     constant `C` and concludes
     `|∑ q, λ q * apError ...| ≤ C * bvAverageError f mainTerm X Q`.

3. **Dyadic level decomposition.**
   - `bvDyadicBlock Q j = [2 ^ j, min (2 ^ (j + 1) - 1) Q]`.
   - `bvDyadicBlock_disjoint` and `bv_dyadic_biUnion` show that the blocks for
     `j < Nat.log 2 Q + 1` are pairwise disjoint and cover `[1, Q]` exactly.
   - `bv_dyadic_level_decomposition` is the resulting exact equality
     `bvAverageError f mainTerm X Q = ∑ j, ∑ q ∈ bvDyadicBlock Q j, apMaxError ...`.
   - `bv_dyadic_level_uniform_bound` bounds each block by a block constant
     `B j` and concludes `bvAverageError ≤ ∑ j, |block j| * B j` (with the
     block cardinality `|block j|`). `bv_dyadic_level_sum_bound` is the
     corresponding sum-of-block-bounds form.

4. **Type I level reduction.**
   - `typeIConv α β D n = ∑ d ∈ [1, D], if d ∣ n then α d * β (n / d) else 0`
     is the truncated convolution with outer cutoff `D`.
   - `typeIInnerSum β X q a d` is the inner progression sum with the product
     condition `d * m % q = a % q`; `typeIApSum` is the outer-divisor sum.
   - `typeI_ap_sum_eq` is the exact convolution rearrangement: the progression
     sum of `typeIConv α β D` over `n ∈ [1, X]` equals `typeIApSum α β D X q a`.
   - `typeI_congruence_coprime` shows that if `d * r ≡ 1 (mod q)` then
     `d * m ≡ a (mod q) ↔ m ≡ r * a (mod q)`.
   - `typeI_congruence_cancel` handles a non-unit outer divisor: with
     `g = gcd d q` and `g ∣ a`, `d * m ≡ a (mod q)` is equivalent to
     `(d / g) * m ≡ a / g (mod q / g)`. `typeI_congruence_none` records that
     no solution exists when `g ∤ a`.
   - `typeIInnerSum_eq_apSum` rewrites an inner sum at a unit divisor into the
     progression sum at the shifted residue `r * a mod q`.
   - `typeIMainTerm` is the convolution main term built from an inner main term
     `mainTermβ` and a shift family with the canonical residue
     `(shift q d * a) % q`.
   - `typeI_apError_eq` proves the exact error rearrangement
     `apError (typeIConv α β D) (typeIMainTerm ...) X q a =
      ∑ d ∈ [1, D], α d * apError β mainTermβ (X / d) q ((shift q d * a) % q)`.
   - `bv_typeI_level_reduction` is the accumulated distribution bound:
     if every pair `(q, d)` with `q ≤ Q`, `d ≤ D` has a unit inverse
     `d * shift q d ≡ 1 (mod q)`, then
     `|∑ q, λ q * apError (typeIConv α β D) ...| ≤
      ∑ d ∈ [1, D], |α d| * ∑ q, L q * apMaxError β mainTermβ (X / d) q`.
     `bv_typeI_level_reduction_const` replaces the inner weighted error by
     `C * bvAverageError` when `|λ q| ≤ C`.

5. **Weighted Cauchy–Schwarz transfer.**
   - `bvWeightedL1Error f mainTerm X Q w a =
      ∑ q ∈ [1, Q], w q * |apError f mainTerm X q (a q)|`.
   - `bvWeightedL2Energy f mainTerm X Q w a =
      ∑ q ∈ [1, Q], w q * (apError f mainTerm X q (a q)) ^ 2`.
   - `bv_cauchy_schwarz_l2_transfer` proves, for nonnegative weights `w`,
     `(bvWeightedL1Error ...)^2 ≤ (∑ q, w q) * bvWeightedL2Energy ...`.
   - `bv_l1_le_sqrt_l2` is the square-root form and
     `bv_l1_le_sqrt_card_mul_l2` is the unit-weight form with total weight `Q`.

## Corrections and edge cases

- **Main-term reduction hypothesis.** The specified `apError` evaluates the
  main term at the residue argument `a` itself. If `a` is not the canonical
  representative `a % q`, the value `apError ... a` need not equal
  `apError ... (a % q)`, so a bound by a supremum over `[0, q)` requires the
  main term to be a function of the residue class. The weighted theorems
  therefore carry the explicit hypothesis
  `mainTerm X q (a q) = mainTerm X q (a q % q)`, which holds by `rfl` whenever
  `a q` is chosen in `[0, q)` (the standard convention) or the main term is
  independent of the residue. In the Type I model this is avoided by building
  `typeIMainTerm` at the canonical residue `(shift q d * a) % q` from the start.
- **Empty reduced-residue set.** `apMaxError` defaults to `0` when
  `reducedResidues q` is empty; this happens only for `q = 0`. All accumulated
  sums range over `q ∈ [1, Q]`, where `reducedResidues_nonempty` applies.
- **Non-unit outer divisors.** `bv_typeI_level_reduction` is stated in the
  unit case `d * shift q d ≡ 1 (mod q)`, which is the natural range for a
  Type I outer decomposition relative to `q`. The general common-gcd
  cancellation and the no-solution case are provided separately as
  `typeI_congruence_cancel` and `typeI_congruence_none`; the accumulated bound
  does not hide an assumption that every `d ≤ D` is coprime to every `q ≤ Q`
  beyond the explicit `shift` hypothesis.
- **No unproved conjecture.** The module is a conditional finite interface:
  the Bombieri–Vinogradov distribution statement is not assumed. Callers
  supply the main term and any bounds as hypotheses, and all conclusions are
  finite algebraic/analytic inequalities derived from those hypotheses.

## Origin and independent authorship

Independently authored by `@ClaydenPyridine`; Apache-2.0. The module imports
only targeted Mathlib modules, not full `Mathlib`, and no other toolkit module.
It was written from scratch for this repository and copies no proof bodies from
external repositories. It contains no `sorry`, no `admit`, no custom `axiom`,
no `native_decide`, no GRH assumption, and no global `@[simp]` attribute. The
only axioms reported by `#print axioms` for every public theorem are subsets of
`[propext, Classical.choice, Quot.sound]`.

## Relation to nearest kits

The R4 gap matrix for domain 5 (Bombieri–Vinogradov distribution level) found
no core declarations for this interface and listed `ArithProgCircleKit`,
`KloostermanDispersionKit`, `LiouvillePrimeMultiplierKit`,
`PolynomialEnergyKit`, and `VinogradovReciprocalKit` as adjacent modules.

- `ArithProgCircleKit` supplies a specific Type I arithmetic-progression norm
  estimate (`apTypeISum_norm_le_vinogradov`) and circle-method residue helpers;
  it has no generic progression-error interface, no maximal-error supremum,
  no accumulated-modulus object, no dyadic level decomposition, and no
  weighted Cauchy–Schwarz transfer. The present kit does not restate or use
  its Vinogradov norm estimate.
- `KloostermanDispersionKit` and `WeilDispersionKit` concern Kloosterman sums,
  dispersion, and Polya–Vinogradov bounds. None of their public declarations is
  a progression-error supremum, a dyadic modulus-level partition, a Type I
  error rearrangement, or a weighted `L¹`/`L²` bridge.
- `LiouvillePrimeMultiplierKit` imports its own circle-method objects and
  treats average reflection correlations; it does not define `apError`,
  `apMaxError`, `bvAverageError`, or the weighted Cauchy–Schwarz transfer.
- `PolynomialEnergyKit` and `VinogradovReciprocalKit` provide polynomial energy
  and reciprocal-sum estimates respectively, not distribution-level error
  accumulation.
- The finite Cauchy–Schwarz inequality used internally comes from Mathlib
  (`Finset.sum_mul_sq_le_sq_mul_sq`); the `bv_cauchy_schwarz_l2_transfer`
  theorem is the arithmetic-progression-specific weighted bridge, not a
  restatement of the generic inequality.

## Companion example

`lean/Examples/BombieriVinogradovLevelKitCoreDemo.lean` evaluates concrete
progression errors and maxima for `f n = n` at `X = 6` (including the `q = 1`
edge case), instantiates the weighted bound and its constant specialization,
the dyadic decomposition and uniform block bound at `Q = 4, 5`, the Type I
rearrangement and congruence lemmas at `(D, X, q) = (2, 10, 3)`, the Type I
accumulated bounds with a multi-modulus example, and the weighted
Cauchy–Schwarz bounds at `X = 6, Q = 3, 4`. It ends with `#print axioms` for
every public theorem of the module.

## Verification

- Compiled the module and the demo under Lean 4.36.0 with the pinned Mathlib
  (`leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`),
  with zero compiler errors and zero warnings.
- All 22 public theorem `#print axioms` outputs use only subsets of
  `[propext, Classical.choice, Quot.sound]`; none reports `sorryAx`,
  `ofReduceBool`, or `trustCompiler`.
- The module `.olean` is well within the 1.5 MiB guideline.
- Passed `scripts/audit_statements.py`, `scripts/check_tool_catalog.py`,
  `scripts/check_links.py`, `scripts/check_tier1_imports.py`,
  `scripts/olean_budget.py check`, `.github/scripts/main_guard.py`, the
  repository unittest suite with a clean temporary directory, and
  `scripts/ci_pr_gate.py evaluate` gates G1–G5 with `near_dups = 0`.
