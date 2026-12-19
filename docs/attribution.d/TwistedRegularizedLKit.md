# TwistedRegularizedLKit — attribution

## Nature of the contribution

**Adapted, in part.**  The three definitions and nine of the eleven public theorems are taken
from the upstream repository; their statements are unchanged, and eight of the nine keep
upstream's proof.  Two theorems are new: the general order lemma and the series form of the
logarithmic derivative of the regularized L-function.

Source: the repository `CGandGameEngineLearner/goldbach-proofs` at commit `1e0dc60e`
(`1e0dc60e5bc64dbdfb38f1774c72b0ea4f41ada8`), licence Apache-2.0 (the file `LICENSE` at its
root), directory `lean/Conjectures/`.  I read only files outside `Cuts/` and the `Refuted*`
files.  Every line number below is in that revision.  The upstream repository is Apache-2.0,
the same licence as this one.

### Upstream files and their notices, verbatim

| File | Lines read | Notice in the file |
| --- | --- | --- |
| `Goldbach/ChenCoprimeShiftProducts.lean` | 9850–9926, 9964–9999, 10288–10296, 11824–11834 | **none**: the file begins with import lines and goes straight into a private theorem; it carries no licence, source or authorship notice |
| `Goldbach/FrontierNoSiegelZero.lean` | 446–514 | file header, lines 3–14, reproduced below |

The header of `FrontierNoSiegelZero.lean` (lines 3–14) says, verbatim:

> Absolute real zero gap for quadratic Dirichlet characters.
> The arithmetic and determinant argument adapts OpenAI's openai/math,
> revision 3344da59991ed94f9ba711217b29c1d760badfae, under the Apache License 2.0.
> The interpolation proof and bridge are by Joseph M. Reilly, copyright 2026,
> from jmreilly1113/siegel-zeros-audit, revision 24bcdd89ad7bc09b228cf8437831520632686de9,
> under the Apache License 2.0. The Mertens estimates adapt PrimeNumberTheoremAnd,
> IEANTN/Mertens.lean, revision c39a751132c88b6e8080b74c74023fd95b3d8be0, under the same license.
> This version adapts the selected declarations to the project's library, proves the
> analytic estimate using a local disk expansion, and transfers the primitive gap
> to arbitrary quadratic characters. The local analytic sources are credited below.

That header introduces the Siegel-zero material of the file.  The three lemmas I take from it
sit in its `namespace Goldbach` block (lines 444–514) and carry no notice of their own.  I
reproduce the notices that the file carries.  I did not open the repositories it names
(`openai/math`, `jmreilly1113/siegel-zeros-audit`, `PrimeNumberTheoremAnd`), so I cannot say
whether those carry copyright lines of their own.

### What was taken from which declaration

Upstream declares the same names in many files; the count is the number of files outside
`Cuts/` and the `Refuted*` files with a declaration line `theorem NAME` (for theorems) or
`def NAME` (for the definitions) at the start of a line, indentation allowed.

| Upstream declaration (file, line; files declaring it) | Taken | Here |
| --- | --- | --- |
| `regularizedL` (Chen…, 9889; 29 files) | definition, unchanged | `regularizedL` |
| `principalFlag` (Chen…, 9893; 29 files) | definition, unchanged | `principalFlag` |
| `twistedCoefficient` (Chen…, 9850; 30 files) | definition; marked noncomputable | `twistedCoefficient` |
| `analytic_regularizedL` (Chen…, 9897; 29 files) | statement and proof | `analytic_regularizedL` |
| `regularizedL_ne_zero_at_one` (Chen…, 9964; 29 files) | statement and proof | `regularizedL_ne_zero_at_one` |
| `norm_regularizedL_anchor` (Chen…, 9904; 29 files) | statement and proof, with the two auxiliary statements folded in: `one_fourth_le_norm_mul_sub_one_LFunction_anchor` (Chen…, 9870; 29 files) becomes the last three lines, and `one_fourth_le_norm_LFunction_anchor` (Frontier…, 483; 26 files) the private lemma of the same name | `norm_regularizedL_anchor` |
| `logDeriv_regularizedL_eq` (Chen…, 9917; 29 files) | statement and proof | `logDeriv_regularizedL_eq` |
| `regularizedL_analyticOrder_ne_top` (Chen…, 9971; 29 files) | statement and proof | `regularizedL_analyticOrder_ne_top` |
| `regularizedL_analyticOrderNatAt_pos_iff` (Chen…, 9982; 29 files) | statement; different proof, one line through the new general lemma | `regularizedL_analyticOrderNatAt_pos_iff` |
| `regularizedL_divisor_apply` (Chen…, 9994; 29 files) | statement and proof | `regularizedL_divisor_apply` |
| `regularizedL_ne_zero_ge_one` (Chen…, 11824; 4 files) | statement and proof | `regularizedL_ne_zero_ge_one` |
| `finite_box_zeros` (Chen…, 10288; 5 files) | statement and proof | `finite_box_zeros` |
| `summable_inv_sq_shift` (Frontier…, 446; private) | statement and proof | private, same name |
| `inv_sq_tail_le_three_fourths` (Frontier…, 451; private) | statement and proof | private, same name |

Chen… is `ChenCoprimeShiftProducts.lean`, Frontier… is `FrontierNoSiegelZero.lean`.

Statements that are new, with proofs that are not upstream's:

| Declaration | Statement | Proof |
| --- | --- | --- |
| `analyticOrderNatAt_pos_iff_of_analyticAt_ne_top` | for a function analytic at `z` whose order there is finite, `0 < analyticOrderNatAt f z ↔ f z = 0` | Mathlib's `apply_eq_zero_of_analyticOrderNatAt_ne_zero`, `AnalyticAt.analyticOrderAt_ne_zero` and `Nat.cast_analyticOrderNatAt` |
| `LSeries_twistedCoefficient_eq_neg_logDeriv_regularizedL` | for `Re s > 1`, `LSeries (twistedCoefficient χ) s = -logDeriv (regularizedL χ) s + principalFlag χ / (s - 1)` | `logDeriv_regularizedL_eq`, then the rewrite chain of upstream's proof of `LSeries_twistedCoefficient_eq` (Chen…, 9854; 29 files), which states the identity without the pole term for `LFunction χ` and is Mathlib's `DirichletCharacter.LSeries_twist_vonMangoldt_eq` after unfolding the definition |

Upstream declarations that are not restated:

* `one_fourth_le_norm_LFunction_anchor` and `one_fourth_le_norm_mul_sub_one_LFunction_anchor`:
  the first is on `main` as `GoldbachCircleToolkit.RieszLinnikGRH.norm_LFunction_re_two_ge`
  (see the next section), the second is that bound multiplied by a factor of norm at least `1`.
  They are used privately, not exported.
* `regularizedL_ne_zero_right` (Chen…, 10305; 5 files): the case `1 < s.re` of
  `regularizedL_ne_zero_ge_one`.
* `boxZeros` and `mem_boxZeros` (Chen…, 10298–10303; 5 files): the finite set of
  `finite_box_zeros` turned into a `Finset` and its membership lemma, `Finite.mem_toFinset`.
* `LSeries_twistedCoefficient_eq` (Chen…, 9854; 29 files): Mathlib's
  `DirichletCharacter.LSeries_twist_vonMangoldt_eq` with the twisted coefficient spelled out.
* `logHeight_ge_one` (Chen…, 9945; 29 files): `1 ≤ log (2 q (2 + |t|))`, a logarithm bound
  unrelated to the L-function.

## How this module relates to what was already on main

I ran `scripts/lemma_index.py dupcheck` against `main` at `cf8654a` with the module added.  Of
the eleven public theorems, two have a theorem on `main` scoring 0.45 or more outside their
module, and the highest score is 0.69.  None reaches 0.80.  The pairs worth reading side by
side are named in the docstrings:

* `norm_regularizedL_anchor` (0.69 against
  `GoldbachCircleToolkit.RieszLinnikGRH.norm_holoZeta_re_two_ge`, 0.60 against
  `GoldbachCircleToolkit.RieszLinnikGRH.norm_LFunction_re_two_ge`, module `RieszLinnikGRHKit`).
  The latter says `1/4 ≤ ‖χ.LFunction s‖` for `s.re = 2`, the former the same for `(s - 1) ζ(s)`.
  Upstream's `one_fourth_le_norm_LFunction_anchor` is the first fact and scores 0.79 against
  it, so it is not exported.  `RieszLinnikGRHKit` is not imported (its delivery fragment does
  not pass the research-desk guard), so the bound is redone privately; the theorem exported
  here is the statement for the regularized function of any modulus, which also covers the
  principal character through the factor `s - 1`.
* `GoldbachCircleToolkit.DirichletLRightHalfPlane.LFunction_norm_ge_of_two_lt_re` gives
  `1 - 1/(s.re - 1) ≤ ‖χ.LFunction s‖` for `2 < s.re`, which degenerates to `0` on the line
  itself; the constant `1/4` holds on the line.  That module is not imported either.
* `regularizedL_ne_zero_ge_one` is Mathlib's
  `DirichletCharacter.LFunction_ne_zero_of_one_le_re` with the side condition
  `χ ≠ 1 ∨ s ≠ 1` removed.
* `logDeriv_regularizedL_eq` (0.47 against
  `GoldbachCircleToolkit.DirichletLogDerivAveraging.sum_re_logDeriv_LFunction_le_zero`), which
  bounds the character average of the real part of `logDeriv (LFunction χ)`, a different
  statement.
* `LSeries_twistedCoefficient_eq_neg_logDeriv_regularizedL` has on `main` no counterpart for
  a general character: `MontgomeryPairCorrelation.zeta_logDeriv_eq_neg_LSeries_vonMangoldt`
  (module `MontgomeryCoreKit`) is the case of the character modulo `1` without the pole term,
  and `GoldbachCircleToolkit.DirichletLogDerivAveraging.sum_re_logDeriv_LFunction_le_zero` uses
  Mathlib's `DirichletCharacter.LSeries_twist_vonMangoldt_eq` internally but exports no such
  identity.
* `regularizedL_divisor_apply` is not `TwistedGRH.dOrder_eq_natOrder` (module
  `TwistedPrimeSumGRH`, Tier 2), which identifies `dirichletOrder χ z` with
  `analyticOrderNatAt χ.LFunction z` for `z.re < 1`; the objects differ.
* `analyticOrderNatAt_pos_iff_of_analyticAt_ne_top` has no public counterpart on `main`; the
  private `orderNatAt_ne_zero` of `DivisorMultiplicityFactorKit` is one direction of the same
  equivalence on a disk.
* `GoldbachCircleToolkit.RegularizedLSeriesMellin.regularizedLSeries` (module
  `RegularizedLSeriesMellinKit`) is a different object despite the similar name: an analytic
  continuation through a Mellin integral, which `RieszLinnikGRHKit.LFunction_eq_regularizedLSeries`
  identifies with `χ.LFunction` for nonprincipal `χ`.  `regularizedL` here replaces `LFunction χ`
  by `LFunctionTrivChar₁ q` for the principal character only and is a definition by cases, not a
  continuation.

## How often upstream re-declares these

A read-only text scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside `Cuts/`
and the `Refuted*` files, counting the files with a declaration line `theorem NAME` (or
`def NAME` for the definitions) at the start of a line, indentation allowed:
`analytic_regularizedL` 29, `regularizedL_ne_zero_at_one` 29, `norm_regularizedL_anchor` 29,
`logDeriv_regularizedL_eq` 29, `regularizedL_analyticOrder_ne_top` 29,
`regularizedL_analyticOrderNatAt_pos_iff` 29, `regularizedL_divisor_apply` 29,
`one_fourth_le_norm_mul_sub_one_LFunction_anchor` 29, `one_fourth_le_norm_LFunction_anchor` 26,
`LSeries_twistedCoefficient_eq` 29, `regularizedL_ne_zero_right` 5, `finite_box_zeros` 5,
`regularizedL_ne_zero_ge_one` 4, `boxZeros` 5; definitions `regularizedL` 29, `principalFlag` 29,
`twistedCoefficient` 30.  The scan matches names; it is a guide to what recurs, not evidence of
correctness.  The private lemmas of `FrontierNoSiegelZero.lean` were not counted.

## Key declarations

| Declaration | Content |
| --- | --- |
| `regularizedL`, `principalFlag`, `twistedCoefficient` | the regularized L-function, the principal-character flag, the von Mangoldt sequence twisted by the character |
| `analytic_regularizedL` | `regularizedL χ` is entire |
| `regularizedL_ne_zero_at_one`, `regularizedL_ne_zero_ge_one` | no zero at `s = 1`, none on `Re s ≥ 1` |
| `norm_regularizedL_anchor` | `1/4 ≤ ‖regularizedL χ s‖` on `Re s = 2` |
| `logDeriv_regularizedL_eq`, `LSeries_twistedCoefficient_eq_neg_logDeriv_regularizedL` | logarithmic derivative of `regularizedL χ` in terms of `LFunction χ`, and the twisted L-series as its negative up to the pole term |
| `analyticOrderNatAt_pos_iff_of_analyticAt_ne_top` | general: positive natural order ↔ zero, at a point of finite order |
| `regularizedL_analyticOrder_ne_top`, `regularizedL_analyticOrderNatAt_pos_iff`, `regularizedL_divisor_apply` | finite order everywhere, positive order ↔ zero, divisor = order |
| `finite_box_zeros` | finitely many zeros on each compact rectangle |

## Axioms

Zero external axioms.  All fourteen public declarations (the three definitions and the eleven
theorems) depend on `propext`, `Classical.choice` and `Quot.sound` and on nothing else; the
module compiled with no warning, and the repository's `scripts/verify_full_mathlib.py` was run
end to end on the assembled delivery file for `regularizedL` and passed.  No `sorry`, `admit`,
custom `axiom`, `unsafe`, `native_decide` or `implemented_by` appears in the module or the demo,
and the module sets no option.

## Numerical evidence, and what it is not

The demo evaluates the regularized L-function of the character modulo `1` at `s = 2` as
`ζ(2) = π²/6`, reads the anchor bound, the order criterion, the nonvanishing on the closed
right half-plane and the rectangle finiteness there, and checks `principalFlag = 1`.  It
evaluates nothing else; every statement is proved.

## Verification

All checks were run on the final files; the commands and exit codes are in the pull request.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared every row of the
first table with the upstream files at the lines named, compiled the module and the demo with
every warning removed rather than filtered, and read the `#print axioms` line of each of the
fourteen public declarations.
