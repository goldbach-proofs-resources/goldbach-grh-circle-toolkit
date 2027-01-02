# DirichletPolynomialBoundKit — attribution

## Nature of the contribution

**Adapted.**  Six of the eight public statements and five of the eleven private lemmas are
the statements of upstream declarations (one of them in a slightly sharper form, one with
a redundant hypothesis dropped); two public statements and two private lemmas are new; the
remaining four private lemmas restate theorems that are on `main` in kits whose delivery
fragments cannot currently be exported (next table).  Of the proofs, four private lemmas
carry upstream's proof and one carries the proof of the `main` theorem it restates;
everything else is derived here from Mathlib and from
`GoldbachCircleToolkit.RegularizedLSeriesMellinKit`.  The module imports only that kit,
`LFunctionConjKit` and `DirichletCharacterArithmeticKit` on top of Mathlib.

Source: `lean/Conjectures/**` in `CGandGameEngineLearner/goldbach-proofs` at commit
`1e0dc60e` (`1e0dc60e5bc64dbdfb38f1774c72b0ea4f41ada8`), namespace `OAI.LargePrimeGaps`
and `GoldbachGrhGrowth`.  Only files outside `Cuts/` and outside the `Refuted*` files were
read.  The `PrimeGaps` files cited below are the copies under
`lean/Conjectures/EmberEdisonNumberTheory/OaiDickmanSquarefreeCharacterEstimate/`; the same
declarations also occur under `OaiLargePrimeGapDensity/` (there with an `SPDX-License-Identifier:
Apache-2.0` header that names `openai/math` at the same revision) and in further files.  The
four `PrimeGaps` files each carry, verbatim, the two-line notice

> Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PrimeGaps/SiegelBounds.lean
> Apache License 2.0.

(with the last path component replaced by the file's own name in each file).  The file
`Goldbach/DeepThreeQuartersExceptionalZeroCriterion.lean` carries no copyright line; its
docstring credits, for the growth estimates, `DNZJSJ, goldbach-proofs PR #2486, commit
f3613cf846dfb3e7fe7d04fe6ce51c6ee25e7d4f (Apache-2.0)`.  The upstream repository is
Apache-2.0, the same licence as this one.  I did not open `openai/math`; I reproduce the
notice that `goldbach-proofs` carries and cannot say what notice that repository carries.

### Public statements

| Upstream declaration (file:line) | What was taken | Here |
| --- | --- | --- |
| `LFunction_norm_small_power` (`PrimeGaps/DirichletGrowth.lean:516`) | statement | `LFunction_norm_small_power` |
| `LFunction_deriv_norm_small_power` (`PrimeGaps/ZeroFreeBounds.lean:96`) | statement | `LFunction_deriv_norm_small_power` |
| `norm_regularizedLFunction_le` (`Goldbach/DeepThreeQuartersExceptionalZeroCriterion.lean:416`) | statement | `norm_regularizedLFunction_le` |
| `zetaRegular_norm_le_seventeen` (`PrimeGaps/TaylorBounds.lean:368`) | statement, written with `riemannZeta s - (s - 1)⁻¹` instead of upstream's `zetaRegular s` | `riemannZeta_sub_pole_norm_le_seventeen` |
| `zeta_re_neg_near_one` (`PrimeGaps/SiegelBounds.lean:238`) | statement | `zeta_re_neg_near_one` |
| `quadratic_LFunction_re_pos_of_no_root` (`PrimeGaps/SiegelBounds.lean:109`) | statement; the hypothesis `0 < β` is dropped | `quadratic_LFunction_re_pos_of_no_root` |
| — | — | `riemannZeta_re_le_of_lt_one` (new) |
| — | — | `riemannZeta_re_neg_of_two_third_le` (new) |

How the proofs of the public statements differ from upstream's:

* `LFunction_norm_small_power` and `LFunction_deriv_norm_small_power`.  Upstream bridges its
  `regularSeries` to `χ.LFunction` through its own `regularSeries_character_eq` and bounds
  with its own `regularSeries_norm_small_power`.  Here the bound is
  `GoldbachCircleToolkit.RegularizedLSeriesMellin.norm_regularizedLSeries_le_small_power` and
  `norm_deriv_regularizedLSeries_le_small_power` with the discrepancy bound
  `norm_summatoryDiscrepancy_dirichletCharacter_le`; the bridge is the private
  `LFunction_eq_regularizedLSeries` (see the next table).  The only arithmetic is the
  passage from the toolkit's `(q + 1)` to upstream's `(q + 2)`.
* `norm_regularizedLFunction_le`.  Upstream uses a centered Mellin representation
  (`remainderMellin`) with bound `3 q / Re s` on both branches.  Here the nonprincipal branch
  is the private `nonprincipal_LFunction_norm_le` (`‖L(s, χ)‖ ≤ ‖s‖ q / Re s`), and the
  principal branch is `DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta` (Mathlib),
  the private identity `ζ(s) - (s - 1)⁻¹ = regularizedLSeries` and the Euler-factor
  estimate `‖∏_{p ∣ q} (1 - p⁻ˢ)‖ ≤ q` (each factor is at most `2`, and
  `2 ^ ω(q) ≤ ∏_{p ∣ q} p ∣ q`).
* `riemannZeta_sub_pole_norm_le_seventeen`, `zeta_re_neg_near_one`.  Upstream identifies
  `zetaRegular` with `ζ(s) - 1/(s - 1)` through an identity theorem of its own.  Here the
  same identity is read off Mathlib's `riemannZeta₀` through the private
  `riemannZeta₀_eq_regularizedLSeries`, and the bound `1 + ‖s‖ / Re s` is the same as
  upstream's.  The intermediate statement `riemannZeta_re_le_of_lt_one` and the extension to
  `2/3 ≤ β` are new.
* `quadratic_LFunction_re_pos_of_no_root`.  Same intermediate-value argument as upstream.
  Upstream needs `0 < β` because its `quadratic_LFunction_im` is stated on `0 < x`; here
  reality on the whole real line comes from
  `GoldbachCircleToolkit.LFunctionConj.im_LFunction_ofReal_eq_zero`, so the hypothesis is
  not needed and is not part of the statement.

### Private lemmas that redo something already on `main`

Three kits on `main` carry facts this module needs, but their delivery fragments cannot
currently be exported: the research-desk guard rejects one word that appears in a docstring
or section title of each (`RieszLinnikGRHKit`, `DirichletLRealNonvanishingKit`,
`DirichletLRightHalfPlaneKit`).  Importing them would make this kit's own fragment
non-exportable, so the facts are redone below as private lemmas.  This is not because they
are missing on `main`; once those kits are fixed the private copies can be replaced by the
imports.

| Private lemma | Statement from | Proof from | Why not imported |
| --- | --- | --- | --- |
| `LFunction_eq_regularizedLSeries` | `GoldbachCircleToolkit.RieszLinnikGRH.LFunction_eq_regularizedLSeries` (`RieszLinnikGRHKit`) | that theorem's proof (identity theorem on `Re s > 0`, agreement on `Re s > 1` through `regularizedLSeries_eq_LSeries_sub`) | `RieszLinnikGRHKit` fragment not exportable |
| `nonprincipal_LFunction_norm_le` | `GoldbachCircleToolkit.DirichletLRealNonvanishing.nonprincipal_LFunction_norm_le_of_re_pos` (`DirichletLRealNonvanishingKit`) | new: the previous row plus `norm_regularizedLSeries_le` (upstream's `regularSeries_norm_simple`) | `DirichletLRealNonvanishingKit` fragment not exportable |
| `riemannZeta₀_eq_regularizedLSeries` | the identity behind `GoldbachCircleToolkit.RieszLinnikGRH.holoZeta_eq` (`RieszLinnikGRHKit`), written with Mathlib's `riemannZeta₀` | new: identity theorem on `Re s > 0`, agreement on `Re s > 1` through `regularizedLSeries_eq_LSeries_sub` and `LSeries_one_eq_riemannZeta` | `RieszLinnikGRHKit` fragment not exportable |
| `norm_holoZeta_le_of_re_ge_eighth` | the `Re s ≥ 1/8` form of `GoldbachCircleToolkit.RieszLinnikGRH.norm_holoZeta_le_of_re_ge` (`RieszLinnikGRHKit`), constant `9` instead of `4` | new: `norm_regularizedLSeries_le` and arithmetic | `RieszLinnikGRHKit` fragment not exportable |
| `quadratic_LFunction_re_pos_of_one_lt`, `quadratic_LFunction_re_pos_one` | upstream, same names (`PrimeGaps/SiegelBounds.lean:80` and `:92`); on `main` covered by `GoldbachCircleToolkit.DirichletLRightHalfPlane.real_character_LFunction_pos_of_one_le` | upstream's proofs (Mathlib's `LSeries.positive`, `zetaMul_nonneg`, `riemannZeta_re_pos_of_one_lt`, then continuity) | `DirichletLRightHalfPlaneKit` fragment not exportable |

The helper `LSeries_zetaMul_eq` (`LSeries (ζ * χ) s = ζ(s) L(s, χ)` on `Re s > 1`) is
upstream's `LSeries_zetaMul_eq` (`PrimeGaps/SiegelBounds.lean:70`), statement and proof, and
feeds `quadratic_LFunction_re_pos_of_one_lt`.

### Other private lemmas

| Private lemma | Statement from | Proof from |
| --- | --- | --- |
| `closedBall_two_re_norm` | upstream, same name (`PrimeGaps/TaylorBounds.lean:359`) | upstream's proof |
| `norm_regularizedLSeries_le` | upstream `regularSeries_norm_simple` (`PrimeGaps/TaylorBounds.lean:349`), for `regularizedLSeries` | new: `norm_cpowTailIntegral_le` of `RegularizedLSeriesMellinKit` |
| `riemannZeta_sub_inv_eq` | new (the `s ≠ 1` form of `riemannZeta₀_eq_regularizedLSeries`) | new |
| `norm_prod_one_sub_cpow_le` | new | new |

### Upstream declarations in this cluster that are not restated

| Upstream declaration | Already on `main` (not restated here) |
| --- | --- |
| `LFunction_norm_polynomial` (`‖L(s,χ)‖ ≤ 16 (q + 1)` on the disc of radius `7/4` about `2`) | `GoldbachCircleToolkit.DirichletLRealNonvanishing.nonprincipal_LFunction_norm_le_of_re_pos` (`‖L(s,χ)‖ ≤ ‖s‖ q / Re s` on `Re s > 0`, which gives `≤ 16 q` on that disc) |
| `char_sum_Icc_norm_le` (`≤ q + 1`) | `GoldbachCircleToolkit.RegularizedLSeriesMellin.norm_dirichletCharacter_sum_Icc_le` and `GoldbachCircleToolkit.DirichletLRightHalfPlane.dirichletChar_partial_sum_norm_le` (`≤ q`) |
| `one_fourth_le_norm_LFunction_anchor` | `GoldbachCircleToolkit.RieszLinnikGRH.norm_LFunction_re_two_ge` (`1/4 ≤ ‖L(s,χ)‖` on `Re s = 2`, any character) |
| `one_fourth_le_norm_mul_sub_one_LFunction_anchor` | the same, since `‖s - 1‖ ≥ 1` on `Re s = 2` |
| `quadratic_LFunction_im` | `GoldbachCircleToolkit.LFunctionConj.im_LFunction_ofReal_eq_zero` with `GoldbachCircleToolkit.DirichletCharacterArithmetic.quadratic_character_im` |
| `zetaRegular_eq`, `zetaRegular_differentiableAt`, `poleRemovedZeta_eq` | only the identity is needed; it is the private `riemannZeta₀_eq_regularizedLSeries` |
| `half_bucket_le_norm`, `line_sample_norm` | trivial numerical inequalities; upstream itself keeps them private |
| `quadratic_siegel`, `quadratic_siegel_eventual`, `zeta_product_residue_lower`, `quadratic_residue_lower_of_taylor`, `nonprincipal_line_lower`, `nonprincipal_strip_lower` | deep lower bounds, outside the scope of an elementary module; `nonprincipal_line_lower` and `nonprincipal_strip_lower` are on `main` in `DirichletLRightHalfPlaneKit` |

## How this module relates to what was already on main

I ran `scripts/lemma_index.py related` on every candidate statement and
`scripts/lemma_index.py dupcheck` against `main` at `cf8654a` before opening the pull
request.  Of the eight public theorems, seven have a theorem on `main` scoring 0.45 or more
outside their module, and the highest score is 0.80:
`quadratic_LFunction_re_pos_of_no_root` against
`GoldbachCircleToolkit.DirichletLRealNonvanishing.LFunction_re_pos_of_nonneg_partial_sums`.
That pair is read side by side in the docstring: the two hypotheses (no zero on `[β, 1]`
versus nonnegative initial segments) are different and neither implies the other, and the
proofs share nothing.  The next scores are 0.70 (`riemannZeta_re_le_of_lt_one` against
`riemannZeta_ne_zero_of_re_eq_zero`, a non-vanishing statement with no sign), 0.64 and 0.59
(the two `small_power` theorems against `exists_pos_le_norm_LFunction_one`, which is a lower
bound), and 0.63 (`norm_regularizedLFunction_le` against `norm_LFunction_le_of_re_ge`, see
below).

The pairs worth reading side by side are named in the docstrings:

* `GoldbachCircleToolkit.RegularizedLSeriesMellin.norm_regularizedLSeries_le_small_power` and
  `norm_deriv_regularizedLSeries_le_small_power` (imported).  The two `small_power` theorems
  here are exactly these, read through the bridge `LFunction_eq_regularizedLSeries`, so that
  a user holding `χ.LFunction` rather than `regularizedLSeries` does not have to perform the
  bridge.
* `GoldbachCircleToolkit.RieszLinnikGRH.norm_LFunction_le_of_re_ge` (`‖L‖ ≤ 2 q (1 + ‖s‖)` on
  `Re s ≥ 5/8`) and `norm_holoZeta_le_of_re_ge`.  `norm_regularizedLFunction_le` goes to
  `Re s ≥ 1/8`, covers the principal character in the same statement, and pays for it with a
  quadratic right-hand side.
* `GoldbachCircleToolkit.DirichletLRealNonvanishing.LFunction_re_pos_of_nonneg_partial_sums`
  (see above).
* `ZetaZeroDensityFoundation.riemannZeta_norm_le_of_re_pos` bounds `‖ζ(s)‖` on `Re s > 0`
  but gives no sign; `riemannZeta_re_le_of_lt_one` keeps the pole term explicit, which is
  what makes the sign readable off.

## How often upstream re-proves these

A read-only text scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside
`Cuts/` and the `Refuted*` files, counting the files that define the exact name (a
declaration line `theorem NAME` or `lemma NAME`, `private` allowed, at the start of a line
with indentation allowed, the name followed by a separator or the end of the line):
`LFunction_norm_small_power` 40, `LFunction_deriv_norm_small_power` 39,
`norm_regularizedLFunction_le` 26, `zetaRegular_norm_le_seventeen` 39,
`regularSeries_norm_simple` 39, `closedBall_two_re_norm` 39, `zeta_re_neg_near_one` 39,
`quadratic_LFunction_re_pos_of_no_root` 39, `LSeries_zetaMul_eq` 39,
`quadratic_LFunction_re_pos_of_one_lt` 39, `quadratic_LFunction_re_pos_one` 39; among the
declarations not restated, `LFunction_norm_polynomial` 39, `char_sum_Icc_norm_le` 40,
`one_fourth_le_norm_LFunction_anchor` 26, `one_fourth_le_norm_mul_sub_one_LFunction_anchor` 29,
`quadratic_LFunction_im` 39, `half_bucket_le_norm` 25, `line_sample_norm` 39.
The scan matches names only; variants with a suffix are not counted, and the numbers say
what recurs, not what is correct.

## Key declarations

| Declaration | Content |
| --- | --- |
| `LFunction_norm_small_power` | `‖L(s,χ)‖ ≤ K ((q+2)(‖s‖+2))^{2ε}` on `Re s ≥ 1 - ε`, `0 < ε ≤ 1/2` |
| `LFunction_deriv_norm_small_power` | the same for `deriv (χ.LFunction)` on `Re s ≥ 1 - ε/2` |
| `norm_regularizedLFunction_le` | `≤ 25 q (1 + ‖s‖)²` on `Re s ≥ 1/8`, principal pole multiplied away |
| `riemannZeta_sub_pole_norm_le_seventeen` | `‖ζ(s) - (s-1)⁻¹‖ ≤ 17` on the disc `‖s - 2‖ ≤ 7/4` |
| `riemannZeta_re_le_of_lt_one` | `Re ζ(β) ≤ 1/(β-1) + 1 + 1/β` for `0 < β < 1` |
| `zeta_re_neg_near_one` | `Re ζ(β) < 0` for `99/100 ≤ β < 1` |
| `riemannZeta_re_neg_of_two_third_le` | `Re ζ(β) < 0` for `2/3 ≤ β < 1` |
| `quadratic_LFunction_re_pos_of_no_root` | no real zero on `[β, 1]` gives `0 < Re L(β, χ)` |

## Axioms

Zero external axioms.  All eight public theorems depend on `propext`, `Classical.choice`
and `Quot.sound`, and on nothing else; since every private lemma is used by some public
theorem, the same holds for them.  No `sorry`, `admit`, `axiom`, `unsafe`,
`native_decide` or `implemented_by` appears in the module or the demo, and neither file sets
an option.

## Numerical evidence, and what it is not

The demo instantiates the sign theorem at `β = 99/100` and `β = 4/5`, the disc bound at
`s = 3/2`, and the quadratic bound for the trivial character mod `8` at `s = 2`; the side
conditions are closed with `norm_num`.  Nothing is evaluated numerically: every statement is
proved.

## Verification

All checks were run on the final files; the commands and exit codes are in the pull
request.  The pipeline audit compiled the assembled single file with one `#print axioms`
line per declaration and re-ran `scripts/verify_full_mathlib.py` on the first declaration.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared every row of the
first table with the upstream files at the cited lines, read the upstream proofs of all
eleven restated declarations, compiled the module and the demo with every warning removed
rather than filtered, and read the `#print axioms` line of each of the eight public
declarations.
