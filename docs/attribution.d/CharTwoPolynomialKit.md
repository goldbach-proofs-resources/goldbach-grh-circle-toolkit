# CharTwoPolynomialKit — attribution

## Nature of the contribution

**Adapted** from upstream, plus Mathlib wrappers and new generalisations.  No whole third-party
file was copied, and no `simp` set or attribute is redeclared.

The sixteen public theorems are the private lemmas that the characteristic-two tasks of
`lean/Conjectures` in `CGAndGameEngineLearner/goldbach-proofs` carry (Apache-2.0, the same licence
as this repository), at commit `1e0dc60e5bc64dbdfb38f1774c72b0ea4f41ada8`.  Eleven of them are the
ones the recurrence scan flagged first; five more (`sum_range_two_pow_eq`, `coeff_finset_sum`,
`not_X_dvd_X_sub_C`, `isUnit_eq_one`, `abs_moebius_le_one`) turned up while reading the same
upstream files, occur there in 18–39 files each, and each is a one- to three-line consequence of
something already in Mathlib or in this toolkit.  Four upstream files were read, and this is what
their headers say, quoted verbatim:

| Upstream file (at `1e0dc60e`) | Header notice, verbatim | Lines taken |
| --- | --- | --- |
| `lean/Conjectures/Goldbach/F2tCrtTraceParseval.lean` | `# Wave 151-B: general-s sharp witness, inductive box positivity, squarefree sieve,` / `# shift-involution parity, concrete trace Parseval and iterated Hasse vanishing` / `Six machine-checked statements, each with a complete proof and no placeholder.` — no author or licence line in the file | 20–24, 34–39, 42–47, 51–99, 102–107, 425–454, 457–462, 465–565 |
| `lean/Conjectures/Goldbach/F2tCompositeCrtParseval.lean` | `# Wave 150-B: 2^s-hypercube threshold, composite CRT Parseval, box Cauchy-Schwarz,` / `# iterated Hasse collapse, normalized Chowla audit and multi-shift variance.` / `Six machine-checked statements, each with a complete proof and no placeholder.` — no author or licence line in the file | 629–639, 649–655 |
| `lean/Conjectures/TwinPrimes/F2tMixedLambdaConstantTermLaw.lean` | `# Wave 150-A: the Liouville constant-term coset law, the Liouville degree-total law, the` / `# prime-power Liouville stratum law, the trilinear mixed Liouville law, the F_2[T] mixed` / `# Liouville reduction and the trilinear mixed Moebius reduction` / `Author: nap <249539153+CappuChira@users.noreply.github.com>` — no licence line in the file | 765–769, 771–778, 781–782, 1777–1783 |
| `lean/Conjectures/Goldbach/F2tAllSignPatternsEquidist/Part1QuadraticCollapse.lean` | `-- Copyright (c) 2026 CappuChira. MIT License.` / `-- Adapted from Char2Chowla.Part1QuadraticCollapse.` | 229–232, 234–235 |

The licence of the upstream repository as a whole is the Apache License, Version 2.0 (the `LICENSE`
file at the commit above opens with `Apache License / Version 2.0, January 2004`).  The fourth file
declares an MIT licence in its own header, and the third names its author; both are recorded here
rather than folded into the repository-level notice.  None of the four files carries an
`adapted from … (Apache License 2.0), revision …` notice of the kind this repository's kits use, so
there was none to reproduce; the module header quotes the lines above instead.

## Declaration by declaration

Every row was checked against the upstream source at `1e0dc60e`, not against memory.

| Declaration | Statement | Proof |
| --- | --- | --- |
| `prod_pow_two_pow` | upstream's, with `R : Type` widened to `R : Type*` | **Mathlib one-liner**: `Finset.prod_pow_eq_pow_sum`.  Upstream runs a `Finset.induction_on` |
| `pow_two_pow_sum` | upstream's, with `R : Type` widened to `Type*`, `ι : Type` widened to `Type*`, and the unused `[DecidableEq ι]` dropped | **Mathlib one-liner**: `sum_pow_char_pow 2 m`.  Upstream runs an induction on `add_pow_char_pow` |
| `sum_range_two_pow_eq` *(added while reading)* | upstream's | **from the toolkit**: `GoldbachCircleToolkit.MonicPolynomialParam.geom_sum_pred_mul` at `q = 2`.  Upstream runs an induction |
| `sum_eps_prod` | upstream's, with `R : Type` widened to `Type*` | **upstream's proof**.  Two rewrites changed: `simp only [hsurj, ↓reduceIte]` became `rw [ite_eq_left hsurj]` and `rw [ite_eq_right hsurj]`, and `set g := …` carries `with hg` |
| `sum_moebius_sq_dvd` | **generalised**: upstream's statement over `Polynomial (ZMod 2)` becomes one over `Polynomial K` for a field `K`; `K = ZMod 2` is the upstream statement (checked by discharging the verbatim upstream statement with the kit's theorem) | **upstream's proof**, verbatim except `classical` at the start (a general field has no decidable equality) and `set … with` in place of `set …` |
| `abs_moebius_le_one` *(added while reading)* | **generalised**: upstream's statement over `Polynomial (ZMod 2)` becomes one over `Polynomial K` for a field `K` | **upstream's proof**, verbatim; Mathlib has no counterpart for a UFD (see below) |
| `coeff_finset_sum` *(added while reading)* | upstream's over `Polynomial (ZMod 2)`, widened to `Polynomial R` for a semiring `R`, the unused `[DecidableEq ι]` dropped | **Mathlib one-liner**: `Polynomial.finsetSum_coeff`.  Upstream runs an induction |
| `coeff_truncation` | **generalised**: upstream's statement over `ZMod 2` becomes one over a field `F` | **new proof**: read off `GoldbachCircleToolkit.MonicPolynomialParam.polyOf_coeff_lt`.  Upstream uses `finsetSum_coeff` and `sum_eq_single` |
| `truncation_sub` | **generalised**: upstream's statement over `ZMod 2` becomes one over a commutative ring `R` | **upstream's proof**, verbatim |
| `not_X_dvd_C_mul_X_sub_C` | upstream's | **upstream's proof**, verbatim |
| `not_X_dvd_X_sub_C` *(added while reading)* | upstream's | **new proof**: the case `b = 1` of `not_X_dvd_C_mul_X_sub_C`.  Upstream repeats the constant-term computation |
| `X_dvd_sub_C_iff` | upstream's | **upstream's proof**, verbatim (one `rw`) |
| `not_dvd_mul_of_not_dvd` | upstream's, with the unused `hL : Irreducible L` renamed `_hL` and without the `[Fintype F] [DecidableEq F]` of the upstream section | **upstream's proof**, verbatim |
| `zmod2_eq_zero_or_one` | upstream's | **Mathlib two-liner**: `CharTwo.natCast_cases` through `ZMod.natCast_zmod_val`.  Upstream uses `fin_cases` |
| `zmod2_add_self` | upstream's | **Mathlib one-liner**: `CharTwo.add_self_eq_zero`.  Upstream uses `fin_cases` and `decide` |
| `isUnit_eq_one` *(added while reading)* | upstream's | **new proof**: `Polynomial.isUnit_iff` and `zmod2_eq_zero_or_one`.  Upstream argues with the degree of a product (30 lines) |

So: seven proofs are upstream's, four are Mathlib applications under the upstream names, two are
derived from `MonicPolynomialParamKit`, and three are short consequences of Mathlib lemmas and of
the theorems above them.  The generalisations are new; nothing else is.  The five theorems marked
*(added while reading)* are independent of the other eleven (only `not_X_dvd_X_sub_C` uses
`not_X_dvd_C_mul_X_sub_C` and `isUnit_eq_one` uses `zmod2_eq_zero_or_one`, both inside the kit).

**A Mathlib bound for the Möbius function of a UFD — looked for, not found.**  The pinned Mathlib
has `ArithmeticFunction.abs_moebius_le_one` (`theorem abs_moebius_le_one {n : ℕ} : |μ n| ≤ 1`,
line 107 of `Mathlib/NumberTheory/ArithmeticFunction/Moebius.lean`, namespace `ArithmeticFunction`),
about `ArithmeticFunction.moebius` on `ℕ`; it is not stated for `UniqueFactorizationMonoid.moebius`,
and `Nat.moebius_eq` is the only bridge between the two functions.  The file
`Mathlib/RingTheory/UniqueFactorizationDomain/Moebius.lean` (namespace `UniqueFactorizationMonoid`)
ends at `IsRelPrime.moebius_mul` and states no bound, square, or value-case lemma for
`UniqueFactorizationMonoid.moebius`; `#check @UniqueFactorizationMonoid.abs_moebius_le_one`,
`#check @UniqueFactorizationMonoid.moebius_sq` and `#check @UniqueFactorizationMonoid.moebius_eq_or`
all fail with unknown constant, and a search of `Mathlib/**` for `abs_moebius_le_one` returns only
the `ℕ` theorem and one use of it.  So `abs_moebius_le_one` keeps the upstream proof.  The `ℕ`
analogue in this toolkit is `GoldbachCircleToolkit.SelbergApp.moebius_abs_le_one`.

**Not restated, on purpose**: `natDegree_truncation_le` (18 upstream files, next to
`coeff_truncation`) is `GoldbachCircleToolkit.MonicPolynomialParam.tail_natDegree_le` over a field
as it stands.  A first version of this module carried it as a wrapper; the duplicate check scored
it 0.95 against `tail_natDegree_le`, and it was removed and is now named in the module header
instead.  Also not taken: `prod_pow_sum'` (6 files; it is `Finset.prod_pow_eq_pow_sum` verbatim),
`exists_irreducible_sq_dvd` (6 files, of which only the first lines were read), and the
task-specific lemmas of the four files.

## How the recurrence counts were obtained

A read-only text scan of `lean/Conjectures` in the upstream repository at commit `1e0dc60e`,
restricted to tasks outside `Cuts/` and outside `Refuted*` files.  A *task* is one file
`Conjectures/<Problem>/<TaskName>`; for each declaration *name* the scan counts the tasks that
define it, whatever its namespace and whether or not it is `private`.  It is a guide to what
recurs, not evidence of correctness.

| Declaration | Upstream files |
| --- | --- |
| `zmod2_add_self` | 34 |
| `zmod2_eq_zero_or_one` | 28 |
| `abs_moebius_le_one` *(added while reading)* | 25 |
| `X_dvd_sub_C_iff` | 24 |
| `coeff_finset_sum` *(added while reading)* | 39 |
| `sum_eps_prod`, `truncation_sub` | 12 each |
| `prod_pow_two_pow`, `pow_two_pow_sum`, `sum_range_two_pow_eq` *(added while reading)*, `sum_moebius_sq_dvd`, `coeff_truncation`, `not_X_dvd_X_sub_C` *(added while reading)*, `not_X_dvd_C_mul_X_sub_C`, `not_dvd_mul_of_not_dvd`, `isUnit_eq_one` *(added while reading)* | 18 each |

## Relationship to what is already on main

* `GoldbachCircleToolkit.MonicPolynomialParamKit`: `coeff_truncation` is the coefficient formula
  for the lower part of `polyOf`, derived from `GoldbachCircleToolkit.MonicPolynomialParam.polyOf_coeff_lt`;
  `sum_range_two_pow_eq` is `GoldbachCircleToolkit.MonicPolynomialParam.geom_sum_pred_mul` at
  `q = 2`; and the degree bound for the same truncated sum is `tail_natDegree_le`, which is why
  `natDegree_truncation_le` is not restated.  The kit imports `MonicPolynomialParamKit`.
* `GoldbachCircleToolkit.PolynomialMoebiusKit`: `sum_moebius_sq_dvd` uses the sign reversal that
  `GoldbachCircleToolkit.PolynomialMoebius.moeb_mul_irreducible` states in `if` form
  (`moeb (P * d) = if P ∣ d then 0 else - moeb d`); the kit states it through
  `IsRelPrime.moebius_mul` as upstream does, over `UniqueFactorizationMonoid.moebius` directly, so
  that the upstream statement can be rewritten with.  `sum_moebius_divisors` is the first-power
  divisor identity and is not a special case of, nor a route to, `sum_moebius_sq_dvd`.  The kit does
  not import `PolynomialMoebiusKit` (checked by `rfl` that `moeb p = UniqueFactorizationMonoid.moebius p`).
* Duplicate check (the repository's `scripts/lemma_index.py dupcheck`, base branch against this
  branch): 16 new public theorems, 11 with an existing theorem scoring ≥ 0.45, highest score 0.79
  (`GoldbachCircleToolkit.exists_subset_pow_two_sum`, next to `sum_range_two_pow_eq`; the same
  statement scores 0.77 against `MonicPolynomialParam.geom_sum_pred_mul`, from which it is
  derived), none ≥ 0.80 after `natDegree_truncation_le` was removed.  Every hit at or above 0.45
  was read and is either a statement about `ℕ` or `ℤ` sharing only the tokens `∑`, `2 ^`, `∣`, or
  a polynomial statement of another shape: the divisibility criteria
  `GoldbachBound.dvd_sub_iff_dvd_of_dvd`, `GoldbachBound.dvd_sub_iff_eq_mod_of_not_dvd`,
  `DIZeroFrequency.dvd_iff_of_dvd_sub`, `DigitGateMomentsKit.SingularRatio.dvd_add_step_iff`;
  the power-of-two representations `exists_subset_pow_two_sum`, `exists_exact_k_pow_two_sum`,
  `split_pow_two_tuple`; `SubsetSumPadding.geom_sum_mul_pow_succ`; `DyadicMultiplicativeFourierL1.bitAt_zero_or_one`;
  the conditional `TwistedGRH.S_eq_of_gt_one`, `TwistedGRH.S_eq_of_ge_one`;
  `OddPerfectSigmaGraphKit.EulerForm.p_dvd_n`; `Red2Tools.primorial_sievefree_translate_no_small_prime`;
  and, nearest in content, `SquarefreeMobiusSieve.moebius_sq_eq_sum_sq_dvd` (`μ n ^ 2 = ∑_{d ^ 2 ∣ n} μ d`
  over `ℕ`) and `SelbergApp.moebius_abs_le_one` (`|μ d| ≤ 1` for `d : ℕ`).  None is a restatement;
  all are named in the module header.

## Mathlib lemmas checked with `#check` before use

`Finset.prod_pow_eq_pow_sum`, `sum_pow_char_pow`, `add_pow_char_pow`, `ExpChar`, `CharTwo.add_self_eq_zero`,
`CharTwo.natCast_cases`, `CharTwo.intCast_cases`, `ZMod.natCast_zmod_val`, `ZMod.val_cast_of_lt`,
`Polynomial.X_dvd_iff`, `Polynomial.X_dvd_sub_C`, `Polynomial.mul_coeff_zero`, `Polynomial.coeff_sub`,
`Polynomial.coeff_X_zero`, `Polynomial.coeff_C_zero`, `Polynomial.coeff_zero_eq_eval_zero`, `sub_eq_zero`,
`Irreducible.isRelPrime_iff_not_dvd`, `IsRelPrime.dvd_of_dvd_mul_left`, `IsCoprime.dvd_mul_left_iff`,
`IsCoprime.dvd_mul_right_iff`, `UniqueFactorizationMonoid.moebius`, `UniqueFactorizationMonoid.moebius_one`,
`UniqueFactorizationMonoid.moebius_of_not_squarefree`, `IsRelPrime.moebius_mul`, `Irreducible.moebius_eq`,
`squarefree_mul_iff`, `Irreducible.squarefree`, `IsRelPrime.mul_dvd`, `IsRelPrime.mul_right`,
`Finset.sum_filter_add_sum_filter_not`, `Finset.sum_bij`, `Squarefree.squarefree_of_dvd`,
`Irreducible.not_isUnit`, `Finset.prod_fiberwise_of_maps_to`, `Fintype.prod_sum`, `Fintype.sum_bool`,
`Finset.prod_eq_zero`, `Polynomial.finsetSum_coeff`, `Polynomial.coeff_C_mul`, `Polynomial.coeff_X_pow`,
`Finset.sum_eq_single`, `Finset.sum_sub_distrib`, `Polynomial.uniqueFactorizationMonoid`,
`Polynomial.isUnit_iff`, `Polynomial.Monic.def`, `Polynomial.irreducible_X`, `Polynomial.natDegree_pow`,
`Polynomial.natDegree_X`, `Polynomial.natDegree_le_of_dvd`, `Polynomial.irreducible_of_degree_eq_one`,
`Polynomial.degree_X_add_C`, `Function.surjective_id`, `Fin.prod_univ_two`, `Fin.sum_univ_two`,
`zero_dvd_iff`, `Polynomial.leadingCoeff_ne_zero`, `Polynomial.X_ne_zero`, `ite_eq_left`, `ite_eq_right`.

Names that do **not** exist in this Mathlib and were not used: `CharP.toExpChar`, `ExpChar.ofCharP`
(the instance is `expChar_prime`), `Fin.exists_fin_two_eq`, `Fin.eq_zero_or_eq_one`,
`ZMod.eq_zero_or_one`-style names, `ZMod.charTwo`, `ZMod.ringChar`, `Irreducible.isCoprime_iff_not_dvd`,
`Polynomial.monic_iff_leadingCoeff_eq_one`, `Polynomial.pow_ne_zero`, `Polynomial.monic_of_dvd_of_monic`,
`UniqueFactorizationMonoid.abs_moebius_le_one`.  `Finset.sum_range_pow` exists but is the Faulhaber
formula for `∑ k ∈ range n, k ^ p`, not a geometric sum, so `sum_range_two_pow_eq` does not reduce
to it.

## Key declarations

| Declaration | Content |
| --- | --- |
| `prod_pow_two_pow`, `pow_two_pow_sum`, `sum_range_two_pow_eq` | Frobenius identities: `∏ j ∈ J, x ^ 2 ^ j = x ^ ∑ j ∈ J, 2 ^ j`, `(∑ i ∈ S, f i) ^ 2 ^ m = ∑ i ∈ S, f i ^ 2 ^ m` in characteristic two, and `∑ j < s, 2 ^ j = 2 ^ s - 1` |
| `sum_eps_prod` | `∑ ε : Fin s → Bool, ∏ j, (if ε (φ j) then d j else 0) = ∏ j, d j` if `φ` is surjective, `0` otherwise |
| `sum_moebius_sq_dvd`, `abs_moebius_le_one` | `∑_{D ∈ S, D ^ 2 ∣ F} μ D = 0` in `K[X]` when an irreducible `P` has `P ^ 2 ∣ F` and `S` contains every square divisor of `F`; and `|μ D| ≤ 1` |
| `coeff_finset_sum`, `coeff_truncation`, `truncation_sub` | coefficients of a finite sum of polynomials; `∑ j : Fin ts, C (d j) * X ^ j` has coefficients `d` and is additive |
| `not_X_dvd_C_mul_X_sub_C`, `not_X_dvd_X_sub_C`, `X_dvd_sub_C_iff`, `not_dvd_mul_of_not_dvd` | `X ∣ J - C b ↔ J.eval 0 = b`, `¬ X ∣ C b * (X - C a)` for `a b ≠ 0`, `¬ X ∣ X - C a` for `a ≠ 0`, `¬ P ∣ L * g ↔ ¬ P ∣ g` for irreducible `P` with `¬ P ∣ L` |
| `zmod2_eq_zero_or_one`, `zmod2_add_self`, `isUnit_eq_one` | `a = 0 ∨ a = 1` and `x + x = 0` in `ZMod 2`; a unit of `F₂[X]` is `1` |

## Axioms

The module was compiled with the pinned toolchain and every one of its sixteen declarations was
audited: all 16 depend only on `propext`, `Classical.choice` and `Quot.sound`, 0 on other axioms,
and `sorryAx` is absent.  The delivery pipeline was run end to end on the module — fragments
planned in dependency order, exported, and assembled with `MonicPolynomialParamKit` into one
self-contained file, which was then compiled once with one `#print axioms` line per declaration
(16 of 16 lines, 0 non-standard, 0 missing, no compiler warning) — and the repository's
`verify_full_mathlib.py` was run on the first declaration of that file and passed.  No `sorry`,
`admit`, `axiom`, `unsafe`, `native_decide` or `implemented_by` appears in the module or the demo,
and the module sets no option.  The commands and their exit codes are in the pull request.

## What the demo shows, and what it does not

The demo (`lean/Examples/CharTwoPolynomialKitDemo.lean`) instantiates the theorems over `ZMod 2`
or `F₂[X]`: `X ^ 1 * X ^ 2 * X ^ 4 = X ^ 7` and `1 + 2 + 4 + 8 = 15`, `(X + 1) ^ 4 = X ^ 4 + 1`
in `F₂[X]`, both branches of `sum_eps_prod` on `Fin 2`, the vanishing Möbius sum over the square
divisors of `X ^ 2` and the bound on the Möbius function, the truncated sums, the divisibility
statements through the constant term, the two `ZMod 2` facts, and `isUnit_eq_one`.  It is
machine-checked, not numerical.  Two things a reader should know: the Möbius sum is not evaluated
(the Möbius function of a UFD is noncomputable), only shown to vanish; and `decide` on
`eval 0 (X ^ 2 + X + C 1)` does not reduce with this toolchain, so those constant terms are
computed by `simp` instead.  `coeff_finset_sum` has no instance in the demo (its statement needs a
sum that is written as a sum).

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness, compiled against the pinned Lean 4.36.0 and the
Mathlib of the upstream `lean` project (commit `fc4f59e5…`).  Review level: all sixteen upstream
proofs were read in the upstream files at `1e0dc60e` and compared line by line with the module;
every Mathlib name was `#check`ed before use; the verbatim upstream statements over `ZMod 2` (and,
for `pow_two_pow_sum` and `not_dvd_mul_of_not_dvd`, with the extra type-class assumptions upstream
carries) were discharged by the kit's theorems in a scratch file, which is the evidence that the
generalisations do not change the specialised statements; the `#print axioms` line of each
declaration was read; the demo was compiled with empty output.
