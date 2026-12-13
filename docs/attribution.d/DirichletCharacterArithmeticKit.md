# DirichletCharacterArithmeticKit — attribution

## Nature of the contribution

**Adapted**, plus four new or changed declarations.

Source: `lean/Conjectures/Goldbach/VinogradovThreePrimes.lean` in
`CGandGameEngineLearner/goldbach-proofs` (Apache-2.0, the same licence as this repository) at
`909c90c7`.  The upstream repository carries no separate copyright or notice line for the file.

| Declaration | Statement | Proof |
| --- | --- | --- |
| `primePower_zeta`, `primePower_one` | upstream | same as upstream |
| `primePower_character` | upstream | rewritten: two rewrites instead of upstream's `simp`, which did not fire here |
| `arithmetic_convolution_nonneg` | **changed**: over `ℝ` instead of `ℂ` | same as upstream |
| `quadratic_character_im` | upstream | same as upstream |
| `LSeries_character_summable`, `LSeries_character_eq`, `LSeries_zeta_complex_eq`, `LSeries_zetaMul_eq` | upstream | same as upstream |
| `changeLevel_natCast`, `productCharacter`, `productCharacter_apply`, `productCharacter_ne_one_of_levels_ne`, `primitiveCharacter_eq_one_iff` | upstream | same as upstream |
| `productCharacter_quadratic` | upstream | rewritten: upstream closes it with one `simp`, which left a goal here; it now goes through `quadratic_changeLevel` |
| `characterMean`, `characterMean_norm_le`, `characterMean_eq_zero` | upstream | same as upstream, except that `characterMean_eq_zero` reuses `dirichletCharacter_sum_range_eq_zero` from `RegularizedLSeriesMellinKit` instead of restating it |
| `arithmetic_convolution_re_nonneg` | new | new |
| `quadratic_mul` | new | new |
| `quadratic_changeLevel` | new | new |

### Why `arithmetic_convolution_nonneg` moved to `ℝ`

Upstream states it over `ArithmeticFunction ℂ` with `0 ≤ f n`, which type-checks there only
because that section of the file has `open scoped ComplexOrder`: on `ℂ` that is not the ordering
of an ordered field but the scoped relation under which `z ≤ w` means `z.re ≤ w.re ∧ z.im = w.im`.
A reader of a shared kit would take `0 ≤ (f * g) n` for an order statement about complex numbers.
The theorem is therefore stated over `ℝ`, and `arithmetic_convolution_re_nonneg` says what the
upstream statement means: a convolution of real-valued functions is real-valued, and nonnegative
when both factors are.

## How the recurrence counts were obtained

A read-only text scan of `lean/Conjectures` in the upstream repository at `909c90c7`, counting
*tasks* (`Conjectures/<Problem>/<TaskName>`, certificate packages excluded) that define each
declaration name.  Of the sixteen upstream theorems, fourteen are defined in 31 tasks, and
`changeLevel_natCast` and `primitiveCharacter_eq_one_iff` in 32.  The scan matches names; it is a
guide to what recurs, not evidence of correctness.

## Key declarations

| Declaration | Content |
| --- | --- |
| `primePower_zeta`, `primePower_one`, `primePower_character` | values at `p ^ k` |
| `arithmetic_convolution_nonneg`, `arithmetic_convolution_re_nonneg` | nonnegativity of a convolution |
| `quadratic_character_im`, `quadratic_mul`, `quadratic_changeLevel` | quadratic characters |
| `LSeries_character_summable`, `LSeries_character_eq`, `LSeries_zeta_complex_eq`, `LSeries_zetaMul_eq` | `LSeries` against `LFunction` |
| `changeLevel_natCast`, `productCharacter`, `productCharacter_apply`, `productCharacter_quadratic`, `productCharacter_ne_one_of_levels_ne`, `primitiveCharacter_eq_one_iff` | levels and products |
| `characterMean`, `characterMean_norm_le`, `characterMean_eq_zero` | the mean over a period |

## Axioms

Zero external axioms.  All nineteen public theorems depend only on `propext`,
`Classical.choice` and `Quot.sound`.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or
`implemented_by` appears in the code of the module or the demo, and the module sets no option.

## Numerical evidence, and what it is not

None is offered and none is needed: every statement is proved by the kernel.  The demo evaluates
the prime-power statements at `2 ^ 3` and instantiates the others.

## Three process notes for the reviewer

**1. One upstream `simp` call needs `open Complex`.**  The upstream file has `open Complex`
throughout, which puts that namespace's scoped simp lemmas in play.  Without it `primePower_zeta`
fails with `simp made no progress`; it is kept as upstream wrote it, under `open Complex in`.
(`primePower_one`, `LSeries_zeta_complex_eq` and `LSeries_zetaMul_eq` compile without it, so they
do not carry it.)  `primePower_character` did not close even with it and was rewritten with two
explicit rewrites, as was `productCharacter_quadratic`, whose upstream `simp` left a goal.

**2. Names were checked, not assumed.**  `Finset.sum_re`, `Complex.sum_re`, `MulChar.pow_apply`,
`toArithmeticFunction_apply`, `ZMod.natCast_pow`, `ArithmeticFunction.map_apply` and
`DirichletCharacter.quadraticCharacter` do not exist in this Mathlib and are not used.

**3. The placement of `open … in`.**  It has to precede the doc comment; a draft with it in
between did not parse.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness, compiled against the pinned Lean 4.36.0
(commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `fc4f59e5…`.  Review level: every
proof term was written against the compiler's own output, and the `#print axioms` line of each of
the nineteen declarations was read.
