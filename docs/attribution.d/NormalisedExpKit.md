# NormalisedExpKit — attribution

## Nature of the contribution

**Independent proofs**, with the *choice of statements* taken from evidence about what upstream
tasks re-derive.

No proof was copied from anywhere.  Each proof here is three to eight lines against Mathlib's
`Complex.exp_add`, `Complex.exp_two_pi_mul_I`, `Complex.exp_nat_mul`, `Complex.inv_eq_conj`,
`geom_sum_mul_neg`, `norm_sum_le` and `ZMod.stdAddChar_coe`.

The **statements** were selected by scanning `lean/Conjectures` in
`CGandGameEngineLearner/goldbach-proofs` (Apache-2.0) for lemmas that many different files prove
independently.  Counting the number of distinct files that prove each statement:

| Statement | Files |
| --- | --- |
| `phase (x + y) = phase x * phase y` | 95 |
| `‖phase x‖ = 1` | 57 |
| `phase (k : ℝ) = 1` | 46 |
| `e 0 = 1` | 35 |
| `e (x + y) = e x * e y` | 33 |
| periodicity, `phase_sub`, `e_neg`, `e_int` | 10–31 each |
| `phase_character` (bridge to `ZMod.stdAddChar`) | 37 |
| `phase_sum_le_min`, `phase_sum_mul_bound` | 13 each |

The script that produced these counts is a read-only text scan; it over-counts slightly by
matching lemma *names*, so the numbers are an upper guide to how often the fact recurs, not a
precise census.

`eDiv_eq_stdAddChar` replaces a private lemma (`phase_character`) that appears with an identical
statement *and an identical proof* in, among others,
`lean/Conjectures/Goldbach/ArcMajorFloor.lean`, `B12SecondaryVaughanMixed.lean` and
`BeaumontAlternateNormalShift.lean`.  That upstream observation is what motivated the bridge;
the proof here was written against Mathlib directly.

## Why a new module, given existing kits

`FareySobolevKit` defines its own `phase` with `phase_add` and `phase_nat`; `SignedFoldedLagsKit`
defines `e` with a private `e_add`; `KuznetsovHeckeAbstractKit` defines `E`.  Each treats the
exponential as an accessory to its own topic.  None is a complete stand-alone kit, and the two
existing definitions use different names, which is why upstream tasks keep writing their own.

## Key declarations

| Declaration | Content |
| --- | --- |
| `e_add`, `e_zero`, `e_neg`, `e_sub`, `e_sum` | `e` is a group homomorphism `ℝ → ℂˣ` |
| `e_nat`, `e_int`, `e_nat_mul`, `e_add_int`, `e_fract` | kernel `ℤ`, periodicity |
| `norm_e`, `e_conj` | `e x` lies on the unit circle; conjugation inverts it |
| `eDiv`, `eDiv_eq_stdAddChar` | `e (h a / m)` is Mathlib's `ZMod.stdAddChar` |
| `sum_e_le_card`, `sum_e_mul_sub`, `sum_e_mul_norm_le_two`, `sum_e_le_min` | geometric-series bounds |

## Axioms

Zero external axioms.  All eighteen public theorems depend only on `propext`, `Classical.choice`
and `Quot.sound`.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or `implemented_by`
appears in the code of the module or the demo, and the module sets no option.

## Numerical evidence, and what it is not

None is offered and none is needed: every statement is an identity or inequality proved by the
kernel.  The upstream recurrence counts above are a text scan, not evidence of correctness.

## One process note for the reviewer

An earlier draft closed `e_nat_mul` with `ring`.  That compiles, but `ring` first prints a
`ring` tactic failed` suggestion to stdout before succeeding, because the goal still contained
`e (1 * x)` that `ring` cannot see through.  Under a zero-warning gate a stray failure message in
a passing module is misleading.  The cause was found by bisecting the file rather than guessed
at, and removed: the rewrite now simplifies `1 * x` explicitly with `one_mul`.  One `ring`
remains, in the private lemma `exp_arg`, where it is a commutativity rearrangement of a product
of real and complex factors and prints nothing; the module's stdout is empty.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness, compiled against the pinned Lean 4.36.0
(commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `fc4f59e5…`.  Review level: every
proof term was written against the compiler's own output, lemma names were checked with `#check`
before use rather than assumed, and the `#print axioms` line of each of the eighteen declarations
was read.
