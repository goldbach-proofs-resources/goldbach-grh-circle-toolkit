# NormalisedExpKit — attribution

## Nature of the contribution

**Independent proofs**, with the *choice of statements* taken from evidence about what upstream
tasks re-derive.

No proof was copied from anywhere.  Each proof here is a few lines against Mathlib's
`Complex.exp_add`, `Complex.exp_two_pi_mul_I`, `Complex.exp_nat_mul`, `Complex.inv_eq_conj`,
`geom_sum_mul_neg`, `norm_sum_le`, `ZMod.stdAddChar_coe`, `ZMod.natCast_mod`,
`Complex.norm_exp_I_mul_ofReal_sub_one`, `Real.mul_le_sin`, `Real.abs_sin_le_abs`,
`Real.sin_sub_int_mul_pi` and `abs_sub_round_eq_min`.

Four statements coincide with private lemmas that upstream tasks carry, and for those the proof
is the same one-line or two-line corollary of Mathlib that upstream also uses, because there is no
other natural proof: `eDiv_modulus` (upstream `phase_modulus`), `eDiv_pair` (upstream
`phase_pair`: reduce the residue, then `exp_add` and clear denominators), `sin_pi_mul_lower`
(two half periods) and `abs_sin_pi_mul_fract` (the sine of `x - nπ`).  They are listed here so the
reviewer can check them against the upstream files named below rather than take the word
"independent" for them.  The upstream repository is `CGandGameEngineLearner/goldbach-proofs`
(Apache-2.0, the same licence as this repository); the files read for the statements are
`lean/Conjectures/Goldbach/RamCrt.lean`, `VinogradovThreePrimes.lean`,
`B13InnerLowFarShortLeftSaving.lean` and `BeaumontAlternateNormalShift.lean`.

## How the statements were chosen

A read-only text scan of `lean/Conjectures` in the upstream repository at commit `909c90c7`.  A
*task* is one entry `Conjectures/<Problem>/<TaskName>`; the per-task certificate packages
(`Task…`, `Refute…`, `Helfgott…`, `Cover…`, `Row…`) are excluded so that one proof split over
many files cannot dominate.  For each declaration name the scan counts the tasks that define it:

| Statement | Tasks |
| --- | --- |
| `phase (x + y) = phase x * phase y` | 114 |
| `‖phase x‖ = 1` | 81 |
| `phase (k : ℝ) = 1` | 46 |
| `e (x + y) = e x * e y` | 41 |
| `phase_pair` (CRT pairing) | 41 |
| `phase (n : ℤ) = 1` | 40 |
| `phase_character` (bridge to `ZMod.stdAddChar`) | 37 |
| `phase_modulus` (reduce the residue) | 36 |
| `‖exp (2 π i x) − 1‖ = 2 · abs (sin πx)` | 36 |
| `e 0 = 1` | 26 |
| `e (-x) = (e x)⁻¹`, `e (n : ℤ) = 1` | 25, 23 |
| `sin_pi_mul_lower_on_middle` | 28 |
| `phase (x − y) = phase x * (phase y)⁻¹` | 17 |
| `abs_sin_fract`, `two_integerDistance_le_abs_sin` | 17 each |
| `phase_sum_le_min`, `phase_sum_mul_bound` | 13 each |
| `stdAddChar_sub_one_lower` | 10 |
| `sin_pi_mul_lower` | 8 |
| `norm_phase_sub_one_le` (`≤ 2 π abs x`) | 6 |
| `norm_phase_sub_one_ge`, `chord_distance` (Jordan lower bound) | 7, 6 |

The scan matches declaration *names*, so it misses a fact that is re-proved under another name
and can count two copies of one prefix as two tasks; the numbers are a guide to what recurs,
not a census.  The first version of this card quoted counts by file; the table above replaces
them with the stricter per-task counts, which is why the leading entries are larger here.

## Why a new module, given existing kits

`FareySobolevKit` defines its own `phase` with `phase_add` and `phase_nat`; `SignedFoldedLagsKit`
defines `e` with a private `e_add`; `KuznetsovHeckeAbstractKit` defines `E`.  Each treats the
exponential as an accessory to its own topic.  None is a complete stand-alone kit, and the two
existing definitions use different names, which is why upstream tasks keep writing their own.
`CoprimeRamanujanExponentialKit` already ships the Ramanujan-sum theory that builds on this
character; this module is the layer underneath it.

## Key declarations

| Declaration | Content |
| --- | --- |
| `e_add`, `e_zero`, `e_neg`, `e_sub`, `e_sum` | `e` is a group homomorphism `ℝ → ℂˣ` |
| `e_nat`, `e_int`, `e_nat_mul`, `e_add_int`, `e_fract` | kernel `ℤ`, periodicity |
| `norm_e`, `e_conj` | `e x` lies on the unit circle; conjugation inverts it |
| `eDiv`, `eDiv_eq_stdAddChar`, `eDiv_modulus`, `eDiv_pair` | `e (h a / m)` is Mathlib's `ZMod.stdAddChar`; residues reduce; the character of `q * r` factors through CRT pairing |
| `sum_e_le_card`, `sum_e_mul_sub`, `sum_e_mul_norm_le_two`, `sum_e_le_min` | geometric-series bounds |
| `norm_e_sub_one`, `norm_e_sub_one_le` | `‖e x − 1‖ = 2 · abs (sin πx)` and `‖e x − 1‖ ≤ 2 π · abs x` |
| `sin_pi_mul_ge_two_mul`, `sin_pi_mul_lower`, `sin_pi_mul_lower_on_middle` | Jordan's inequality on a half period, on a whole period, and away from both ends |
| `norm_e_sub_one_ge_of_le_half`, `norm_e_sub_one_ge`, `norm_e_sub_one_ge_period`, `norm_e_sub_one_ge_round` | `4 x ≤ ‖e x − 1‖` on a half period, within half a unit of an integer, over a whole period, and for the distance to the nearest integer |
| `abs_sin_pi_mul_fract`, `stdAddChar_sub_one_lower` | the sine ignores the integer part; the Jordan bound for `ZMod.stdAddChar` |

## Axioms

Zero external axioms.  All thirty-one public theorems depend only on `propext`,
`Classical.choice` and `Quot.sound`.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or
`implemented_by` appears in the code of the module or the demo, and the module sets no option.

## Numerical evidence, and what it is not

None is offered and none is needed: every statement is an identity or inequality proved by the
kernel.  The demo evaluates `‖e x − 1‖` at the quarter and half periods, where the formula is an
equality (`√2` and `2`), and applies each bound at a concrete point.  The upstream recurrence
counts above are a text scan, not evidence of correctness.

## Two process notes for the reviewer

**A stray message from `ring`.**  The general-purpose `ring` tactic, applied to an equation whose
two sides are applications of `Complex.exp`, closes the goal but first prints
`The ring tactic failed to close the goal`.  Under a zero-warning gate a failure message in a
passing module is misleading.  In the first version this was found by bisecting the file and
removed from `e_nat_mul`; in this version it reappeared in `e_eq_exp` and was removed the same
way, by rewriting the casts by hand (`Complex.ofReal_mul`, `Complex.ofReal_ofNat`) and giving
`ring` the argument of the exponential only (`congr 1`).  The module's stdout is empty.

**Lemma names were checked, not assumed.**  Several names that looked right do not exist in this
Mathlib (`Real.sin_pi_mul_pos`, `Real.strictConcaveOn_sin`, `Int.abs_sub_round_le`,
`Complex.exp_eq_exp_iff_mem_intCast`); each was caught by `#check` before use.  The nearest
integer bound uses the root-namespace `abs_sub_round_eq_min`, and the distributivity of
multiplication over `min` on `ℝ`, for which the library lemma `min_mul_mul_left` has no instance,
is done by a four-line case split.  `Real.mul_le_sin` is stated on `[0, π / 2]`, not on `[0, π]`,
and that is exactly the range the half-period lemma needs.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness (the first version of the module with
DeepSeek V4.1 Flash), compiled against the pinned Lean 4.36.0
(commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `fc4f59e5…`.  Review level: every
proof term was written against the compiler's own output, lemma names were checked with `#check`
before use rather than assumed, and the `#print axioms` line of each of the thirty-one
declarations was read.
