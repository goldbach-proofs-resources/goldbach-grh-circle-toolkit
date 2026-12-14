# ResidueClassCountKit — attribution

## Nature of the contribution

**Adapted, in part.**  Seven statements and most of their proofs are taken from the upstream
repository; the shifted interval versions, the sharp bound for a set of residue classes and the
instance bridges are new.

Source: `lean/Conjectures/Goldbach/CentralPositiveDensity.lean` in
`CGandGameEngineLearner/goldbach-proofs`, lines 1050–1230 at commit `1e0dc60e`, in the namespace
`OAI.Problem337`.  That part of the file carries two comments naming its own source,
`Upstream module OAI.NumberTheory.EgyptianFractions.ResidueIntervalCount` and
`Upstream module OAI.NumberTheory.EgyptianFractions.PeriodicResidueCount`, and the file header
says, verbatim:

> The finite Goldbach Selberg sieve and smooth-number Euler product bounds below are adapted
> from OpenAI, openai/math (Apache License 2.0), revision 3344da59991ed94f9ba711217b29c1d760badfa6.
> https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/EgyptianFractions

The upstream repository is Apache-2.0, the same licence as this one.  I read only the
`goldbach-proofs` file: I did not open `openai/math`, so I cannot say whether that repository
carries a copyright line of its own, and I reproduce the notice that `goldbach-proofs` carries.

| Upstream declaration | What was taken | Here |
| --- | --- | --- |
| `periodic_count_mul` | statement and proof | `count_mul_of_periodic` |
| `periodic_count_div_mod` | statement and proof | `count_div_add_mod_of_periodic` |
| `periodic_count_shift_period` | statement and proof | `count_shift_period_of_periodic` |
| `filter_Ico_card_eq_count_shift` | proof; the statement is written with `PeriodicInterval.countOn` | `countOn_eq_count_shift` |
| `periodic_count_discrepancy` | statement, at every starting point; different proof | `count_shift_discrepancy_of_periodic` |
| `card_range_zmod_eq` | statement and proof | `card_range_zmod_eq` |
| `card_range_zmod_mem` | statement; different proof | `card_range_zmod_mem` |
| `abs_card_range_zmod_mem_sub` | statement; the proof is the one I wrote for the shifted version, of which this is the case of a zero start | `abs_card_range_zmod_mem_sub` |
| `zmod_predicate_period_count` | statement; different proof | `count_zmod_predicate` |

How the proofs differ from upstream's:

* `count_shift_discrepancy_of_periodic` is proved from the sharp bound of
  `PeriodicIntervalDiscrepancyKit` through `countOn_eq_count_shift`.  Upstream proves it
  directly from `periodic_count_div_mod`.
* `card_range_zmod_mem` is the zero-start case of the new `card_Ico_zmod_mem`.  Upstream proves
  it by a fibre-wise sum; that sum is now inside `card_Ico_zmod_mem`.
* `count_zmod_predicate` is proved by rewriting with `card_range_zmod_mem`; upstream closes it
  with `simpa`.

Two upstream declarations are not restated.  `periodic_Ico_count_discrepancy` is
`countOn_eq_count_shift` followed by `count_shift_discrepancy_of_periodic`, and
`PeriodicInterval.sharp_interval_discrepancy` is stronger.  `zmod_predicate_Ico_discrepancy` is
`abs_card_Ico_zmod_mem_sub` with `S` the set `univ.filter P`.

Statements that are new, with proofs that are not upstream's:

| Declaration | Statement | Proof |
| --- | --- | --- |
| `filter_inst`, `count_inst` | two decidability instances for one predicate give the same filter and the same count | `Subsingleton.elim` on `Decidable` |
| `sharp_count_shift_discrepancy_of_periodic` | the bound `r (d - r) / d` of `PeriodicInterval.sharp_interval_discrepancy`, for `Nat.count` | that theorem and `countOn_eq_count_shift` |
| `card_Ico_zmod_eq` | the exact count of one residue class on a shifted interval: whole periods, plus the class if the incomplete block reaches it | translate by the start, then `card_range_zmod_eq` |
| `card_Ico_zmod_mem` | the same for a set of classes | fibre-wise sum over the set |
| `abs_card_Ico_zmod_mem_sub` | the discrepancy on a shifted interval is at most the number of classes | the exact formula and arithmetic |
| `sharp_abs_card_Ico_zmod_mem_sub` | the discrepancy is at most `|S| (d - |S|) / d` | `sharp_count_shift_discrepancy_of_periodic` and `count_zmod_predicate` |

## How this module relates to what was already on main

I ran `scripts/lemma_index.py dupcheck` against `main` at `55e977b` before opening the pull
request.  Of the sixteen public theorems, eight have a theorem on `main` scoring 0.45 or more
outside their module, and the highest score is 0.74.  None reaches 0.80.  The pairs worth
reading side by side are named in the docstrings:

* `PeriodicIntervalDiscrepancyKit` (imported).  `countOn_eq_count_shift` says that its
  `countOn` is `Nat.count` after a shift (0.74 against `PeriodicInterval.countOn_periods`);
  the two `sharp_…` theorems are its `sharp_interval_discrepancy` read for `Nat.count`, and
  for a set of classes.
* `CrossModCRTSupportLockKit`.  `CrossModCRTSupportLock.card_Ico_filter_zmod_eq_le` and
  `CrossModCRTSupportLock.card_Ico_filter_zmod_le` bound the same counts from above, over the
  integers, by `L / M + 1` and `(L / M + 1) |S|`.  `card_Ico_zmod_eq` and `card_Ico_zmod_mem`
  give the exact counts over the naturals, and `abs_card_Ico_zmod_mem_sub` improves the
  discrepancy bound from `|S| + L / M` to `|S|`.
* `SelbergSieve.card_modEq_range` counts one class below `n + 1` as `(n - c) / m + 1`;
  `card_range_zmod_eq` is the quotient-remainder form.

## How often upstream re-proves these

A read-only text scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside
`Cuts/` and the `Refuted*` files, counting the files that have a declaration line `theorem NAME`
at the start of a line (indentation allowed):
`periodic_count_mul` 20, `periodic_count_div_mod` 20, `periodic_count_shift_period` 19,
`periodic_count_discrepancy` 19, `filter_Ico_card_eq_count_shift` 19,
`periodic_Ico_count_discrepancy` 19, `zmod_predicate_period_count` 19,
`zmod_predicate_Ico_discrepancy` 19, `card_range_zmod_eq` 19, `card_range_zmod_mem` 19,
`abs_card_range_zmod_mem_sub` 15.  (A first count of mine, 16 to 22, matched the text
`theorem NAME` anywhere in a line, comment lines included; the numbers here are the stricter
ones.)  The scan matches names; it is a guide to what recurs, not evidence of correctness.

## Key declarations

| Declaration | Content |
| --- | --- |
| `filter_inst`, `count_inst` | instance bridges |
| `count_mul_of_periodic`, `count_div_add_mod_of_periodic`, `count_shift_period_of_periodic` | exact identities for `Nat.count` of a periodic predicate |
| `countOn_eq_count_shift` | bridge to `PeriodicInterval.countOn` |
| `sharp_count_shift_discrepancy_of_periodic`, `count_shift_discrepancy_of_periodic` | discrepancy `r (d - r) / d` and `r` |
| `card_range_zmod_eq`, `card_Ico_zmod_eq` | one residue class, exact count, any start |
| `card_range_zmod_mem`, `card_Ico_zmod_mem` | a set of classes, exact count, any start |
| `abs_card_range_zmod_mem_sub`, `abs_card_Ico_zmod_mem_sub` | discrepancy at most the number of classes |
| `count_zmod_predicate` | one period of a predicate on classes is the size of its set |
| `sharp_abs_card_Ico_zmod_mem_sub` | discrepancy at most `|S| (d - |S|) / d` |

## Axioms

Zero external axioms.  Eleven of the sixteen public theorems depend on `propext`,
`Classical.choice` and `Quot.sound`.  The other five, `filter_inst`, `count_inst`,
`count_mul_of_periodic`, `count_div_add_mod_of_periodic` and `count_shift_period_of_periodic`,
depend on `propext` and `Quot.sound` only.  No `sorry`, `admit`, `axiom`, `unsafe`,
`native_decide` or `implemented_by` appears in the module or the demo, and the module sets no
option.

## Numerical evidence, and what it is not

None is offered and none is needed: every statement is proved.  The demo checks two small cases
with `decide` (25 solutions of `n ≡ 1 (mod 4)` below 100; seven integers of `7, …, 16` in the
classes 1 and 2 modulo 3) and reads the kit's formula on the second.  It does not enumerate
anything larger.

## Verification

All commands were run from the repository root at `55e977b` with the four files of this kit
added, against the pinned Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and
Mathlib `fc4f59e5…`.  Exit codes are in the pull request body.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared every row of the
first table with the upstream file, compiled the module and the demo with every warning removed
rather than filtered, and read the `#print axioms` line of each of the sixteen declarations.
