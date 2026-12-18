# BrunPureSieveKit — attribution

## Nature of the contribution

**Adapted** from the upstream proof repository by the author of the upstream files, with new
statements added here.

- Source: `CGandGameEngineLearner/goldbach-proofs`, files
  `lean/Conjectures/Goldbach/KcTargetThm12Asymptotic/Brun.lean` and
  `lean/Conjectures/Goldbach/KcTargetThm12Asymptotic/SieveM.lean`, commit
  `d0eb482f7f6a9a723633784119f3e336bbe4c0d8` (the accepted proof of the desk task
  `L-goldbach-kc-target-thm12-asymptotic`, merged by the merge train PR 9110, merge commit
  `53d8d7b5f7bad70f84687b78355db277cc31dec5`). Upstream author of that commit: `zicanc`, the
  GitHub account `ZicanC` that submits this module.
- Licence: the upstream repository is Apache-2.0. The two upstream files carry no copyright or
  licence notice of their own, so there is no notice to reproduce beyond this statement.
- No file was copied wholesale: `Brun.lean` is taken in full and renamed, and two lemmas are
  taken from `SieveM.lean`; the rest of that file is specific to the task and stays upstream.

| Declaration here | Upstream declaration (`KcThm12.`) | Change |
| --- | --- | --- |
| `alternating_choose_sum` | `brun_alt_choose` | now a cast of Mathlib's `Int.alternating_sum_range_choose_eq_choose` |
| `bonferroni_choose`, `bonferroni_card`, `bonferroni_weighted` | `brun_bonferroni`, `brun_bonferroni_finset`, `brun_weighted` | renamed |
| `choose_card_eq_sum_powersetCard`, `sum_mul_choose_card`, `bonferroni_truncation`, `level_sum` | `brun_choose_eq_sum`, `brun_exchange`, `brun_truncate`, `brun_level_sum` | renamed |
| `prod_one_sub_eq_sum_esymm`, `esymm_insert`, `pow_add_ge`, `esymm_le_pow_div_factorial` | `brun_prod_expand`, `brun_esymm_insert`, `brun_pow_add_ge`, `brun_esymm_le` | renamed |
| `halving_tail_sum_le`, `pow_div_factorial_halving`, `esymm_tail_sum_le`, `sum_choose_le_succ_pow`, `combine` | `brun_geom_tail`, `brun_ratio`, `brun_tail_sum`, `brun_sum_choose_le`, `brun_combine` | renamed |
| `brun_pure_sieve` | `brun_pure` | sifting elements of an arbitrary type instead of natural numbers |
| `pow_div_factorial_le_half_pow` | `brun_tail` | renamed |
| `card_Icc_filter_mod_sub_le_one` | `sieveM_count_class` | main term written with a real subtraction |
| `prod_primes_dvd_iff` | `sieveM_prod_dvd_iff` | renamed |
| `brun_pure_sieve_half_pow`, `brun_pure_sieve_Icc`, `brun_pure_sieve_Icc_half_pow` | none | **new** in this repository |

## What is proved

1. **Bonferroni's inequality.** For a finite set `S` and every `R`,
   `|[S = ∅] - ∑ j ≤ R, (-1)^j C(|S|, j)| ≤ C(|S|, R + 1)`, with a weighted form and the form
   obtained after exchanging the order of summation.
2. **The sieve product.** `∏ l ∈ P, (1 - g l)` is the alternating sum of the elementary
   symmetric sums `e_j` of `g` over `P`; for `g ≥ 0` one has `e_j ≤ (∑ g)^j / j!`, and the
   sum of the `e_j` beyond degree `R` is at most `2 G^(R+1)/(R+1)!` when `2 G ≤ R + 2`.
3. **Brun's pure sieve** (`brun_pure_sieve`). Given a finite index set with nonnegative
   weights, the sets `D n ⊆ P` and a level of distribution
   `|∑ {n : T ⊆ D n} x n - X ∏ l ∈ T, g l| ≤ r` for all `T ⊆ P` with `|T| ≤ R + 1`,

   ```
   |∑ {n : D n = ∅} x n - X ∏ l ∈ P, (1 - g l)| ≤ 3 X G^(R+1)/(R+1)! + r (|P| + 1)^(R+1).
   ```

   `brun_pure_sieve_half_pow` bounds the first term by `3 X / 2^(R+1)` when `8 G ≤ R + 1`.
4. **Integers of an interval** (`brun_pure_sieve_Icc`, `brun_pure_sieve_Icc_half_pow`). The
   number of `n` in `[n₁, m]` without prime factor in a finite set `P` of primes is
   `(m + 1 - n₁) ∏ l ∈ P, (1 - 1/l)` up to the same error with `r = 1`.

## What is not here

This is the pure sieve only. It is useful when the sum `G` of the densities is small compared
with the truncation level `R`, which in the classical setting means sifting by the primes up
to about `exp(log x / log log x)`. It is not the fundamental lemma of the sieve, gives no
upper bound of the right order for a sifting range `x^c`, and proves no level of distribution
by itself: the caller supplies `hlevel`. `SelbergSieveKit` covers the Selberg upper bound.

## Axioms

Pure Mathlib (`import Mathlib` only). No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`
or `implemented_by`. The axiom audit of every declaration of the module and of its demo reports
only `propext`, `Classical.choice` and `Quot.sound`.

## Generation and review

- 生成模型: Claude Fable 5.2 (`claude-fable-5-2`)
- Harness: Claude Code (desktop app; the version number was not recorded)
- The upstream files were generated with the same model and harness and were accepted by the
  desk's Lean compilation and kernel replay as part of the proof named above.
- Machine checks for this adaptation: compiled with Lean 4.36.0 (commit
  `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  followed by the declaration-by-declaration axiom audit of `verify.py` restricted to the new
  modules.
- Human review level: no line-by-line human reading of the proofs has been done; the evidence
  is the Lean kernel and the audit output quoted in the pull request.
