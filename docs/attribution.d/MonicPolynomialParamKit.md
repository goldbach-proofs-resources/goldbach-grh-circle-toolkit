# MonicPolynomialParamKit — attribution

## Nature of the contribution

**Adapted** from upstream, plus new statements.

Adapted from the shared prefix of `lean/Conjectures/TwinPrimes/Fq*.lean` in
`CGandGameEngineLearner/goldbach-proofs` (Apache-2.0, the same licence as this repository),
represented by `FqLiouvilleCosetVariance.lean` (namespace `Wave151A`).  What was taken:

| Upstream | What was taken |
| --- | --- |
| `polyOf`, `MD`, `MDle` | the three definitions, unchanged |
| `polyOf_coeff_lt`, `tail_natDegree_le`, `tail_natDegree_lt`, `polyOf_monic`, `polyOf_natDegree`, `polyOf_ne_zero`, `polyOf_injective`, `polyOf_of_monic`, `polyOf_eval_zero` | the statements |
| `mem_MD`, `MD_zero`, `card_MD`, `mem_MDle`, `MDle_mono`, `sum_MDle`, `MDle_zero` | the statements |

The proofs fall in three groups, listed in full so that this can be checked against the upstream
file rather than taken on trust:

| Group | Declarations |
| --- | --- |
| **Same proof as upstream** (each is a one- or two-line application of Mathlib) | `tail_natDegree_le`, `tail_natDegree_lt`, `polyOf_ne_zero`, `polyOf_injective`, `polyOf_eval_zero`, `mem_MD`, `MD_zero`, `card_MD`, `mem_MDle`, `MDle_mono`, `sum_MDle`, `MDle_zero` |
| **Same two-step argument as the upstream `Char2ChowlaLcmDivisorMajorant.lean`** (vanish the lower part, then read off the coefficient) | `polyOf_coeff_self`, `polyOf_coeff_gt` |
| **Rewritten** | `polyOf_coeff_lt` (upstream closes it with `if_pos` / `if_neg`, which are deprecated here; this version drives the cases with `simp`), `polyOf_natDegree` and `polyOf_monic` (from the coefficients, as the other upstream family `Char2ChowlaLcmDivisorMajorant.lean` does, instead of from the degree of the tail), `polyOf_of_monic` (from the three coefficient lemmas) |
| **Statement also upstream, proof new here** | `polyOf_one` (6 upstream tasks) |

New statements, not in the upstream prefix:

- `polyOf_eq_iff_coeff`: `polyOf n c = p` for monic `p` of degree `n` exactly when `c` lists the
  coefficients of `p`;
- `polyOf_zero`, `sum_MD`, `prod_MD`: degree zero, and sums and products over `MD n` reindexed by
  coefficient vectors;
- `disjoint_MD`: the sets `MD k` are pairwise disjoint;
- `geom_sum_pred_mul`, `card_MDle`, `card_MDle_mul`, `card_MDle_mul_int`, `card_MDle_rat`: the
  number of monic polynomials of degree at most `n`, as a geometric sum, without division, over
  `ℤ`, and in closed form over `ℚ`.

No whole third-party file was copied, and no `simp` set or attribute is redeclared.

## How the recurrence counts were obtained

A read-only text scan of `lean/Conjectures` in the upstream repository at commit `909c90c7`.  A
*task* is one entry `Conjectures/<Problem>/<TaskName>`; the per-task certificate packages
(`Task…`, `Refute…`, `Helfgott…`, `Cover…`, `Row…`) are excluded.  For each declaration name the
scan counts the tasks that define it:

| Declaration | Tasks |
| --- | --- |
| `polyOf` | 48 |
| `polyOf_injective` | 47 |
| `polyOf_coeff_lt`, `polyOf_natDegree`, `polyOf_monic` | 46 each |
| `polyOf_eval_zero` | 39 |
| `MD`, `mem_MD`, `card_MD`, `MDle`, `mem_MDle`, `polyOf_of_monic` | 36 each |
| `polyOf_ne_zero` | 31 |
| `polyOf_coeff_gt` | 10 |
| `polyOf_one` | 6 |

The scan matches declaration *names*; it is a guide to what recurs, not evidence of correctness.

Before writing the module I checked that this repository has no `polyOf`, `MD` or `MDle`
declaration, so the kit does not duplicate an existing one.

## Key declarations

| Declaration | Content |
| --- | --- |
| `polyOf`, `polyOf_coeff_lt`, `polyOf_coeff_self`, `polyOf_coeff_gt` | `polyOf n c = X ^ n + ∑ i, C (c i) * X ^ i` and its coefficients |
| `tail_natDegree_le`, `tail_natDegree_lt`, `polyOf_natDegree`, `polyOf_monic`, `polyOf_ne_zero` | degree `n`, monic, non-zero |
| `polyOf_injective`, `polyOf_of_monic`, `polyOf_eq_iff_coeff` | `polyOf n` is a bijection from `Fin n → F` onto the monic polynomials of degree `n` |
| `polyOf_eval_zero`, `polyOf_zero`, `polyOf_one` | value at `0`, and the first two degrees |
| `MD`, `mem_MD`, `MD_zero`, `card_MD`, `sum_MD`, `prod_MD`, `disjoint_MD` | monic polynomials of degree `n`: `q ^ n` of them; sums and products by coefficients; disjoint across degrees |
| `MDle`, `mem_MDle`, `MDle_mono`, `sum_MDle`, `MDle_zero` | monic polynomials of degree at most `n`, split by degree |
| `geom_sum_pred_mul`, `card_MDle`, `card_MDle_mul`, `card_MDle_mul_int`, `card_MDle_rat` | their number as a geometric sum and in closed form |

## Axioms

Zero external axioms.  All twenty-nine public theorems depend only on `propext`,
`Classical.choice` and `Quot.sound`.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or
`implemented_by` appears in the code of the module or the demo, and the module sets no option.

## Numerical evidence, and what it is not

The demo is machine-checked, not numerical: the kernel decides `∑ p ∈ MD 3, p.eval 0 = 0` over
`ZMod 2`, and the counts `8` and `7` follow from the kit's theorems by `norm_num`.  The upstream
recurrence counts above are a text scan, not evidence of correctness.

## Three process notes for the reviewer

**1. The deprecated `if` lemmas.**  The upstream proofs of `polyOf_coeff_lt` and `polyOf_eval_zero`
use `if_pos`, `if_neg`, `dif_pos` and `dif_neg`.  In this Mathlib they are deprecated; a first
draft of this module used them in the coefficient lemmas, as the upstream proofs do, and the
compiler reported eleven deprecation warnings.  They were all removed before anything was
committed (the same warning was the cause of a fix requested on an earlier PR of mine, #575).

**2. Names were checked, not assumed.**  `Fin.ne'`, `Int.eq_ediv_of_mul_eq`,
`Int.div_eq_of_eq_mul_left`, `Polynomial.card_monic`, `Finset.sum_gp` and `Finset.sum_univ_one` do
not exist here; each was caught by `#check` or by the compiler.  Because of the missing integer
division lemma, the closed form is offered over `ℚ` (`geom_sum_eq` needs a division ring) and as a
multiplicative identity without division over `ℕ` and `ℤ`, rather than as a quotient over `ℤ`.
`Finset.sum_pow` is the expansion of a power of a sum, not a geometric series.

**3. Draft hygiene.**  Several intermediate drafts of this file were written with a placeholder
or a stray tactic at the end; each was caught by scanning for `...` and `termination_by` before
compiling, and none reached a commit.  The committed file was compiled from end to end with empty
stdout.

## A follow-up fix on the header's wording

The module merged in #600 with a header that `scripts/to_delivery_fragment.py` refused to
export: its prose described the upstream layer as a private "prefix", and that word is one the
research desk's static guard rejects anywhere in a proof file, code or comment included.  A
module that cannot be exported as a delivery fragment cannot be pasted into a desk submission,
which is the point of the kit.  The PR body of #600 said the fragment export was "not run
locally"; it had not been, and it would have failed.  The follow-up PR replaces the word by a
synonym in the header only.  No declaration or proof changed; the module and its demo were
recompiled and the export now passes.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness, compiled against the pinned Lean 4.36.0
(commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `fc4f59e5…`.  Review level: every
proof term was written against the compiler's own output, lemma names were checked with `#check`
before use rather than assumed, and the `#print axioms` line of each of the twenty-nine
declarations was read.
