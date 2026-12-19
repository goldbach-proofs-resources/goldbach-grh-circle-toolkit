# RecentGoldbachSieveMomentsKit

Elementary finite pure-Mathlib Lean 4.36.0 helper lemmas (with targeted `Mathlib.*`
imports) motivated by five uncollected October–December 2026 `math.NT` preprints.
**No theorem, asymptotic estimate, or prime-distribution result from these papers is
formalized here**; the module provides small finite algebraic, combinatorial, and
even-power Markov/Chebyshev lemmas useful when structuring related arguments.

本模块收录受 2026 年 10–12 月 5 篇 arXiv `math.NT` 预印本启发而编写的初等有限纯 Mathlib 辅助引理（采用精准 `Mathlib.*` 子模块导入），**不形式化上述论文中的任何主定理或渐近结果**。

## Attribution and literature provenance

All Lean definitions and proofs in this module are newly written pure-Mathlib
formalizations under the repository's Apache-2.0 license (no third-party Lean files or
upstream proof code were copied). Every paper below was verified against the official
arXiv Atom API (`export.arxiv.org`) on 2026-12-08 (literature summary in
[RECENT_NT_PAPERS_2026Q4_ADDENDUM.md](../literature/surveys/RECENT_NT_PAPERS_2026Q4_ADDENDUM.md)):

- **`(1 + α)` notation, factor-power conversion, and all-range gluing helpers**:
  motivated by Zihao Guo, Nero Ziyu Li, Zhengwang Luo, Zihao Shen, Ziang Yan,
  *An explicit threshold for (1+1.70) in Goldbach's problem and a bound for all even integers*,
  [arXiv:2612.04463](https://arxiv.org/abs/2612.04463) (2026-12-02).
- **General even-power (`2 * m`) finite Markov/Chebyshev exceptional-set bounds**
  (extending `BinaryBridgeAndRecentGoldbachKit.exceptional_set_l2_card_le` from `m = 1` to arbitrary even powers `2 * m`):
  motivated by Huixi Li, Zhixin Liu,
  *Fourth moments of prime exponential sums and exceptional sets for sums and differences of primes*,
  [arXiv:2610.26756](https://arxiv.org/abs/2610.26756) (2026-10-19; note: conditional on a quasi-Riemann hypothesis),
  and I. Althöfer, D. Chen, A. Perelli, J. Pintz,
  *The exceptional set of Goldbach numbers among polynomial values*,
  [arXiv:2611.09386](https://arxiv.org/abs/2611.09386) (2026-11-06).
- **Elementary finite truncated `k`-fold sumset and symmetric-difference counting**:
  motivated by Paolo Leonetti,
  *On the inverse Goldbach problem*,
  [arXiv:2610.15758](https://arxiv.org/abs/2610.15758) (2026-10-11).
- **Finite-endpoint affine positivity and triangle-inequality cancellation transfer**:
  motivated by Kaisa Matomäki, Mayank Pandey, Javier Pliego, Joni Teräväinen, Mengdi Wang,
  *Higher order uniformity of the primes and cancellation of the Möbius function in shorter intervals*,
  [arXiv:2610.09567](https://arxiv.org/abs/2610.09567) (2026-10-07).

## API and scope

See the [module](../../lean/GoldbachCircleToolkit/RecentGoldbachSieveMomentsKit.lean)
and [example](../../lean/Examples/RecentGoldbachSieveMomentsKitDemo.lean).
All declarations live in `GoldbachCircleToolkit.RecentGoldbachSieveMoments`.

- **Section 1**: `SatisfiesOnePlusAlpha`, `satisfiesOnePlusAlpha_of_goldbach`, `satisfiesOnePlusAlpha_mono`, `satisfiesOnePlusAlpha_two_of_semiprime`, `satisfiesOnePlusAlpha_of_factor_power_bound`, `satisfiesOnePlusAlpha_uniform_of_split`.
- **Section 2**: `exceptional_set_even_pow_half_card_le`, `exceptional_set_even_pow_zero_card_le`, `dual_sum_diff_even_pow_exceptional_card_le`, `sparse_inj_even_pow_exceptional_card_le`.
- **Section 3**: `sumsetTrunc`, `kFoldSumset`, `card_kFoldSumset_filter_le_prod`, `card_le_add_card_symmDiff`, `inverse_goldbach_lower_from_upper`, `symmDiff_card_ge_of_density_defect`.
- **Section 4**: `affine_pos_on_Icc_of_endpoints`, `finite_affine_min_pos_on_Icc_iff`, `short_interval_cancellation_of_model_close`.

## Model, review and validation

- Model: `gemini-4-neon`.
- Harness: `antigravity`.
- Human review: publication scope authorized; no human line-by-line proof review claimed.
- Compiled and axiom-audited locally against pinned Lean `4.36.0` + Mathlib (only standard `[propext, Classical.choice, Quot.sound]`), plus `check_guards.py`, `check_tool_catalog.py`, `check_links.py`, `audit_statements.py`, and `lemma_index.py dupcheck`.
