# Attribution for `BalancedMinorArcGramKit`

- **Contributor and license.** `@yxydw98`, Apache-2.0.
- **Nature.** Original standalone pure-Mathlib Lean 4.36.0 module (zero external axioms, strictly `[propext, Classical.choice, Quot.sound]`).
- **Files.**
  - Module: [BalancedMinorArcGramKit.lean](../../lean/GoldbachCircleToolkit/BalancedMinorArcGramKit.lean)
  - Demo: [BalancedMinorArcGramKitDemo.lean](../../lean/Examples/BalancedMinorArcGramKitDemo.lean)
  - Research & quantitative obstruction note: [2026-12-08-k1-balanced-minor-arc-and-ell-halberstam-wall.md](../attempts/2026-12-08-k1-balanced-minor-arc-and-ell-halberstam-wall.md)
- **Mathematical context & references.**
  - Part I (`gram_tot_eq_frequency_integral`, `wide_matrix_l2_lower_bound`, `character_cofactor_spike_lower_bound`, `bilinear_form_le_l2_mul_frobenius`, `backtracking_fourth_moment_lower`, `modular_reciprocity_exp`): exact frequency-integral reformulation, Frobenius/backtracking bounds, modular reciprocity, and wide-matrix (`μ < ρ`) / character-spike obstructions for bilinear multiplier Gram forms.
  - Part II (`off_diag_quad_inclusion_exclusion`, `off_diag_quad_re_le_tot_add_diag`, `trace_gram_tot_eq_two_freq_integral`, `same_pair_uniqueness_rigidity`, `cramer_determinant_uniqueness`, `divisor_conductor_minor_arc_migration`): exact `K_{2,2}` inclusion-exclusion, 2-frequency Parseval identity, Cramer `2 × 2` uniqueness wall, and divisor-conductor minor-arc migration invariance.
  - Part III (`linear_frequency_split_gram`, `off_diag_quad_abs_le_major_minor_diag`, `cofactor_sum_eq_dirichlet_conv_prime_shift`, `tot_quad_le_card_mul_diag`, `diag_quad_le_multiplicity_conv_l2`, `sparse_comb_kernel_lower_bound`, `power_of_two_divisor_conductor_trap`, `single_divisor_column_compression`, `moebius_square_eq_liouville_sf`, `tot_quad_implies_level_of_distribution_l1`): exact linear operator frequency split, unconditional divisor-multiplicity diagonal bound, sparse-comb kernel lower bound, `f = 2^j ∣ 2^k` biased-set trap, single-divisor `1/n`-periodicity obstruction, and balanced Type-II Elliott-Halberstam reduction.
- **Model and harness.**
  - Generation model: Gemini 4 Neon
  - Harness: Antigravity
  - Verification scope: Pinned Lean 4.36.0 (`fc4f59e5`) compilation and full public-declaration `#print axioms` audit (`[propext, Classical.choice, Quot.sound]`), `ci_pr_gate.py`, `to_delivery_fragment.py` with upstream `local_check_proof`, `main_guard.py`, `check_tool_catalog.py`, `check_links.py`, and `unittest`.
