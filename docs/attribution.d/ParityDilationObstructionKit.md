# Attribution for `ParityDilationObstructionKit`

- **Contributor and license.** `@yxydw98`, Apache-2.0.
- **Nature.** Original standalone pure-Mathlib Lean 4.36.0 module (zero external axioms, strictly `[propext, Classical.choice, Quot.sound]`), reusing `GoldbachCircleToolkit.ContinuousParsevalTrigKit` for `eChar`.
- **Files.**
  - Module: [ParityDilationObstructionKit.lean](../../lean/GoldbachCircleToolkit/ParityDilationObstructionKit.lean)
  - Demo: [ParityDilationObstructionKitDemo.lean](../../lean/Examples/ParityDilationObstructionKitDemo.lean)
  - Accompanying analytic proof & quantitative barrier note: [2026-12-08-parity-dilation-rank1-and-primitive-char-barriers.md](../attempts/2026-12-08-parity-dilation-rank1-and-primitive-char-barriers.md)
- **Mathematical context & references.**
  - Part I (`chi4_parity_pairing_identity`, `sum_dirichlet_parity_norm_sq`, `pow2_window_mod_eq_exact_sum`, `primitive_goldbach_identity_pow2`, `oscillatory_symmetric_window_nonneg`, `one_level_prime_sum_vanishes_on_quarter_window`): exact primitive-only Dirichlet character identity on `N = 2^k` (`k >= 3`), `chi <-> chi * chi_4` parity pairing, and quarter-window zero-error 1-level prime-sum vanishing.
  - Part II (`hadic_fiber_alignment_zmod`, `sum_eChar_div_eq_ite`, `hecke_transfer_prime_shift_identity`, `principal_mode_weighted_l2_contraction`): exact `H`-adic fiber congruence in `ZMod H`, exact Hecke transfer identity `U_p F`, and weighted Cauchy-Schwarz contraction on the principal mode.
  - Part III (`qn_dispersion_offdiag_identities`, `qn_dispersion_offdiag_empty_of_gt`, `divisor_character_phase_lock`, `indicator_support_minor_arc_migration`): exact `(q, n)`-dispersion off-diagonal collapse `p_2 m_1 - p_1 m_2 = d N`, `K > Y` vanishing, `f | N` character phase-locking, and the 2-index `X_ind = 1_{q_1 = q_2}` minor-arc migration counterexample.
  - Part IV (`twosided_walk_step_congruence`, `det_cyclicBidiagMatrix`, `cyclic_det_eq_zero_iff_prime_multiset_eq`, `twosided_dilation_vise_exponent`): exact `2R x 2R` cyclic bidiagonal determinant for closed walks on `p_1 u' + p_2 q = H`, unique-factorization zero-determinant criterion, and the exact `rho = 1/2` Alon-Boppana / tree-walk vise equivalence.
  - Literature references: S. Bettin & V. Chandee (2018), *Trilinear forms with Kloosterman fractions*, Adv. Math. 328, 1234–1262; J. B. Conrey & N. C. Snaith (2007), *Applications of the L-functions ratios conjectures*, Proc. LMS 94, 594–646; K. Soundararajan (2009), *Partial sums of the Möbius function*, J. Reine Angew. Math. 631, 141–152.
- **Model and harness.**
  - Generation model / assistant: Antigravity (Google DeepMind agentic assistant)
  - Harness: Antigravity IDE (Windows)
  - Verification scope: Pinned Lean 4.36.0 (`611c117b`, Mathlib `fc4f59e5`) compilation (`verify.py`) and full public-declaration `#print axioms` audit (`[propext, Classical.choice, Quot.sound]`), `to_delivery_fragment.py` with upstream `local_check_proof`, `main_guard.py`, `check_tool_catalog.py`, `check_links.py`, `unittest`, and `ci_pr_gate.py`.
