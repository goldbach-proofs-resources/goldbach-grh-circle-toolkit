# Attribution for `ParityDilationObstructionKit`

- **Contributor and license.** `@yxydw98`, Apache-2.0.
- **Nature.** Original standalone pure-Mathlib Lean 4.36.0 module (zero external axioms, strictly `[propext, Classical.choice, Quot.sound]`), reusing `GoldbachCircleToolkit.ContinuousParsevalTrigKit` (`eChar`, `eChar_eq_phase`) and `GoldbachCircleToolkit.CongruenceVarianceCircleKit` (`modOrthogonality_sum`).
- **Files.**
  - Module: [ParityDilationObstructionKit.lean](../../lean/GoldbachCircleToolkit/ParityDilationObstructionKit.lean)
  - Demo: [ParityDilationObstructionKitDemo.lean](../../lean/Examples/ParityDilationObstructionKitDemo.lean)
  - Accompanying analytic claims (proof sketches, not refereed) & quantitative barrier note: [2026-12-08-parity-dilation-rank1-and-primitive-char-barriers.md](../attempts/2026-12-08-parity-dilation-rank1-and-primitive-char-barriers.md)
- **Mathematical context & scope of Lean formalization.**
  - Part I (`chi4_parity_pairing_identity`, `sum_dirichlet_parity_norm_sq`, `pow2_window_mod_eq_exact_sum`, `primitive_goldbach_identity_pow2`, `oscillatory_symmetric_window_nonneg`, `one_level_prime_sum_vanishes_on_quarter_window`): exact primitive-only Dirichlet character identity on `N = 2^k` (`k >= 3`), `chi <-> chi * chi_4` pointwise pairing, symmetric-window nonnegativity `W(u) W(1 - u) = W(u)^2 >= 0`, and quarter-window dilation support vanishing `W(u) W(n u) = 0` for `n >= 3`.
  - Part II (`hadic_fiber_alignment_zmod`, `hecke_transfer_prime_shift_identity`, `principal_mode_weighted_l2_contraction`): exact `H`-adic fiber congruence in `ZMod H`, exact finite-sum Hecke transfer identity `U_p F` (delegating modular orthogonality to `CongruenceVarianceCircleKit.modOrthogonality_sum`), and weighted Cauchy-Schwarz inequality `||V^{-1} sum w_p g_p||^2 <= V^{-1} sum w_p ||g_p||^2`.
  - Part III (`qn_dispersion_offdiag_identities`, `qn_dispersion_offdiag_empty_of_gt`, `divisor_character_phase_lock`): exact `(q, n)`-dispersion off-diagonal collapse `p_2 m_1 - p_1 m_2 = d N`, `K > Y` vanishing, and `f | N` character phase-locking.
  - Part IV (`twosided_walk_step_congruence`, `det_cyclicBidiagMatrix`, `cyclic_det_eq_zero_iff_prime_multiset_eq`, `twosided_dilation_vise_exponent`): exact 2-step walk congruence, exact `2R x 2R` cyclic bidiagonal determinant `prod x_i - prod y_i`, unique-factorization zero-determinant criterion, and the exact real-exponent equivalence `(H / Y)^{1/(2R)} Y^{1/2} <= Y <-> (H / Y)^2 <= Y^{2R}`.
  - Note on scope: Lean verifies the 16 algebraic, combinatorial, and real-exponent identities listed above; the analytic deductions, proof sketches (`Claim A`, `Claim B`), and small-`H` numerical experiments in the companion note are argued on paper only and are not formalized in Lean.
  - Literature references: S. Bettin & V. Chandee (2018), *Trilinear forms with Kloosterman fractions*, Adv. Math. 328, 1234–1262; J. B. Conrey & N. C. Snaith (2007), *Applications of the L-functions ratios conjectures*, Proc. LMS 94, 594–646; K. Soundararajan (2009), *Partial sums of the Möbius function*, J. Reine Angew. Math. 631, 141–152.
- **Model and harness.**
  - Generation model / assistant: Antigravity (Google DeepMind agentic assistant)
  - Harness: Antigravity IDE (Windows)
  - Verification scope: Pinned Lean 4.36.0 (`611c117b`, Mathlib `fc4f59e5`) compilation, pure-kernel `collectAxioms` (`[propext, Classical.choice, Quot.sound]`), `leanchecker -v`, `to_delivery_fragment.py`, `main_guard.py`, `check_tool_catalog.py`, `check_links.py`, `unittest`, and `ci_pr_gate.py`.
