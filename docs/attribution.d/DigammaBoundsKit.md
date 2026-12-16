# Attribution Shard: `DigammaBoundsKit`

- **Component paths**: `lean/GoldbachCircleToolkit/DigammaBoundsKit.lean` and
  `lean/Examples/DigammaBoundsKitDemo.lean`.
- **Nature and licence**: an independently written pure-Mathlib Lean 4.36.0 module giving
  unconditional digamma bounds via the Euler product for the Gamma function, released under
  Apache-2.0.
- **Content**: the module assembles the elementary Weierstrass-product route to bounds on
  `Complex.digamma = ψ = Γ'/Γ`:
  * elementary estimates for `log (1 + w)` on `‖w‖ ≤ 1/2`;
  * convergence and product lemmas for a general zero sequence `a : ℕ → ℂ`
    (`GoldbachMain.summable_sub_one_weierstrassE1`, `summable_log_weierstrassE1`,
    `tprod_weierstrass_ne_zero`, `hasProdLocallyUniformly_weierstrassE1`,
    `logDeriv_finset_weierstrass`, `logDeriv_tprod_weierstrass`);
  * the finite Weierstrass identity for `Complex.GammaSeq` (`GoldbachPsi.inv_GammaSeq_eq`),
    the convergence of the product (`GoldbachPsi.tendsto_prod_psi`), and the Euler product
    `1 / Γ(s) = s exp (γ s) ∏'_j weierstrassE1 (s / (-(j+1)))`
    (`GoldbachPsi.inv_Gamma_eq_tprod`);
  * the partial-fraction series for the digamma function (`GoldbachPsi.digamma_eq_tsum`);
  * the unconditional bound `‖ψ(s)‖ ≤ γ + 4 + (π² / 6) ‖s‖` for `1 / 4 ≤ Re s`
    (`GoldbachPsi.norm_digamma_le`), a general-threshold version with slack
    (`GoldbachPsi.norm_digamma_le_gen`), and the corresponding bound on `ψ'`
    (`GoldbachPsi.norm_deriv_digamma_le`).
  The module contains no Goldbach statement, no platform task proof and no third-party
  mathematical source.
- **Sources and duplicate check**: the elementary factor `E₁` and its basic properties are
  **imported** from `GoldbachCircleToolkit.ZetaCriticalLineHadamardKit`
  (`ZetaZeroDensityFoundation.weierstrassE1`, `weierstrassE1_norm_sub_one_le`,
  `weierstrassE1_eq_zero_iff`, `weierstrassE1_logDeriv`); this module does not redefine the
  factor. The basic entire-function exponential factorisation
  (`ZetaZeroDensityFoundation.entire_ne_zero_exists_cexp_eq`, in
  `ZetaHadamardClosureKit`) is not restated here either. The new content is the
  Weierstrass-product convergence machinery, the `GammaSeq` identity, the Euler product and
  the digamma estimates. The closest existing module is `DigammaRealBoundsKit`, which proves
  real-axis convexity bounds and a Mittag-Leffler series, not the complex offline bound at
  `Re s ≥ 1/4` proved here.
- **Generation and review statement**: generation model: deepseek-flash. Harness: DeepSeek
  Harness. Review scope: statement-by-statement check against the intended bounds, a local
  compile of the module with Lean 4.36.0 and Mathlib `fc4f59e`, and a check of the reported
  `#print axioms` output (all declarations depend only on `propext`, `Classical.choice`,
  `Quot.sound`). The submitter is responsible for the content.
