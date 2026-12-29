# Attribution for `AffineIdealLatticeCRTKit`

- **Contributor and license.** `dhw1225`, Apache-2.0.
- **Module and example.** [AffineIdealLatticeCRTKit.lean](../../lean/GoldbachCircleToolkit/AffineIdealLatticeCRTKit.lean) and [AffineIdealLatticeCRTKitDemo.lean](../../lean/Examples/AffineIdealLatticeCRTKitDemo.lean).
- **Model and harness.** Formalized with Antigravity (Google DeepMind) and verified against pinned Lean `4.36.0` + Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `#print axioms`, `leanchecker -v`, and the repository deterministic gates.
- **Sources.** Independent pure-Mathlib formalization of arbitrary-dimension affine ideal-lattice CRT box averaging (`crtHom_surjective`, `sum_surj_addHom`, `ideal_crt_cube_sum`, `ideal_crt_basis_box_avg`), motivated by non-Galois number fields and non-maximal orders where coprime ideals need not have coprime rational norms. No third-party Lean source is adapted.

The review revision by @dhw1225 with OpenAI GPT-6 in Codex narrows the Mathlib imports and clarifies the uniform fibres in `sum_surj_addHom`.

## Non-duplication

- **Mathlib:** provides `Ideal.quotientInfRingEquivPiQuotient` (abstract CRT), but no basis-coordinate period-cube / box-averaging discrepancy bound for `m • R ⊆ 𝔟` without rational norm coprimality.
- **This repository:** `CrossModCRTSupportLockKit` treats 1D integer intervals modulo pairwise-coprime rational integers; `AffineIdealLatticeCRTKit` works in arbitrary finite rank `ι` over arbitrary commutative rings and coprime ideals whose rational norms need not be coprime.
