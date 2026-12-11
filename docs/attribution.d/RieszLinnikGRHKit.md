# Riesz-Weighted Inverse Mellin Contour Shift and Linnik's Theorem under GRH (`RieszLinnikGRHKit`)

Pure-Mathlib Tier-1 module (`lean/GoldbachCircleToolkit/RieszLinnikGRHKit.lean`) providing a
self-contained, zero-counting-free path from a pluggable Generalized Riemann Hypothesis (GRH)
assumption to explicit Riesz-weighted von Mangoldt estimates and Linnik's theorem on the least
prime in an arithmetic progression.

## Overview & Public Interface

Namespace: `GoldbachCircleToolkit.RieszLinnikGRH`.

1. **Analytic continuation, strip bounds, and `Re s = 2` lower bounds**
   - `LFunction_eq_regularizedLSeries`, `norm_LFunction_le_of_re_ge`: identifies nonprincipal
     `χ.LFunction` with `regularizedLSeries` on `Re s > 0` and proves `‖L(s, χ)‖ ≤ 2 q (1 + ‖s‖)`
     on `Re s ≥ 5/8`.
   - `holoZeta`, `holoZeta_one`, `holoZeta_differentiableAt`, `holoZeta_eq`,
     `norm_holoZeta_le_of_re_ge`: holomorphic continuation of `(s - 1) ζ(s)` on `Re s > 0` with
     `holoZeta 1 = 1` and `‖holoZeta s‖ ≤ 4 (1 + ‖s‖)^2` on `Re s ≥ 5/8`.
   - `norm_LSeries_re_two_ge`, `norm_LFunction_re_two_ge`, `norm_holoZeta_re_two_ge`: elementary
     telescoping proof of the uniform lower bound `1/4 ≤ ‖·‖` along `Re s = 2`.
2. **Zero-free disk holomorphic logarithm and Borel–Carathéodory log-derivative bound**
   - `exists_holo_log_on_ball`: constructs a holomorphic primitive `g` of `F'/F` on `ball c R'`
     (`0 < R' < R`) with `g c = 0` and `F z = F c * exp (g z)` via `cauchyPowerSeries`.
   - `norm_logDeriv_le_of_ball`: proves `‖F'(z)/F(z)‖ ≤ 1344 (log (M / ‖F c‖) + 1)` on
     `closedBall c (5/4)` for any zero-free holomorphic `F` bounded by `M` on `ball c (11/8)`
     via Mathlib's `Complex.borelCaratheodory_zero` and Cauchy's derivative estimate.
3. **Riesz inverse Mellin pole evaluation and vertical contour shift**
   - `mellinInv_pole_term`: evaluates `mellinInv 2 (fun s => (1/(s-1))/(s*(s+1))) (1/x)` as
     `x/2 - 1 + 1/(2x)` for `x ≥ 1` via partial fractions (avoiding residue calculus).
   - `norm_mellinInv_shift_le`: shifts the vertical Riesz inverse Mellin integral from `Re s = 2`
     to `Re s = 3/4` via `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`
     for any `G` holomorphic on `Re s > 1/2` with `‖G s‖ ≤ K (1 + log (1 + |Im s|))` on
     `3/4 ≤ Re s ≤ 2`, obtaining `‖mellinInv 2 (G / (s (s + 1))) (1/x)‖ ≤ 10 K x^(3/4)`.
4. **Riesz-weighted von Mangoldt estimates and Linnik's theorem under GRH**
   - `rieszMeanSum_vonMangoldt_bound`: under GRH,
     `‖∑_{n ≤ x} Λ(n) (1 - n/x) - (x/2 - 1 + 1/(2x))‖ ≤ 107520 x^(3/4)` for `x ≥ 1`.
   - `rieszMeanSum_twist_vonMangoldt_bound`: under GRH, for nonprincipal `χ mod m`,
     `‖∑_{n ≤ x} χ(n) Λ(n) (1 - n/x)‖ ≤ 13440 (1 + log (40 m)) x^(3/4)` for `x ≥ 1`.
   - `exists_prime_modEq_le_pow_six_of_grh`: under GRH, every coprime residue class `c mod m`
     with `m ≥ 1200000^4` contains a prime `p ≤ m^6`.
   - `linnik_of_grh`: under GRH, `∃ L, ∀ m ≥ 2, c.Coprime m → ∃ p, p.Prime ∧ p ≡ c [MOD m] ∧ p ≤ m^L`.

## Relation to Existing Toolkit Modules

- Imports [`RegularizedLSeriesMellinKit`](../../lean/GoldbachCircleToolkit/RegularizedLSeriesMellinKit.lean)
  directly for `cpowTailIntegral`, `regularizedLSeries`, `summatoryDiscrepancy`, `rieszMeanKernel`,
  `rieszMeanSum`, `mellinInv_rieszMeanKernel`, and `mellinInv_LSeries_eq_rieszMeanSum` without
  duplicating any of those declarations.
- Imports [`VonMangoldtNoncoprimeAndLogSeriesKit`](../../lean/GoldbachCircleToolkit/VonMangoldtNoncoprimeAndLogSeriesKit.lean)
  directly for `vonMangoldt_noncoprime_sum_le_nat`.
- Complements [`AnalyticDiskDivisorLogDerivKit`](../../lean/GoldbachCircleToolkit/AnalyticDiskDivisorLogDerivKit.lean)
  (which handles disks containing zeros via Blaschke–Jensen factors) by packaging the zero-free
  strip log-derivative bound directly for `L(s, χ)` and `(s - 1)ζ(s)` together with the Riesz
  contour shift and Linnik closure.
- Complements [`TruncatedLinnikDirichletKit`](../../lean/GoldbachCircleToolkit/TruncatedLinnikDirichletKit.lean)
  (algebraic truncated Linnik convolution identities) with the analytic GRH → least prime in AP
  theorem.

## Provenance, License & Model Declaration

- **Nature**: Original pure-Mathlib Tier-1 contribution, distilled after the accepted ProofMesh
  verification of `op_repair_bounded_ap_prime` (`L-odd-perfect-red-a-repair-pay-new-prime-square`,
  status `VERIFIED`). Contains no spoiler proofs for any open/unaccepted task.
- **License**: Apache-2.0 (`LICENSE`).
- **Contributor**: `@LeenDenVan` (Zheng Yong).
- **Generation Model / Harness**: Gemini 4 Neon / Antigravity.
- **Verification**: Compiled against pinned Lean `4.36.0` + locked Mathlib (`goldbach-proofs/lean`)
  with `-DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072`, `verify.py`,
  `main_guard.py`, `check_tool_catalog.py`, `check_links.py`, `to_delivery_fragment.py`, and
  `unittest`. Every declaration's `#print axioms` footprint is a subset of
  `[propext, Classical.choice, Quot.sound]`.
