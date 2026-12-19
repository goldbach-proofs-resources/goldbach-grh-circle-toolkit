# AdaptiveCutoffAndOverlapKit

Original Lean formalization by `@Asaiuta`, contributed under Apache-2.0.

## Scope

The [module](../../lean/GoldbachCircleToolkit/AdaptiveCutoffAndOverlapKit.lean)
provides finite-sum stability, overlap, and obstruction bounds for positive-part losses:

- **Adaptive-cutoff `2E` stability**: `inf'_sub_abs_le`, `ref_sub_inf'_le_two_mul`,
  `sum_posPart_adaptive_inf_bound`, and `sum_posPart_target_vs_approx_bound` prove that
  choosing independent minimizing parameters per row and order improves a positive-part sum
  by at most twice the summed uniform approximation error.
- **Overlap identity, harmonic lower bound, and capacity concave bound**:
  `posPart_sub_eq_left_sub_min`, `sum_posPart_sub_eq_sub_overlap`, `harmonic_le_min`,
  `sum_harmonic_le_overlap`, `four_mul_weighted_overlap_le_capacity`,
  `sum_posPart_sub_le_capacity_sqrt`, and `sum_posPart_sub_le_capacity_mul_sqrt`.
- **Two-row marginal-separation obstruction**: `two_row_marginal_separation` constructs two
  rows realizing any nonnegative global marginals with zero overlap and full positive-part loss.

The [examples](../../lean/Examples/AdaptiveCutoffAndOverlapKitDemo.lean)
instantiate the capacity square-root bound on `Fin 2` and the two-row obstruction at
`(E_tot, O_tot) = (2, 3)`.

## Provenance and checks

Self-contained pure-Mathlib formalization; no external proof code was adapted.
Drafted with AI assistance and packaged for contribution by `@Asaiuta`.
Compilation and standard-axiom checks (`propext`, `Classical.choice`, `Quot.sound`)
are automated on Lean 4.36.0. No manual human proof review is claimed.
