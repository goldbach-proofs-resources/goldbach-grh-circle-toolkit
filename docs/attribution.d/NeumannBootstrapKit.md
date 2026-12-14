# NeumannBootstrapKit

Original Lean formalization by `@Asaiuta`, contributed under Apache-2.0.

## Scope

The [module](../../lean/GoldbachCircleToolkit/NeumannBootstrapKit.lean) provides
two general finite analytic estimates:

- **Finite `ℓ² → ℓ∞` one-step Neumann bootstrap**: for a diagonally scaled
  linear system `(D + E) b = D b₀` whose normalized off-diagonal operator
  `M = D^{-1/2} E D^{-1/2}` has `ℓ²` operator norm at most `ρ < 1`,
  `scaled_residual_identity`, `residual_contraction`, and
  `one_step_coordinate_bootstrap` bound both the `D`-weighted `ℓ²` residual and
  every coordinate `|b q|`. `weighted_diagonal_bootstrap_sharp` and
  `weighted_diagonal_bootstrap` specialize this to diagonal scaling
  `D r = N / (c * Q r * f r)` under rank-one-dominated off-diagonal bounds.
- **Tilted-Cauchy exponent optimization**: `tiltExponent_sub_min`,
  `tiltExponent_ge_sqrt_two_sub`, `tiltExponent_eq_at_inv_sqrt_two`, and
  `tiltExponent_eq_iff` minimize `z + 1 / (2 * z) - 3 / 2` over `z > 0` at
  `z = 1 / √2`, together with exact rational witnesses (`7 / 10`, `3 / 4`) and
  the certified numerical enclosure `optimal_tiltExponent_bounds`.

The [examples](../../lean/Examples/NeumannBootstrapKitDemo.lean) work out a
2-coordinate application of `residual_contraction` and
`one_step_coordinate_bootstrap`, plus the rational tilt witness `z = 7 / 10`.

## Provenance and checks

Self-contained pure-Mathlib formalization; no external proof code was adapted.
Drafted with AI assistance and packaged for contribution by `@Asaiuta`.
Compilation and standard-axiom checks (`propext`, `Classical.choice`, `Quot.sound`)
are automated on Lean 4.36.0. No manual human proof review is claimed.
