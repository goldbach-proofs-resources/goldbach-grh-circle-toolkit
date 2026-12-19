# BipartiteParityAndUnitaryCharKit

Original Lean formalization by `@Asaiuta`, contributed under Apache-2.0.

## Scope

The [module](../../lean/GoldbachCircleToolkit/BipartiteParityAndUnitaryCharKit.lean)
formalizes five self-contained finite spectral, harmonic, and scaling results:

- **Prime-multiplication bipartite walk `Ω`-conservation and Selberg parity**:
  `omega_conservation_eigenvector`, `selberg_parity_exact_eigenvector`, and
  `selberg_parity_normalized_walk_fixed_point` prove that any function of the
  prime-factor multiplicity `Ω(n)`—in particular `1 - (-1)^Ω(n)`—is an exact
  fixed point of the normalized two-step walk `D_L⁻¹ A D_R⁻¹ Aᵀ`.
- **Isolated-leaf eigenvector**: `isolated_leaf_eigenvector_transpose_mul` shows
  that a right vertex whose left neighbors have degree `1` yields an exact
  coordinate eigenvector of `Aᵀ A` with zero off-diagonal mixing.
- **Unitary character transfer matrices**: `charTransferMatrix_unitary` and
  `charTransferMatrix_preserves_l2_norm` prove that for any finite abelian group
  `G` and unimodular phase `ψ : G → ℂ`, the symmetric character matrix
  `U(χ₁, χ₂) = |G|⁻¹ ∑_{g ∈ G} ψ(g) χ₁(g) χ₂(g)` satisfies `U U^* = I` and
  preserves the `ℓ²` norm exactly.
- **Four-factor sieve-range inaccessibility**: `four_factor_sieve_inaccessibility`
  establishes linear bounds on four ordered simplex weights above `1 / 8` under
  distribution level `θ ≤ 5 / 8`.
- **Measure–error scaling tradeoff**: `measure_error_tradeoff` and
  `measure_error_tradeoff_l4` convert `N * L^C * √μ ≤ ε * (N / L²)` into
  `μ ≤ ε² / L^(2C + 4)` (and `μ ≤ ε² / L⁴` for `L ≥ 1`, `C ≥ 0`).

The [examples](../../lean/Examples/BipartiteParityAndUnitaryCharKitDemo.lean)
instantiate `charTransferMatrix_preserves_l2_norm` on `ZMod 2` and
`measure_error_tradeoff_l4` at concrete parameters.

## Provenance and checks

Self-contained pure-Mathlib formalization; no external proof code was adapted.
Drafted with AI assistance and packaged for contribution by `@Asaiuta`.
Compilation and standard-axiom checks (`propext`, `Classical.choice`, `Quot.sound`)
are automated on Lean 4.36.0. No manual human proof review is claimed.
