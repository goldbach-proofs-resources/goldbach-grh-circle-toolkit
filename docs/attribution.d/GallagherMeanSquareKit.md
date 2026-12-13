# GallagherMeanSquareKit

Contributor `@xiyveyveyve`. Released under Apache-2.0.

This module provides a pure-Mathlib formalization of Gallagher's lemma on the real line (`gallagher_mean_square_nat`): for any finite set `I : Finset ℕ`, coefficient map `c : ℕ → ℂ`, and integer `H ≥ 1`, the integral of `‖∑ m ∈ I, c m * e(m β)‖^2` over `[-1/(2H), 1/(2H)]` is bounded by `(π / 2)^2 / H^2` times `∫ y : ℝ, ‖∑_{y < m ≤ y + H} c m‖^2 dy`.

The proof combines a lower bound `(2 / π) * H` on the Dirichlet kernel `∑_{r=0}^{H-1} e(-r β)` on `|β| ≤ 1/(2H)` (`norm_dirichlet_kernel_ge`), finite Parseval on `[-1/2, 1/2]` (`parseval_int_half`), and exact step-function integration over unit intervals `[k - 1, k)`. Unlike `FareySobolevKit` (discrete Farey/Sobolev sampling) and `FejerSamplingKit` (finite-measure grid sampling), this targets the continuous `ℝ`-integral formulation of Gallagher's inequality.

AI assistance used Claude/Gemini in Antigravity. Compiled and axiom-audited under Lean `v4.36.0` (`propext`, `Classical.choice`, `Quot.sound`).
