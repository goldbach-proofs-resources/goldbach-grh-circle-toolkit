# WeylScalarTransferKit

Weyl pairing, twisted changes of variables and trace recovery for finite complex arrays.

[Lean module](../../lean/GoldbachCircleToolkit/WeylScalarTransferKit.lean) · [Worked example](../../lean/Examples/WeylScalarTransferKitDemo.lean)

For a unit bicharacter on an additive abelian group, `WeylScalar.pairing` reduces a finite cross pairing to one relative shift and one relative modulation with a unit prefactor. The pairing uses conjugation on the second factor. Symmetry and nondegeneracy are unnecessary.

`ScalarExchange.exchange_error` charges the sum of absolute weight displacements under a permutation with a fixed twist, for a test of modulus at most one. `ScalarRank.trace_le` separates a residual diagonal and off-diagonal observations for a constant diagonal matrix. The demo turns a left annihilator of the input into a lower bound on off-diagonal mass. The annihilator and its entrywise bound must be supplied.

For local estimates use `ScalarLift.energy_error` to retain the complex model on overlaps while summing absolute errors. `ScalarSupport.weighted_sq` only requires positive weights on the active support. `PhaseCapacity.low_dim_cut` charges excess reciprocal dimension only below a chosen threshold, given separate unit-energy and pointwise capacity bounds.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and examples by this project
with OpenAI Codex (GPT-6.3 Astra). No mathematical priority is claimed.
No third-party proof code was copied or adapted. The module imports only
Mathlib and uses only the standard kernel axiom allowance.
No independent human verification is claimed.
