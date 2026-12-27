# ProductBandEnergyKit

Control masked energy on a finite product set by its restricted divisor multiplicities. A pointwise bound on the sum of squared weights yields a bilinear estimate.

[Lean module](../../lean/GoldbachCircleToolkit/ProductBandEnergyKit.lean) · [Worked example](../../lean/Examples/ProductBandEnergyKitDemo.lean)

Use `energy_eq` to count the exact fibers of multiplication.
For `multiplier`, the first coordinates must be positive and the
mask contractive. Supply a divisor count bound d on the product image
only. The second coordinate may be zero, in which case every first
coordinate divides zero. The demo shows equality in this extreme case.

For `common_band`, supply nonnegative amplitudes dominated by one
envelope at each sample and a bound D on the sum of squared weights.
The other factor must have energy bounded by the masked product energy.
Finite double counting and Cauchy–Schwarz then give a factor Dd in
the squared bilinear bound. The result gives no automatic savings
when many products coincide.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and worked example
developed for this project with OpenAI Codex (GPT-6.3 Astra).
No mathematical priority or independent human verification is claimed.
No third-party proof code was copied or adapted.
This module imports Mathlib and `GoldbachCircleToolkit.CollisionEntropyUncertaintyKit`
and uses `CollisionEntropyUncertainty.mulSupport`, `CollisionEntropyUncertainty.mulRepCount`.
