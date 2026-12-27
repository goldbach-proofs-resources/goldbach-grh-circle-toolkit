# ExceptionalBiasKit

Locate negative real parts from a large weighted product and bound the cost of meeting many signed tests under pointwise caps. Includes cutoff corrections and stability relative to a prescribed reference.

[Lean module](../../lean/GoldbachCircleToolkit/ExceptionalBiasKit.lean) · [Worked example](../../lean/Examples/ExceptionalBiasKitDemo.lean)

For a finite complex array z, take probabilities p in [0,1] and bounds
‖zᵢ‖ ≤ aᵢ ≤ 1. Set A = ∑ pᵢ > 0. If the product of
1 + pᵢ(‖1−zᵢ‖²−1) is at least exp(∑ pᵢaᵢ² + 2η) for η > 0,
then indices with Re zᵢ ≤ −η/(2A) have total weight at least η/2.
The worked example combines `SuffixBias.bias` and `BiasTail.negative_mass`.
For truncated sums, `GateShell.bound` localizes the error to (t−L,t]
for increments in [0,L] and normalized complex weights. `LogCharge.components`
and `ShellSum.shell_sum` control additive and exponential shell costs.

For shared signed tests use `PooledBias.pooled` to preserve overlaps, or
`ClippedBias.joint_gap` for a nonnegative combination of the constraints.
The penalty `ClippedBias.clippedPotential` is max(t,0)² − max(t−a,0)².
With nonnegative weights and 0 ≤ u ≤ a, this certificate also bounds the
weighted squared distance from the clipped score. `PriceShift.remainder`
allows a reference v and a score shift orthogonal to u−v.
`PositiveMoment.lower` and `PositiveSupport.support` give one-sided
tests when fourth-moment bounds or a minimizing profile are available.
The caller supplies the multipliers or the minimizing property.
The lemmas do not construct a common optimizer.

## Attribution

ZanyDReam, Apache-2.0. The project developed the original Lean code and
worked example with OpenAI Codex (GPT-6.3 Astra). No mathematical priority
is claimed. No third-party proof code was copied or adapted. The module
imports only Mathlib and uses the standard kernel axiom allowance.
No independent human verification is claimed.
