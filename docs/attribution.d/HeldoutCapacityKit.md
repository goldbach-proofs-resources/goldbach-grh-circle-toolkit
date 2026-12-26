# HeldoutCapacityKit

Transfer a signed prediction to a held-out sample and rescale an allocation from estimated capacities to actual ones with unit loss coefficient. Includes masked cancellation and sparse restrictions.

[Lean module](../../lean/GoldbachCircleToolkit/HeldoutCapacityKit.lean) · [Worked example](../../lean/Examples/HeldoutCapacityKitDemo.lean)

Start with nonnegative weights w and a signed correlation of z with t
at least m. Suppose the weighted squared energies of z and t are bounded
by B and D, the energy of z on the discarded subset is at most e, and
the squared replacement error of r relative to t is at most η.
`Heldout.replace_predictor` bounds the retained correlation with r below
by m − √(eD) − √(Bη). `SampleVariance.coordinates` can account for the
error when the centered sampling factors have diagonal second moments.
`SparseRestriction.mixture` keeps separate signed and absolute guarantees
under a convex mixture of branch-dependent restrictions.

For estimated capacities T and true capacities E, take 0 ≤ g ≤ T and
a benchmark f ≤ E with ∑ min(f,T) ≤ ∑ g. `CapacityTransfer.transfer_sharp`
gives ∑ f ≤ ∑ (g/T)E + ∑ |E−T|. The coefficient of the discrepancy is one.
The example uses the same ratio for every comparison satisfying X² ≤ EG,
where E and G are nonnegative. Lean takes the ratio to be zero at T = 0.

`MatchedMass.budget` controls positive and negative capacity within cells.
`CRTBalance.masked` handles a balanced row-independent main term with
arbitrary pair deletions. `CRTResidual.residual` retains only pairs with
divisor parameter different from one. Actual sampling laws, estimates on
the held-out subset and arithmetic counting errors remain inputs.

## Attribution

ZanyDReam, Apache-2.0. The project developed the original Lean code and
worked example with OpenAI Codex (GPT-6.3 Astra). No mathematical priority
is claimed. No third-party proof code was copied or adapted. The module
imports only Mathlib and uses the standard kernel axiom allowance.
No independent human verification is claimed.
