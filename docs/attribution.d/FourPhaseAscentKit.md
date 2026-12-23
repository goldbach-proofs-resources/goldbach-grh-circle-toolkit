# FourPhaseAscentKit

Bound the number of charged moves in a search with four trials and a quartic remainder, allowing an uncharged final witness.

[Lean module](../../lean/GoldbachCircleToolkit/FourPhaseAscentKit.lean) · [Worked example](../../lean/Examples/FourPhaseAscentKitDemo.lean)

Use `bounded_search` with a potential bounded above by N, nonnegative
initial potential, threshold b > 0 and scale z > 0. The squared step
u = zb/(2N²) maximizes the guaranteed gain. When a direction has value
h > 2b and none of the four trials is a witness, the mean new potential
must be at least the old potential plus u(h-b) - u²N²/z. There exists
a path of at most 4N³/(zb²) charged moves ending at a witness, one trial
away from a witness, or at a state where all directions are at most 2b.
One last witness trial need not improve the potential.

The [joint example](../../lean/Examples/FourPhaseAscentKitDemo.lean)
uses [TwoSidedSpectralCoverKit](TwoSidedSpectralCoverKit.md) to obtain
a common deletion certificate costing at most 10b or an input with
score above b. Its trial inequality is explicit. This module does not
derive that inequality for a particular determinant potential.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and example developed
with OpenAI Codex (GPT-6 family, including GPT-6.3 Astra). The mathematics
uses completing the square and finite potential ascent.
No mathematical priority is claimed. No third-party proof code was copied
or adapted. The module imports only Mathlib and uses only the standard
kernel axiom allowance. No independent human verification is claimed.
