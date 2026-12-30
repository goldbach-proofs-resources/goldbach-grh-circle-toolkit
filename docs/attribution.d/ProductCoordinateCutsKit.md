# ProductCoordinateCutsKit

Control coordinate tails after independent or fixed-size deletion and bound lists of labels by support matchings.

[Lean module](../../lean/GoldbachCircleToolkit/ProductCoordinateCutsKit.lean) · [Worked example](../../lean/Examples/ProductCoordinateCutsKitDemo.lean)

For n > 0 coordinates, delete exactly d ≤ n of them uniformly.
`RandomCut.fixed` bounds survival of every support of size at least k
by (1−d/n)^k. `RandomCut.fixed_tail` multiplies the nonnegative mass
at those degrees by 1−(1−d/n)^k and bounds the result by expected loss.
This form also applies when the factor vanishes. For independent deletion
use `RandomCut.independent` with a common retention cap r in [0,1].
For a different sampling law, `BlockTail.tail_on` requires a lower bound
on expected hits and a uniform budget for each outcome.

`MatchTail.tail_exp` estimates independent matches using an exponential
moment at z ≥ 1. `RareUnion.rare_union` subtracts the constant term and
retains a prefactor (z−1)∑p. Neither bound implies independence for
observational data. `TailStep.increment` computes the change at a single
Bernoulli coordinate from mass exactly on the boundary.

`matchingDemo` uses a deterministic alternative. Each label has a nonempty
allowed support with all scores strictly above τ ≥ 0. If distinct labels
have score product at most τ² on each axis, their supports are disjoint,
so their count is at most the matching number of the allowed family.
The strict inequality is essential for disjointness.

`Packing.mem_packings_iff_fixed` identifies membership in the family
of all packings with membership in the corresponding size class of
[FinitePackingsKit](../../lean/GoldbachCircleToolkit/FinitePackingsKit.lean).

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and examples developed
by this project with OpenAI Codex (GPT-6.3 Astra). No mathematical priority
is claimed. No third-party proof code was copied or adapted. The module
imports the toolkit’s FinitePackingsKit and uses only the standard kernel axiom allowance.
No independent human verification is claimed.
