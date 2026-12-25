# RankDefectRecoveryKit

Use one tight rank certificate and two adjunctions to recover the extremal defect spaces by bounded iteration.

[Lean module](../../lean/GoldbachCircleToolkit/RankDefectRecoveryKit.lean) · [Worked example](../../lean/Examples/RankDefectRecoveryKitDemo.lean)

For a measurement $M$, `Measurement` packages two Galois connections and
the inclusion $M(P(X))\subseteq C(X)$. The signed defect is
$\dim P(X)-\dim C(X)$. Given a single subspace with defect equal to
the nullity, `Measurement.recover_extrema` proves that iteration from
bottom and top gives the least and greatest maximizers. The iteration
count is the dimension of the indexing space. `Measurement.accepts_iff`
makes the lower iterate itself a complete test for existence of a tight
witness for this measurement.

`Measurement.recover_scaled` requires a positive integral scale and
its dimension identity. `Measurement.rounded_max` uses a weaker strict
gap for the value alone. The user supplies the adjunctions and
compatibility. No generic-rank or sampling assumption is hidden in the
interface.

The demo proves that the tight spaces for a zero measurement with input
$X \mapsto f^{-1}(X)$ and output $X \mapsto g(X)$ are exactly the spaces
between the range of $f$ and the kernel of $g$. In dimension three,
`Demo.axis_and_plane` recovers a line and a plane. Both endpoints differ
from the initial bottom and top spaces.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and example developed
with OpenAI Codex (GPT-6 family, including GPT-6.3 Astra). Mathematical
ingredients include rank-nullity, Galois connections and monotone fixed-point iteration.
`restricted_rank` specializes Mathlib's `LinearMap.lift_rank_map_add_rank_inf_ker`
to finite dimensions, allowing different source and target universes.
The contribution is the stated interface and proof. No priority claim
for the underlying mathematics. No third-party proof code was copied or
adapted. Only Mathlib imports and the standard axiom allowance are used.
No independent human verification is claimed.
