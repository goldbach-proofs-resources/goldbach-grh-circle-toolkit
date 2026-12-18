# DigitGateMomentsKit

The original module bounds gated integrals, deletion costs and residual energy using supplied grid densities, test energies or shell budgets. Lean implementation by ZanyDReam with OpenAI Codex (GPT-6 family) assistance, Apache-2.0. The foundational inequalities are classical.

## Open intervals from three moments

This extends [PR #293](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/293) with a general measure-theoretic interface. Write M for the moment generating integral. Given M(u) ≥ C, M(u − h) ≤ L and M(u + h) ≤ R, `IntervalTilt.lower_le_measure_of_three_moments` bounds the mass of a < D < b below by (C − exp(ha)L − exp(−hb)R)/exp(ub). It requires u,h ≥ 0, measurability and integrability at the shifted tilts. No normalization to a probability measure is needed.

The two tails include the boundary atoms. `threeAtomTiltDemo` puts mass exactly at both excluded endpoints. The exponential comparison is classical. The contribution is an open-interval lower certificate with explicit moments, together with an integrable-envelope form. The estimates on M must be supplied separately.

The extension and its example are independent Mathlib implementations by ZanyDReam, released under Apache-2.0. OpenAI Codex (GPT-6 family) assisted with the Lean code, examples, packaging and checks. No claim of mathematical priority or independent human review is made.

## A continuous 64-step example

[The demo](../../lean/Examples/DigitGateMomentsKitDemo.lean) also imports
[CosineTransferKit](CosineTransferKit.md). For $V=\cos(2\pi x)/3-\cos(4\pi x)/10$
and $D=\sum_{i<64}V(3^i x)$ its two checked integer witnesses give
$\int e^D\ge 5.38$ and $\int e^{2D}\le 435$ on $(0,1]$.
`GoldbachCircleToolkit.IntervalExample.certified` concludes
$\mu\{0.01<D/64<0.09\}\ge 1/250$ without an external moment assumption.
The general three-moment interface remains independent of the witness module.
