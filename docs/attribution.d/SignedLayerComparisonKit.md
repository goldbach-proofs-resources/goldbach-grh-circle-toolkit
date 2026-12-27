# SignedLayerComparisonKit

Build profiles on an increasing chain, compare signed edge energies and recover common vertex heights.

[Lean module](../../lean/GoldbachCircleToolkit/SignedLayerComparisonKit.lean) · [Worked example](../../lean/Examples/SignedLayerComparisonKitDemo.lean)

For an increasing real chain with first value zero, `Profile.moment_eq`
computes the weighted second moment of each profile. The weight of a step
is the difference of consecutive squared amplitudes. The full-height
prefix has mass equal to the squared amplitude. `ProfileDistance.distance_le`
bounds the weighted squared distance by four times the squared spacing.

Use `Comparison.simultaneous` for a finite edge family with couplings in
[-1, 1] and any collection of nonnegative edge weights. The same layer
coefficients, divided by four, respect every specified budget and retain
one quarter of the vertex prefix masses. They need not sum to one.
`Assembly.assemble` converts weighted profiles back into nonnegative
vertex heights. In this direction the signed couplings may be arbitrary.

For a directed discrepancy, `Flow.global_bound` uses the edge condition
WR ≤ Q(W−R) with 0 ≤ R ≤ W and Q ≥ 0, together with vertex capacities.
`OrbitDensity.density_sq` bounds concentration on permutation orbits.
`Sweep.sweep` and `Split.split_weighted` preserve downward-closed
constraints. `Budget.exists_round` retains half the target mass in a
single positive-probability outcome when each second moment is at most
twice the squared mean. It assumes the target is bounded by that mean.
`Budget.exists_budget` applies the coordinatewise upper bound to
preserve any family of linear budgets with nonnegative coefficients.

The examples specialize the comparison to a reversed edge and derive a
one-sided inequality whose equality occurs at x = 2y for y ≥ 0.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and worked example
developed for this project with OpenAI Codex (GPT-6.3 Astra).
No mathematical priority is claimed. No third-party proof code was
copied or adapted. This module imports only Mathlib
and uses only the standard kernel axiom allowance.
No independent human verification is claimed.
