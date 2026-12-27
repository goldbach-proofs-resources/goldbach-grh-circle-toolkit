# WeakTestSelectionKit

Extract a small family of test vectors or a shared column from weak responses. Includes signed column extraction and tail estimates with an explicit quadratic error.

[Lean module](../../lean/GoldbachCircleToolkit/WeakTestSelectionKit.lean) · [Worked example](../../lean/Examples/WeakTestSelectionKitDemo.lean)

For a common real test of norm at most one, suppose the squared vector
norms are at most B and absolute responses are at least √η, with η > 0.
`WeakPacking.extract_oriented` selects at most 2B/η representatives.
After sign calibration each remaining vector has inner product greater
than η/2 with a representative. `SparseTests.approx` represents a unit-ball
input by at most 1/ε² test labels with residual correlations at most ε.
It controls the specified tests, without guaranteeing coordinatewise accuracy.

For a nonnegative coefficient table with row sums at most A, squared
row norms at most D and column heights Y of squared norm at most B,
`WeakBucket.extract` uses row weights of total mass at most one.
A weighted second moment at least η > 0 gives a column of height
at least √η/(2A) meeting row weight at least η/(4BD).
`DirectedBucket.extract` allows signed entries z bounded above by aY
and uses the squared positive part of each row sum. It counts rows
with a > 0 and z ≥ a√η/(2A) in the selected column.

The demos specialize the column result to unit budgets and prove
a half-energy criterion for `WeakMass.dispersion` under a weighted
first-moment constraint and a separate quadratic remainder.
The two applications require their respective budget hypotheses.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and example developed
for this project with OpenAI Codex (GPT-6.3 Astra). No mathematical
priority is claimed. No third-party proof code was copied or adapted.
The module imports only Mathlib and uses only the standard kernel axiom
allowance. No independent human verification is claimed.
