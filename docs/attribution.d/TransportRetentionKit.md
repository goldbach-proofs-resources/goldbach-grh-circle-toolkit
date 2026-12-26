# TransportRetentionKit

[Lean module](../../lean/GoldbachCircleToolkit/TransportRetentionKit.lean) · [Worked example](../../lean/Examples/TransportRetentionKitDemo.lean)

Use `retained_signal` when a complex array is observed through differences between
rows, and the column pairs to discard can depend on the directed edge.

Let p be a nonnegative flow with outgoing plus incoming mass at most one
at every vertex. Its divergence agrees with the signed weights t up to
an error e. For each edge take the difference of the two rows. The quantity
`kept` sums the real Gram entries of this difference with multipliers 1 − w.
The mask w on each edge must be symmetric and nonnegative with row sums
at most D. The diagonal participates. A mask above one is allowed, in which
case its complementary weight is signed.

If the norm of the signed sum of row totals exceeds the marginal error
K ∑ |e| by at least L ≥ 0, then

    L² ≤ (total flow) × (flow-weighted kept sum + 2D × original squared norm).

Here K bounds the norm of each row total. There is no division by the flow
mass. The example turns the exact-marginal case into a strict positivity
test without asking the caller for K.

The related [directed Gram tool](DirectedGramDeletionKit.md) estimates
deletions in a given Gram array. Here the predictions are row differences,
the test starts from a signed marginal, and the conclusion charges the
error to the original array before differencing. The auxiliary results
`joint` and `separate` distinguish a combined endpoint budget from two
independent marginal budgets.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and example developed
with OpenAI Codex (GPT-6.3 Astra). The proof uses the divergence identity,
Cauchy–Schwarz and the symmetric row sum bound. No claim of mathematical
priority. No third-party proof code copied or adapted. No independent
human review is claimed.
