# BipartiteFourCycleKit

Original Lean formalization by catouse, contributed under Apache-2.0.

Let a bipartite graph have `m` edges, left degrees at most `D` and
right degrees at most `E`. Select ordered four-cycles. Suppose that
each pair of vertex subsets `A, B` contains at most `Q |A| |B|`
selected cycles. Then their total number `s` satisfies

```text
s^3 ≤ 2 Q m^3 D^2 E^2.
```

- `four_cycle_bound` gives this estimate for finite vertex sets of
  arbitrary types. Vertices may repeat. Selecting only cycles with
  distinct vertices gives the usual proper-cycle version.
- `four_cycle_moments` retains degree and codegree sums, which can
  give smaller bounds for irregular graphs.
- `selection_bound` gives the counting step for an indexed family of
  finite sets with bounded pair multiplicities.

## Proof

Fix two left vertices and write U for their common right neighbours.
Let S be the set of selected ordered right pairs for these left vertices.
For every pair (x, y) in S and every w in U, use the smaller of the two
codegrees q(w, x) and q(w, y) as a weight. Both codegrees are positive.
Cauchy–Schwarz bounds the square of the number of triples (x, y, w)
by the product of the total weight and total reciprocal weight.

The reciprocal of a minimum is bounded by the sum of the reciprocals.
The pair (w, x) belongs to the common neighbourhood of q(w, x)² ordered
left pairs, so summing the reciprocals cancels one power. To bound the
direct weights, sum over integer thresholds. At each threshold k, both x
and y must have codegree with w greater than k. Apply the local bound
to this set on the right and the neighbours of w on the left.
A finite Hölder inequality combines these estimates over the left pairs.

The [worked example](../../lean/Examples/BipartiteFourCycleKitDemo.lean)
selects all ordered choices in a complete bipartite graph. Its two sides
may have different types and sizes. The cubic upper bound is twice the
actual cube, so any universal multiplicative constant must be at least one.

## Verification and tools

The only direct dependency is Mathlib. The Lean 4.36.0 axiom audit permits
only `propext`, `Classical.choice` and `Quot.sound`.

Generated with OpenAI GPT-6 in Codex 0.177.4. The contributor authorized
submission. Compilation and axiom checks are automated. No manual proof
review is claimed.
