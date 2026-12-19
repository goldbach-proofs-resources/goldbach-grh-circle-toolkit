# OrderedGraphCrossingKit

Original Lean formalization by catouse, contributed under Apache-2.0.

A finite simple graph has ordered vertices V and edges E directed
from smaller to larger endpoints. Each edge e has an integer height
at each position. Its height vanishes at its endpoints and is nonzero
at every vertex strictly inside its interval. A crossing is an ordered
pair (e, f) with two positions x < y in the common interval at which
e lies strictly below f and then strictly above f. Positions may
belong to the ambient order without belonging to V.

## Comparison and sampling

For the noncrossing bound, group edges by initial vertex. Use two bits
per vertex at or after the start to record positive, negative or zero
height. Two different edges in a group have a first differing bit by
the time one of them ends. In the absence of a crossing, every pair
that first differs there has the same start and the same prefix.
Counting branches of these binary trees gives |E| ≤ 3 |V|.

Let X count ordered crossing pairs and A count the ones with a
shared endpoint. Each pair contributing to A also contributes to X.
For every positive integer k, `crossing_bound` gives

```text
k² |E| ≤ 3 k³ |V| + X + (k − 1) A.
```

On an induced subgraph, deleting at most one edge per crossing pair
leaves a noncrossing graph. Sum that estimate over all vertex subsets,
using weight (k − 1) per omitted vertex. An edge needs two surviving
vertices. Crossing pairs need either three or four, which accounts for
the additional term.

The [examples](../../lean/Examples/OrderedGraphCrossingKitDemo.lean)
give a concrete crossing and choose k from the edge density. When
|E| ≥ 6 |V| and |V| > 0 the resulting bound is

```text
|E|³ ≤ 288 |V|² X + 48 |E| |V| A.
```

## Provenance and checks

This proof adapts the classical vertex-sampling argument to the
specified comparison model. The noncrossing estimate uses a finite
first-disagreement count. No external proof code was adapted. The
module uses only Mathlib. Generated with OpenAI GPT-6 in Codex
0.177.4. The contributor authorized submission. Compilation and
axiom checks are automated on Lean 4.36.0. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed. No manual proof
review is claimed.
