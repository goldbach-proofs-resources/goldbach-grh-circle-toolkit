# GreedyPriorityKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Statement

Consider a finite bipartite multigraph with a key and a site at the
ends of each edge. Each edge e has its own value v(e) between 0 and 1.
Each site i has a real threshold q(i).

The theorem `build` selects a set R of edges with these properties.

- Each key appears at most once in R.
- The selected weight at i is at most max(0, q(i) + 1).
- If no selected edge at the key of e has weight at least v(e), the
  selected edges at the site of e with weights at least v(e) have
  total weight strictly greater than the threshold there.

The third property holds for all e with the same R. The resulting
witnesses have distinct keys other than the key of e. The statement
permits empty edge sets, ties, zero weights and negative thresholds.

## Construction

Choose a heaviest edge whose site still has a nonnegative threshold.
Remove its key and all incident edges. Subtract the chosen weight
from the threshold at the chosen site. Finite induction terminates
because the edge set strictly shrinks. The last edge assigned to a
site can overshoot its threshold by at most one.

When a remaining edge is missed at its key, the induction hypothesis
at its site gives the required tail sum with the adjusted threshold.
If the chosen edge was at this site, it has at least the weight of
the missed edge. Inserting it therefore restores the original bound.

## Using the result

For each key, `price` is the selected edge weight or zero. For
nonnegative thresholds, `Plan.spend` bounds the sum of prices by
the sum of q(i) + 1 over sites. `Plan.visible` applies the tail
estimate to every edge above its key price. `Plan.away` gives
the key exclusion property.

The [examples](../../lean/Examples/GreedyPriorityKitDemo.lean)
specialize to unit site capacities and compare the selected weight
to any ordinary matching. With nonnegative thresholds, a matching
has at most twice the weight of R. The proof charges each matching
edge to the selected weight at its key or at its site.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.178.0-alpha.5. The contributor authorized submission.
Compilation and axiom checks are automated on Lean 4.36.0. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
