# WeightedHallRoundingKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Indivisible items

An item z can be given to one vertex in f(z), or left unused. Its
weight v(z) is the same for all possible recipients. Write N(J) for
the items incident to at least one member of J. Vertex i has demand
w(i) and tolerance δ(i). Every incident item must have v(z) ≤ δ(i).

For every nonempty J assume

    ∑_{i∈J} w(i) < ∑_{z∈N(J)} v(z) + min_{i∈J} δ(i).

Then `rounding` gives pairwise disjoint sets of eligible items g(i)
with ∑_{z∈g(i)} v(z) > w(i) − δ(i) for each i. The strict group
condition permits positive deficits. The theorem uses real weights
and tolerances of either sign. In the usual nonnegative case one
can use the largest incident weight as tolerance whenever it is
positive. For the ordinary weak Hall inequalities, `weighted_hall`
uses positive tolerances. The unit item theorem `unit_hall` recovers
integer demands exactly as lower bounds.

The proof splits at a nonempty proper set whose demand reaches or
exceeds its neighborhood weight. Its complement can discard that
whole neighborhood. In the absence of such a set, choose a vertex
of least tolerance. Remove it if isolated. Otherwise give it one
neighboring item, removing that item and subtracting its weight from
the demand. Groups omitting this vertex had strict spare capacity,
so their allowed deficit covers the loss of that item.

## Several capped rows

Let v(a,z) ≥ 0 be a matrix and let 0 ≤ R(a) ≤ ∑_z v(a,z). The
hypothesis of `Capped.Covered.allocate` is

    ∑_{i∈J} w(i) ≤ ∑_a min(R(a), ∑_{z∈N(J)} v(a,z)).

It produces a single matrix 0 ≤ x ≤ v with every row sum exactly R(a)
such that the column sums still meet all weak Hall inequalities.
For `Capped.Covered.rounding` each tolerance must be positive and
dominate the original sum of each eligible column. The resulting
allocation assigns an entire column at once.

Process one row at a time. Keep all the other rows as submodular
terms and subtract the modular demand function. Lower each entry of
the chosen row until it reaches zero or a constraint becomes tight.
Tight sets persist under subsequent feasible decreases and are
closed under union. Thus all positive entries in the reduced row are
covered by one tight set. Its original capped constraint bounds
the reduced row sum by R(a). Interpolating toward the initial row
now gives the required exact sum.

The [examples](../../lean/Examples/WeightedHallRoundingKitDemo.lean)
give nonempty disjoint choices and a factor-two sufficient condition
with different local tolerances.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.178.0-alpha.5. The contributor authorized submission.
Compilation and axiom checks are automated on Lean 4.36.0. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
