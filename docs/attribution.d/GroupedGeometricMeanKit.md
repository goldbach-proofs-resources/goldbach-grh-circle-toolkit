# GroupedGeometricMeanKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Setting and conclusions

Give each x in a finite set X a real score g(x) and a label f(x).
Let nᵢ be the number of points with label i, and let rᵢ be the
exponential of the average score on this fibre. When g is the
logarithm of a positive function, rᵢ is its geometric mean.

For every nonempty union U of fibres, suppose the average score
on U is at most

    C + θ log |U| + log (|X| / |U|).

- For 0 < θ ≤ 1, `grouped_power` bounds the sum of nᵢ rᵢ over labels
  in a chosen union V by |X| exp(C) |V|^θ / θ. Only tests inside V
  are needed.
- For θ = 0 and X nonempty, `grouped_sum` bounds the total by
  |X| exp(C) (1 + log (|X| / k)) whenever nᵢ ≥ k > 0 on the occupied
  fibres.

The [examples](../../lean/Examples/GroupedGeometricMeanKitDemo.lean) give the
logarithmic bound and the square root case θ = 1/2.

## Proof

The label with the smallest rate in a union has log rate at most the
average score on the union. Write a for its mass and b for the other
mass. The lemma `weighted_power` sums its contribution by charging
the drop from (a + b)^θ to b^θ, using Bernoulli's inequality.
The lemma `weighted_sum` uses a logarithm until the last label.
These two lemmas allow positive real masses and signed rates.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.177.4. The contributor authorized submission. Compilation and
axiom checks are automated on Lean 4.36.0. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
