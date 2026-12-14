# JointProjectionEntropyKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Statement

Let X be a nonempty finite set with its uniform probability measure.
Let u and g be arbitrary observations. Fix k observations fᵢ and
nonnegative real weights wᵢ. For every nonempty Y ⊆ X suppose

```text
log |{(u x,u y) : x,y ∈ Y and g x = g y}| ≤ C₀ + ∑ᵢ wᵢ log |fᵢ(Y)|.
```

For any additional observation s and |X| < R^M with R positive and
M a positive integer, `LogPairs.entropy_bound` gives

```text
H(g,u | s) + H(u | s) − H(g | s)
  ≤ ∑ᵢ wᵢ H(fᵢ | s) + C₀ + 2 k log M + (∑ᵢ wᵢ) log R.
```

For the unit weight version, assume for every subset Y of X
that the number of distinct ordered pairs (u x,u y) with x,y in Y
and g x = g y is at most C times the product of the sizes of the
images fᵢ(Y), for k given observations fᵢ. For any further observation
s, positive C and R, and positive integer M such that |X| < R^M,
`joint_collision_entropy` gives

```text
H(g,u | s) + H(u | s) − H(g | s)
  ≤ ∑ᵢ H(fᵢ | s) + log C + k (log R + 2 log M).
```

All logarithms are natural. With injective (g,u) on X this agrees
with `collision_entropy` from ProjectionEntropyKit in its mathematical
content. For general observations the first term retains the entropy
of the observed pair.

## Proof

In each fibre of g count the distinct values of u. The logarithm of
that number bounds the entropy of u in this fibre. For each fixed u
value, the average of the counts over the points with this value is
at most the number of its distinct partners. Summing over u values
gives `width_ratio`. Apply it within the boxes of marginal frequencies
from ProjectionEntropyKit and condition on s.

The [example](../../lean/Examples/JointProjectionEntropyKitDemo.lean)
uses ordered pairs of summands in an abelian group. A tag determines
their sum. Given two pairs with the same tag, three of the summands
determine the fourth, even when all the observations repeat.
The example `balanced_sum` averages two choices for the third
summand. Each of the two coordinates then has weight 3/2. This
lowers the error term from 6 log M to 4 log M in the part that
depends on the number of coordinates.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.177.4. The contributor authorized submission. Compilation and
axiom checks are automated on Lean 4.36.0. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
