# ProjectionEntropyKit

Original Lean formalization by catouse, contributed under Apache-2.0.

Draw a point uniformly from a nonempty finite set X. Let u and g be
observations that together identify that point. For each subset Y
suppose that the number of distinct ordered pairs (u x,u y) with
x,y in Y and g x = g y is at most C times the product of the sizes of
the images fᵢ(Y), for k given observations fᵢ.

## Result

For any additional observation s, positive C and R, and positive integer
M with |X| < R^M, the theorem `collision_entropy` gives

```text
log |X| + H(s,u) − H(s,g) − H(s)
  ≤ ∑ᵢ (H(s,fᵢ) − H(s)) + log C + k (log R + 2 log M).
```

Here H is Shannon entropy with natural logarithms. The result also
includes the corresponding weighted sum of log fibre sizes before
normalizing, and a version with a user-specified partition.

## Argument

Work separately in each fibre of s. Divide points into boxes according
to geometric intervals for the k marginal multiplicities. The number
of boxes costs at most k log M in the conditional entropy. Inside one
box, each distinct pair pays for a sum of reciprocal u-multiplicities
of at most one, since the second point is determined by the first
point and the second observation u. Apply the assumed bound there.
Summing the estimates for the boxes costs another k log M. Use the
tangent bound for the logarithm to pass to the sum of logarithms.

The [example](../../lean/Examples/ProjectionEntropyKitDemo.lean) counts
ordered pairs with a common tag when the tag determines the endpoints
up to order. A single ordered pair can occur with many tags.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.177.4. The contributor authorized submission. Compilation and
axiom checks are automated on Lean 4.36.0. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
