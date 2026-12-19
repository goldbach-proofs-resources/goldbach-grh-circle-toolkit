# SubsetDensityKit

Original Lean formalization by catouse, contributed under Apache-2.0.

On the subsets of a finite set B, suppose size f is nonnegative and
subadditive, and mass μ is nonnegative and superadditive, for disjoint
unions. Assume μ(B) > 0 and that f vanishes on sets of zero mass.

## Result

Fix 0 < θ ≤ 1. Choose a positive mass set W maximizing f(W) / μ(W)^θ.
The same W satisfies θ f(W) μ(X) ≤ f(X) μ(W) for all X ⊆ W.
If just one X of positive mass has μ(W) ≤ D μ(X) and
f(X) ≤ G μ(X)^θ, then θ f(A) ≤ G D^(1−θ) μ(A)^θ for every A ⊆ B.

The reciprocal integer case bounds the ratio of f(A)^n to μ(A)
directly. All the final inequalities in this case use natural powers.

## Argument

Apply subadditivity to W split into X and its complement in W.
Use maximality to bound the complement, then apply the two-variable
weighted arithmetic-geometric mean inequality to its fraction of
the mass. This gives a lower bound on f(X). Compare with the test
at X and apply maximality once more.

The [example](../../lean/Examples/SubsetDensityKitDemo.lean) uses
norms of finite vector sums. A bound for the squared norm per point
on any half of the chosen set gives the same bound with a factor of
eight for every subset of the original set.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.177.4. The contributor authorized submission. Compilation and
axiom checks are automated on Lean 4.36.0. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
