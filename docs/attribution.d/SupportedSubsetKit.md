# SupportedSubsetKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Statement

On subsets W of a finite set A, consider nonnegative monotone
functions xᵢ(W) in finitely many groups. Within each group take a
weighted sum of (xᵢ(W) − aᵢ)₊. Deduct a monotone fee and take the
positive part again. Let G(W) be the sum over all groups. Weights
and inner thresholds are nonnegative. Let H be the sum of the
weights times the inner thresholds over the indexed rows.

For any nonnegative price function p on subsets of A one can select
W ⊆ A with

    G(A) − p(A) ≤ G(W) − p(W) + √(2 p(A) H).

For every proper subset B of W, count only groups strictly above
their fee at W. Within these groups multiply the drop xᵢ(W) − xᵢ(B)
by the original weight and by (xᵢ(W) − aᵢ)₊ / xᵢ(W), taking zero
when xᵢ(W) = 0. The total strictly exceeds p(W) − p(B).

## Proof

For r > 0 approximate v = (x − a)₊ from below by the maximum of
s v − a s²/(2r) over 0 ≤ s ≤ 1. The maximizing s is at most
(1+r) v/x when x > 0. The approximation loses at most a/(2r).
A minimum-cardinality maximizer of regularized gain minus (1+r)
times price passes the strict test for every proper restriction.
Maximizing the original net value among passing sets gives all
error bounds simultaneously, so the parameter can be optimized
including the zero cases.

The [example](../../lean/Examples/SupportedSubsetKitDemo.lean) takes
intersection sizes with a set family and a uniform price per point.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.177.4. The contributor authorized submission. Compilation and
axiom checks are automated on Lean 4.36.0. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
