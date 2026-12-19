# IncidencePrefixKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Statement

Let f(i) be finite sets indexed by a finite set I. Every item lies
in at most d sets, with d positive. Each set comes with its own score
function u(i,x). The theorem `distribute` produces pairwise disjoint
subsets S(i) of f(i). For every i and every real t, if n items of f(i)
have score at least t, at least floor(n / d) of those items lie in S(i).
See `Shares.tails`. The scores may vary between sets, even on common
items, and ties require no genericity assumptions.

The same sets give the inequality

    sum over f(i) of w(x) ≤ d * sum over S(i) of w(x) + (d - 1) * C

for any nonnegative weights bounded by C that respect the ordering
of u(i,x). The bound and the reweighting may be chosen after the
allocation, independently at each vertex. See `balanced` and
`Shares.weight`. The error is attained when d vertices all see
the same d - 1 items of weight C, since one vertex must get none.

## Proof

At each vertex take blocks of d highest remaining scores until
fewer than d items remain. In any family of such blocks there are
d incidences per block and at most d per item. Hall's theorem gives
distinct representatives of all the blocks across all vertices.

For the weight estimate, let x be a representative of the first
block. Its other d - 1 items have weight at most C. The rest of the
blocks and the final incomplete block have weights bounded by w(x)
per item. Induction on this remainder yields the displayed inequality.
Taking the indicator of a score threshold gives the counting version.

The [examples](../../lean/Examples/IncidencePrefixKitDemo.lean)
apply the result to every truncation level and to choosing distinct
representatives above independently specified thresholds.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.178.0-alpha.5. The contributor authorized submission.
Compilation and axiom checks are automated on Lean 4.36.0. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
