# CompleteHomogeneousBoundsKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Statement

Let L be a list of l entries in a linearly ordered commutative ring,
and h_n(L) the complete homogeneous symmetric polynomial of degree n
evaluated on the list. Entries may repeat and have either sign.
The recurrence defining `hom` is

    h_0(L) = 1,    h_{n+1}([]) = 0,
    h_{n+1}(a :: L) = h_{n+1}(L) + a h_n(a :: L).

For even n, `even_lower` proves nonnegativity and `even_bound` gives

    |x|^n ≤ 2^(l−1) h_n(L)   for every x in L.

In particular `even_pos` gives strict positivity if some entry is
nonzero. The loss depends only on the number of entries. For every n,
if |x| ≤ M throughout L and M ≥ 0, then `upper` gives

    |h_n(L)| ≤ (l M)^n.

## Proof

First prove invariance under permutations using adjacent swaps.
If all entries have the same sign, simultaneous negation reduces the
even-degree bound to a recurrence with nonnegative terms.

Otherwise choose two opposite-sign entries a,b with |b| ≤ |a|.
Let S,T be the results of deleting a,b respectively. By induction
both smaller lists have nonnegative even coefficients. The recurrence
gives h_n(L) = h_n(T) + b h_{n−1}(L). If the second term is negative,
a h_{n−1}(L) is nonnegative and dominates its magnitude. The recurrence
using S now bounds that magnitude by h_n(L). Thus h_n(T) ≤ 2 h_n(L).
The surviving entry a in T controls the deleted entry b. Repeating
the argument proves the claimed factor, with degree zero handled
separately.

The [examples](../../lean/Examples/CompleteHomogeneousBoundsKitDemo.lean)
give the four-variable factor and an entry bound from a sublevel set.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.178.0-alpha.5. The contributor authorized submission.
Compilation and axiom checks are automated on Lean 4.36.0. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
