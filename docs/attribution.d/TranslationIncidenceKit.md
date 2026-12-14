# TranslationIncidenceKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Statement

Let g, f, v be maps from finite sets D, A, H into an abelian group.
Every map can have repeated values. For k ≥ 1, let

- J count triples with g(d) = f(a) + v(h),
- C count ordered pairs (d,e) in D whose image difference is a
  difference of two sums of k labels from f(A),
- Eₖ(A,f) count ordered pairs of k-tuples in A giving equal sums
  under f.

The theorem `labelled` gives

```text
J^(2k) ≤ E₁(H,v)^k · E₁(D,g)^(k−1) · C · Eₖ(A,f).
```

For D and H subsets of the group, suppose each a in A has at least
j choices of h with h + f(a) in D. If each d in D has at most L
partners e as above, `population` yields

```text
(|A|j)^(2k) ≤ (|D||H|)^k · L · Eₖ(A,f).
```

## Proof

Count collisions of g(d) minus an n-term sum of f values. These
counts form a log-convex sequence in n. To see this, move one term
across the equality, use Cauchy–Schwarz, and exchange the last two
coordinates on opposite sides. Interpolate at n = 1 between n = 0
and n = k. At n = k, split by (d,e) and bound each nonempty fibre
by Eₖ(A,f) using Cauchy–Schwarz again.

The [example](../../lean/Examples/TranslationIncidenceKitDemo.lean)
takes all translations in a single coset of a kernel. Then every
pair counted by C lies in a common fibre of the homomorphism. One
may use the size of the largest such fibre on D for L.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.177.4. The contributor authorized submission. Compilation and
axiom checks are automated on Lean 4.36.0. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
