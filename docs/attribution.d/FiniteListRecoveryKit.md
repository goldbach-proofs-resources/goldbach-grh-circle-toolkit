# FiniteListRecoveryKit

Original Lean formalization by catouse, contributed under Apache-2.0.

Each position i has its own alphabet and a finite list of accepted
symbols of size ℓᵢ. Let s(x) be the number of lists hit by a word x.
Write n for the number of words and m for the number of positions.

## Bounds by restricting words

Assume distinct words agree at fewer than d positions. On each set D
of d positions, all restrictions of the words are different. Count
pairs consisting of a word and d of its accepted positions in two ways.
The theorem `incidence_bound` gives

```text
∑ₓ binom(s(x), d) ≤ ∑_{|D| = d} ∏_{i ∈ D} ℓᵢ.
```

If all scores are at least k and all lists have size at most ℓ,
`uniform_bound` gives n binom(k, d) ≤ binom(m, d) ℓᵈ.

## Bound by counting intersections

Suppose every score is at least k and two different words agree on
at most a positions. Set L = ∑ᵢ ℓᵢ. Then `pair_bound` gives

```text
n k² ≤ L (k + (n − 1) a).
```

Keep exactly k accepted positions in each word. Tag every accepted
symbol by its position. The tagged sets have pairwise intersection
size at most a. Apply `intersection_bound`, a standalone application
of Cauchy–Schwarz to the multiplicities of elements in a finite set
system. All arithmetic uses natural numbers.

The [examples](../../lean/Examples/FiniteListRecoveryKitDemo.lean)
show how six tests with different alphabets bound the number of words,
and check equality in the pair bound for three binary unit vectors.

## Provenance and checks

These are elementary counting arguments. No external proof code was
adapted. The module uses only Mathlib. Generated with OpenAI GPT-6 in
Codex 0.177.4. The contributor authorized submission. Compilation
and axiom checks are automated on Lean 4.36.0. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed. No manual proof
review is claimed.
