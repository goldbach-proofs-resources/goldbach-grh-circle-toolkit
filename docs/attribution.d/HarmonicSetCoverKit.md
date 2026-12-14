# HarmonicSetCoverKit

Original Lean formalization by catouse, contributed under Apache-2.0.

For a finite set U and a finite family of candidate sets Sᵢ, give each set
a nonnegative real price pᵢ. A fractional cover assigns nonnegative
weights qᵢ so that the weights through each point of U sum to at least one.

## Result

There is one subcover J such that, for every fractional cover q,

```text
∑_{i ∈ J} pᵢ ≤ ∑_i qᵢ pᵢ H(|Sᵢ ∩ U|).
```

Here H is the harmonic number with H(0) = 0. The statement permits
unequal prices, zero prices, repeated sets and candidates meeting no
required point. The rank bound follows by replacing each harmonic
number with H(r) for a common upper bound r on the intersection sizes.

## Proof

Choose a candidate minimizing price per newly covered point. Charge
that rate to each new point and recurse on the uncovered set. The
charges sum to the actual price. When a competing set drops from n
uncovered points to m, its new charges total at most (n − m)/n times
its price. Use the harmonic increment from the previous
[HarmonicDeletionKit](../../lean/GoldbachCircleToolkit/HarmonicDeletionKit.lean)
and telescope. Summing the charge inequalities against any fractional
cover gives the advertised estimate.

The [examples](../../lean/Examples/HarmonicSetCoverKitDemo.lean)
include a triangle and an exact rounding statement at rank one.

## Provenance and checks

The argument is the greedy weighted set cover proof with point charges.
No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.177.4. The contributor authorized submission. Compilation and
axiom checks are automated on Lean 4.36.0. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
