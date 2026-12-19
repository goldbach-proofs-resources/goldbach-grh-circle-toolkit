# PolynomialRootCoverKit

Original Lean formalization by catouse, contributed under Apache-2.0.

Let P be a nonconstant integer polynomial of degree d, and write a for
the absolute value of its leading coefficient. Let q be a positive
integer. Write ω(q) for its number of distinct prime factors. Let S
be any finite set of integers with q dividing P(x) for every x in S.

## Residue classes

For q = p^n, suppose p^n does not divide a p^(kd). Then
`prime_power_bound` shows that S meets at most d classes modulo
p^(k+1). Choose a root x and divide P(X) − P(x) by X − x. Outside
the class of x, the factor y − x can be replaced by p^k while
preserving divisibility by p^n. The remaining degree drops by one,
with the factor p^k absorbed into the weight. This gives an induction
without a simplicity assumption on the roots.

For general q, `root_cover` chooses one divisor M of q such that
q divides a M^d and at most R = d^ω(q) classes modulo M meet S.
At each prime power use the smallest exponent meeting the divisibility
condition. Combine coprime moduli by recording both residues.

## Interval bounds

Suppose S lies between L and L + W inclusive. The theorem
`interval_cover` gives at most (floor(W/M) + 1) R roots in the
interval. The theorem `interval_bound` eliminates M entirely.

```text
q max(|S| − R, 0)^d ≤ a (W R)^d.
```

When a W^d < q, `short_interval` gives |S| ≤ R, because W < M.

The [examples](../../lean/Examples/PolynomialRootCoverKitDemo.lean)
check the sharp local bound with two roots of X(X − 3) modulo 27
and a short-interval bound for monic quadratics modulo 36.

## Provenance and checks

This is an elementary proof by division by a monic linear polynomial
and induction. No external proof code was adapted. The module uses
only Mathlib. Generated with OpenAI GPT-6 in Codex 0.177.4. The
contributor authorized submission. Compilation and axiom checks are
automated on Lean 4.36.0. Only `propext`, `Classical.choice` and
`Quot.sound` are allowed. No manual proof review is claimed.
