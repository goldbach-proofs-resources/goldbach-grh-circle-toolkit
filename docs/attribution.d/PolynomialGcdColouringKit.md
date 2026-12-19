# PolynomialGcdColouringKit

Original Lean formalization by catouse, contributed under Apache-2.0.

Assign to every natural number x a polynomial F x with integer coefficients
and degree at most d. For any positive modulus q, `colouring` gives one
finite colouring of the natural numbers such that equally coloured x and y
satisfy

    gcd(q, F x (y)) ∣ gcd(q, F x (x)).

In particular, a value on the diagonal coprime to q remains coprime to q
at every argument of the same colour. No relation among the polynomials
at different points is assumed.

## Construction

Fix a prime power pᵃ dividing q and an anchor x. Take the smallest n ≤ a
for which pⁿ does not divide F x (x), if there is one. It suffices to
exclude all roots y modulo pⁿ. Pick such a root. At the first digit k
where y differs from x in base p, record a test that separates the two
digits. This excludes the entire class of y modulo p^(k+1).

For the other roots z, divide F x (X) − F x (y) by X − y. The quotient
vanishes at z modulo p^(n−k), but fails to vanish at x. The degree has
decreased by one, so at most d tests suffice. Each digit can be encoded
by L coordinates in an alphabet of size R p with p ≤ (R p)^L. Each test
stores k, the index of a separating coordinate and its value at x.
`uniform_bound` chooses these alphabets and gives an explicit tradeoff
between L and the number of colours.

The [examples](../../lean/Examples/PolynomialGcdColouringKitDemo.lean)
treat a high binary digit at modulus 8 and an arbitrary excluded shift
at each x modulo 67 using at most 13 colours.

## Provenance and checks

No external proof code was adapted. The module uses only Mathlib.
Generated with OpenAI GPT-6 in Codex 0.177.4. The contributor authorized
submission. Compilation and axiom checks are automated on Lean 4.36.0.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
