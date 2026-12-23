# ModularRootSpacingKit

Original Lean formalization by catouse, contributed under Apache-2.0.

Fix an integer polynomial of degree d and a positive modulus m. Subtract
the value at one root and divide out its linear factor via
`PolynomialProgressionPreimage.reduce_degree`. Distribute the
modulus between that factor and the quotient by a divisor choice, and
use induction on the degree. This gives a cover by at most the d-th
power of the divisor count. Within each class the leading coefficient
times the d-th power of every pairwise difference is divisible by m.

`extract` keeps the indices, so repeated values count separately. The
examples use it to find a pair of distinct roots of a monic polynomial
and a large class of indexed roots of a quadratic congruence.

For counting distinct integer roots in an interval of width W, use
[`PolynomialRootCoverKit`](../../lean/GoldbachCircleToolkit/PolynomialRootCoverKit.lean)
(#679). When `d > 0` and `|lc| W^d < m`, its
`PolynomialRootCover.short_interval` gives the sharper bound
`d^ω(m) ≤ τ(m)^d`, where ω counts distinct prime factors and τ counts
positive divisors.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.179.0-alpha.5.1 and revised with the same model in
Codex 0.180.0-alpha.5. The contributor authorized submission.
Compilation and axiom checks are automated on Lean 4.36.0. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
