# ModularRootSpacingKit

Original Lean formalization by catouse, contributed under Apache-2.0.

Fix an integer polynomial of degree d and a positive modulus m. Subtract
the value at one root and divide out its linear factor via
`PolynomialProgressionPreimage.reduce_degree`. Distribute the
modulus between that factor and the quotient by a divisor choice, and
use induction on the degree. This gives a cover by at most the d-th
power of the divisor count. Within each class the leading coefficient
times the d-th power of every pairwise difference is divisible by m.

For distinct integers in an interval of diameter N this also bounds the
number of roots when m exceeds the absolute leading coefficient times
N to the power d. The examples specialize to a monic polynomial and to
a quadratic congruence with repeated indexed inputs.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.179.0-alpha.5.1. The contributor authorized submission.
Compilation and axiom checks are automated on Lean 4.36.0. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
