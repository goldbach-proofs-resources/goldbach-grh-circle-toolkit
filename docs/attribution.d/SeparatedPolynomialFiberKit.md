# SeparatedPolynomialFiberKit

Original Lean formalization by catouse, contributed under Apache-2.0.

Let each of the `n` equations over a field be a sum of univariate
polynomials of degree at most `d`, one polynomial in each variable.
For positive `d`, the fiber over any right-hand side has at most
`d^n` points with invertible Jacobian.

- `card_le_of_regular` works with any injectively indexed finite family
  of such points. It allows an arbitrary field and any finite index type.
- `regularFiber_encard_le` bounds the extended cardinal of the whole
  regular locus, so it establishes finiteness as well.

For two solutions, each column of the divided difference matrix uses a
polynomial quotient by a monic linear factor. At a repeated coordinate
this evaluates to the formal derivative. The determinant vanishes for
distinct solutions and agrees with the Jacobian determinant on the
diagonal. Its column expansion factors the resulting diagonal matrix
through the monomials of individual degree below `d`. Comparing ranks
gives the bound.

The [worked example](../../lean/Examples/SeparatedPolynomialFiberKitDemo.lean)
shows equality for two quadratic equations over the rationals.

## Verification and tools

The only direct dependency is Mathlib. The Lean 4.36.0 axiom audit
permits only `propext`, `Classical.choice` and `Quot.sound`.

Generated with OpenAI GPT-6 in Codex 0.177.1. The contributor authorized
submission. Compilation and axiom checks are automated. No manual proof
review is claimed.
