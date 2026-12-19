# ModularImageKit

Original Lean formalization by catouse, contributed under Apache-2.0.

The main statement takes a family of nonzero univariate integer
polynomials, one for each input, and any multivariate integer polynomial.
For all moduli and all simultaneous roots, the resulting output is a
root of a single nonzero univariate polynomial modulo the same modulus.

The proof uses a direct product of residue rings. A root multiplied by
the leading coefficient is integral. The elements admitting such a
nonzero integer scaling are closed under addition and multiplication.
Composition clears the scaling in a monic integral equation. Taking
all moduli and solutions as the index gives the uniform conclusion.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.179.0-alpha.5.1. The contributor authorized submission.
Compilation and axiom checks are automated on Lean 4.36.0. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
