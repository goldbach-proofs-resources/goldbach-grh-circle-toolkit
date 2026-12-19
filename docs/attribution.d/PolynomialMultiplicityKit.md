# PolynomialMultiplicityKit

Bound binomial moments of polynomial vanishing orders on arbitrary weighted finite samples over any field.

[Lean module](../../lean/GoldbachCircleToolkit/PolynomialMultiplicityKit.lean) · [Worked examples](../../lean/Examples/PolynomialMultiplicityKitDemo.lean)

Use `PolyHits.weightedMoment_le` for a nonzero polynomial in variables
indexed by `Fin n`. The vanishing order is the minimum total degree in the
translated polynomial, valid in positive characteristic. The leading
exponents use coordinate zero first. Each profile contributes a product
of binomial coefficients times one maximum-weight projection mass.
Erasing a coordinate once suffices even when many copies of it are hit.
See the [formula and proof outline](MultiplicityProjectionKit.md).

`weightedTail_le` divides by the binomial coefficient at any chosen order
up to the threshold. Unit weights and translated monomials attain the
moment inequality on grids containing the center, and more generally on
samples closed under coordinate resets to that center. Equality of
moments need not imply equality of a tail estimate.

The classical leading-coefficient and multiplicity ideas are related to
[Geil and Thomsen](https://arxiv.org/abs/0912.1436) and
[Hasse derivative grid bounds](https://arxiv.org/abs/1707.01354).
The coordinate projection approach was inspired by catouse's
[PolynomialCoordinateListKit](../../lean/GoldbachCircleToolkit/PolynomialCoordinateListKit.lean)
(Apache-2.0). No source was copied from that module.

## Attribution

ZanyDReam, Apache-2.0. OpenAI Codex (GPT-6 family) assisted with
implementation, examples and verification. The code uses Mathlib and the
toolkit imports in the catalog. No external PaperLib source was imported or
copied. No claim of mathematical priority or independent human review.
