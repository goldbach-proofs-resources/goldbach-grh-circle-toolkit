# ClippedPotentialKit

Maximize a penalized spectral potential and translate shifted product inequalities into a logarithmic lower bound.

[Lean module](../../lean/GoldbachCircleToolkit/ClippedPotentialKit.lean) · [Worked example](../../lean/Examples/ClippedPotentialKitDemo.lean)

All declarations are in `GoldbachCircleToolkit.TripleCompression`.

Use [SingularComparisonKit](SingularComparisonKit.md) for the definitions
of `phi`, `mass` and `pot`, and [TripleCompressionKit](TripleCompressionKit.md)
for their application to a simultaneous cut.

For z > 0, use the potential with scalar value x up to z and
z + z log(x/z) above z. Its radial growth is controlled by the sum
of min(x,z) over squared singular values. Given a bound s for this sum
on the unit ball, `pot_max` attains the global maximum of the potential
minus s times the squared input norm at a point of that ball.

`pot_of_products` is a finite log-majorization argument. It only needs
positive prefixes of the second sequence, including the empty prefix.
It does not require a logarithm of a zero singular value. `highTail`
computes the exact squared energy left after deleting the high frame
and proves a strict bound on the next squared singular value.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and examples developed
with OpenAI Codex (GPT-6 family, including GPT-6.3 Astra). The argument
uses logarithmic tangent bounds, finite summation and compactness.
No mathematical priority is claimed. No third-party proof code was copied
or adapted. Dependencies are Mathlib and the toolkit's pure Mathlib modules.
No independent human verification is claimed.
