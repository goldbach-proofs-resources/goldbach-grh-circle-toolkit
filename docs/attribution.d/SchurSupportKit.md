# SchurSupportKit

Construct a local lower support for a spectral potential using the determinant of a pivot and the entire Schur residual.

[Lean module](../../lean/GoldbachCircleToolkit/SchurSupportKit.lean) · [Worked example](../../lean/Examples/SchurSupportKitDemo.lean)

All declarations are in `GoldbachCircleToolkit.TripleCompression`.

The pivot uses `block` from [SingularComparisonKit](SingularComparisonKit.md).
The input of the logarithmic estimate is `residual`, defined here.
[TripleCompressionKit](TripleCompressionKit.md) proves equality at the chosen input.

Given orthonormal frames u,v of equal length r, write C for the
matrix with entries ⟨vᵢ,A uⱼ⟩. Keep the Schur residual S on the original
spaces, extending it by zero on the pivot directions. For det C ≠ 0,
`schur_prefix_product` controls |det C|² times any positive prefix
product of squared singular values of S by the corresponding prefix
of A, shifted by r.

When the largest squared singular value of S is below z,
`schur_support` bounds the potential below by
z log |det C|² + r(z − z log z) + ‖S‖²_HS.
For a complex line based at paired singular frames,
`residual_curve` separates the constant term, the compressed direction
and a quadratic analytic correction. `residual_sqv_eventually` keeps
the strict inequality in a neighborhood of the origin.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and examples developed
with OpenAI Codex (GPT-6 family, including GPT-6.3 Astra). The argument
uses Schur complements, determinant identities and holomorphic inversion.
No mathematical priority is claimed. No third-party proof code was copied
or adapted. Dependencies are Mathlib and the toolkit's pure Mathlib modules.
No independent human verification is claimed.
