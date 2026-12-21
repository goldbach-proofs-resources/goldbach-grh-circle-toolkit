# TripleCompressionKit

Attain a minimum between the clipped spectral peak and three times that peak for complex-linear families of rectangular maps.

[Lean module](../../lean/GoldbachCircleToolkit/TripleCompressionKit.lean) · [Worked example](../../lean/Examples/TripleCompressionKitDemo.lean)

All declarations are in `GoldbachCircleToolkit.TripleCompression`.

| Where to look | Definitions and entry points |
| --- | --- |
| [SingularComparisonKit](SingularComparisonKit.md) | `sqv`, `phi`, `mass`, `pot`, `hs2`, `proj`, `corner` |
| [ClippedPotentialKit](ClippedPotentialKit.md) | `pot_max`, `highTail`, `pot_of_products` |
| [SchurSupportKit](SchurSupportKit.md) | `residual`, `schur_support`, `residual_curve` |
| [ProjectionCostKit](ProjectionCostKit.md) | `peak`, `cost`, `orthSet`, `cost_min` |
| This module | `common_cut`, `compression_witness`, `triple_compression`, `triple_compression_hilbert` |

All projection conclusions and the minimum comparison use Mathlib's
`IsStarProjection` directly.

Start with `triple_compression A hz`. Here A maps V linearly over ℂ
into the linear maps E → F, and hz proves z > 0. All spaces are
finite-dimensional complex inner product spaces. Write

* s = sup over ‖x‖ ≤ 1 of ∑ᵢ min(σᵢ(Ax)²,z),
* C(L,R) = z(rank L + rank R) + sup over ‖y‖ ≤ 1 of ‖(I−L)A(y)(I−R)‖²_HS.

The theorem returns orthogonal projections L on F and R on E attaining
the minimum, together with s ≤ C(L,R) ≤ 3s and the comparison against
every other pair. `triple_compression_hilbert` also allows an infinite
dimensional Hilbert input if the family is continuous in operator norm.

For an explicit description use `common_cut`. Maximize the penalized
[potential](ClippedPotentialKit.md) once and select all squared
singular values at least z at that input. Ties are included. The
[Schur support](SchurSupportKit.md) touches at that point, so
[holomorphic contact](HolomorphicContactKit.md) bounds the compressed
direction for every y. The resulting equal-rank pair satisfies
rz ≤ s and ‖(I−L)A(y)(I−R)‖²_HS ≤ s‖y‖². This is
`compression_witness`. The [cost minimizer](ProjectionCostKit.md)
can be a different pair. No spectral gap, positive peak or
nonzero dimension is required. The argument gives existence without
an efficient algorithm or a claim of sharpness for the factor three.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and examples developed
with OpenAI Codex (GPT-6 family, including GPT-6.3 Astra). The argument
uses the singular-value minimax principle, Schur complements, a clipped spectral potential and the maximum modulus principle.
No mathematical priority is claimed. No third-party proof code was copied
or adapted. Dependencies are Mathlib and the toolkit's pure Mathlib modules.
No independent human verification is claimed.
