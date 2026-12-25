# SubspaceSlopeFlagKit

Find least and greatest maximizers of a dimension reward minus weighted image ranks, simultaneously at all real slopes.

[Lean module](../../lean/GoldbachCircleToolkit/SubspaceSlopeFlagKit.lean) · [Worked example](../../lean/Examples/SubspaceSlopeFlagKitDemo.lean)

For a finite family of linear maps with common domain and codomain over
a division ring, consider a subspace interval $U\le X\le B$. Only the
domain must have finite dimension. The objective at slope $t$ is
$t\dim X-\sum_i w_i\dim(A_i X)$. Finiteness of the profiles gives
attainment for arbitrary real weights. With nonnegative weights,
`exists_flags` produces least and greatest optimizers $L(t),H(t)$
simultaneously, with $H(t)\le L(s)$ for $t<s$. No inclusion between
arbitrary optimizers at a tie is required. `quotient_cost` allows an
interval to be treated using the induced maps modulo the lower endpoint.

The example bounds the dimension of an optimizer preceding a strict tie.
The result gives existence and order, without assuming enumeration of
subspaces or a finite base field.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and example developed
with OpenAI Codex (GPT-6 family, including GPT-6.3 Astra). Mathematical
ingredients include rank submodularity and parametric optimization on a lattice.
The contribution is the stated interface and proof. No priority claim
for the underlying mathematics. No third-party proof code was copied or
adapted. Only Mathlib imports and the standard axiom allowance are used.
No independent human verification is claimed.
