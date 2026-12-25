# CommonImageObstructionKit

Realize simultaneous restriction ranks as exact minimal codimensions of common zero spaces for a family of rank-one bilinear forms.

[Lean module](../../lean/GoldbachCircleToolkit/CommonImageObstructionKit.lean) · [Worked example](../../lean/Examples/CommonImageObstructionKitDemo.lean)

Given spaces $X_j$ of functionals on $U$, evaluation on each $X_j$
goes to its own output coordinate. Form rank-one rows by pairing each
output with the members of a spanning set. For **every** test subspace
$R$ of $U$, `least_codim_restrictions` proves that the least codimension
of a subspace on which all these rows vanish bilinearly is
$\sum_j \dim(X_j|_R)$. The same family on the full input attains
$\sum_j\dim X_j$ by `least_codim_top`. All characteristics are allowed.

The rows share one zero space at each test. The example repeats one
block and checks that the local costs double. This is an existence
construction for an obstruction family. It does not give a lower
bound for arbitrary prescribed rows.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and example developed
with OpenAI Codex (GPT-6 family, including GPT-6.3 Astra). Mathematical
ingredients include annihilator duality, independent direct sums and evaluation maps.
The contribution is the stated interface and proof. No priority claim
for the underlying mathematics. No third-party proof code was copied or
adapted. Only Mathlib imports and the standard axiom allowance are used.
No independent human verification is claimed.
