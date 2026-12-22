# SparseRankWitnessKit

Detect rank above d in an unchanged partial sum of at most d+1 maps. Recover dimension-free rank bounds from local compressions.

[Lean module](../../lean/GoldbachCircleToolkit/SparseRankWitnessKit.lean) · [Worked example](../../lean/Examples/SparseRankWitnessKitDemo.lean)

For linear maps $A_j$ over any field with finite-dimensional source,
`small_rank_witness` proves that if $\operatorname{rank}(\sum_j A_j)>d$,
then some set of at most $d+1$ labels already has a sum of rank above
$d$. Keep all coefficients, including their signs. The Lean example
`Demo.coordinate_sharp` uses the $d+1$ coordinate projections over any
field. The full sum is the identity, and omitting a label kills the
corresponding output coordinate. Thus the support bound is sharp.

The proof groups the expansion of a multilinear observation by its exact
label support. Induction on subsets keeps cancellations inside each group
and works in small characteristic. `rank_le_of_compressions` permits
different input and output spaces in each window. For bilinear forms,
`rank_le_of_local_vanishing` needs a cover of all supports of size at most
$2k+1$ and a common zero space of codimension at most $k$ inside each
window. It bounds the **rank of the sum** by $2k$. This conclusion alone
does not construct a common zero space for all the individual summands.

`Demo.leave_one_out` omits one label per window. The integer degree lemmas give a
separate coefficient version, with local coefficient vanishing as input.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and example developed
with OpenAI Codex (GPT-6 family, including GPT-6.3 Astra). Mathematical
ingredients include multilinearity of determinants, grouping by exact support and rank-nullity.
The contribution is the stated interface and proof. No priority claim
for the underlying mathematics. No third-party proof code was copied or
adapted. `rank_le_of_compressions` uses `RankDefectRecovery.restricted_rank`
from [RankDefectRecoveryKit](RankDefectRecoveryKit.md). The remaining
imports are from Mathlib. Only standard axioms are used.
No independent human verification is claimed.
