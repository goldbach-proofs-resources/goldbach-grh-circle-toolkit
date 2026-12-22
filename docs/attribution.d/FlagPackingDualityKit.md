# FlagPackingDualityKit

Uncross a finite multiset into a flag preserving total rank while weakly decreasing all submodular loads. Certify optimality by a matching cover.

[Lean module](../../lean/GoldbachCircleToolkit/FlagPackingDualityKit.lean) · [Worked example](../../lean/Examples/FlagPackingDualityKitDemo.lean)

`exists_flag` accepts a natural-valued strictly increasing modular rank
on a lattice and submodular loads. A finite multiset can be replaced by
a chain with multiplicities, preserving its cardinality and total rank
without increasing **any** load. The integer square potential is bounded
even on an infinite lattice.

For finitely many real-valued loads, `exists_optimal_flag` takes a feasible
integer packing and a feasible nonnegative cover of the same value.
It produces a maximizing chain, saturation of positive prices and
tightness at every member, and proves that every other feasible cover
costs at least this much. Existence of a matching pair is not assumed
automatically for arbitrary integer budgets. The example instantiates
all lattice and submodularity hypotheses for image dimensions.

The finite corollary `tight` applies
`LinearProgramPackingDuality.lp_weak_duality_eq_iff_complementary_slackness`
from [LinearProgramPackingDualityKit](LinearProgramPackingDualityKit.md)
to the two full index sets with matrix $A_{hi}=r_{ih}$. A positive
coefficient forces the corresponding slack to vanish. For general LP
duality use that module directly.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and example developed
with OpenAI Codex (GPT-6 family, including GPT-6.3 Astra). Mathematical
ingredients include LP weak duality, complementary slackness and lattice uncrossing.
The contribution is the stated interface and proof. No priority claim
for the underlying mathematics. No third-party proof code was copied or
adapted. The module imports the existing Mathlib-based
`LinearProgramPackingDualityKit` and uses only standard axioms.
No independent human verification is claimed.
