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

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and example developed
with OpenAI Codex (GPT-6 family, including GPT-6.3 Astra). Mathematical
ingredients include LP weak duality, complementary slackness and lattice uncrossing.
The contribution is the stated interface and proof. No priority claim
for the underlying mathematics. No third-party proof code was copied or
adapted. Only Mathlib imports and the standard axiom allowance are used.
No independent human verification is claimed.
