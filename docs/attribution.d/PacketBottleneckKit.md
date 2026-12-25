# PacketBottleneckKit

Certify a max-min allocation with disjunctive rows by a complete price tree, or detect a column violating the proposed prices.

[Lean module](../../lean/GoldbachCircleToolkit/PacketBottleneckKit.lean) · [Worked example](../../lean/Examples/PacketBottleneckKitDemo.lean)

Use `branch_optimal` when one nonnegative allocation must work for every
query, but each query may choose any permitted row. A `Certified` tree
branches on **all** rows of the chosen query. At a leaf its nonnegative
row weights must have mass at least one and the price inequalities must
cover every column. Lower bounds must come from an actual feasible
allocation. `violation` locates an underpriced column in the positive
support of any allocation beating a proposed bound.

The example computes two distinct optima after removing one allowed row.
`crossing_minimax` separately certifies a bottleneck in a bounded partial
order, given a projection inequality and a step attaining the state score.
The kit checks mathematical certificates. It makes no termination or
complexity claim about a search algorithm.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and example developed
with OpenAI Codex (GPT-6 family, including GPT-6.3 Astra). Mathematical
ingredients include finite LP pricing, disjunctive branching and a first-crossing argument.
The contribution is the stated interface and proof. No priority claim
for the underlying mathematics. No third-party proof code was copied or
adapted. Only Mathlib imports and the standard axiom allowance are used.
No independent human verification is claimed.
