# SubsetDefectTransportKit

Transport complex product defects along paths and over the Boolean lattice. A change of local weights costs an explicit product, even for vanishing factors.

[Lean module](../../lean/GoldbachCircleToolkit/SubsetDefectTransportKit.lean) · [Worked example](../../lean/Examples/SubsetDefectTransportKitDemo.lean)

Use `SubsetDefect.inversion` to expand a complex set function H about
local factors f. The defect on S sums H(T) times the product of −f on
S ∖ T over all subsets T. Positions are distinct even if their values
coincide. `SubsetDefect.change_bound` replaces each coordinate bound ε
by ε + |f−g| when the reference changes from f to g.

For nonnegative coordinate prices x, `TransportCost.cost_le` bounds
the new weighted absolute defect sum by its old value times
∏(1 + x|f−g|). The complement version charges only unused coordinates.
`TransportCost.transport` retains the complex factors 1 + wf,
including their zeros. The demo eliminates every nonempty defect for a
conflict-free relation by applying `ConflictDefect.isolated_zero`.

Ordered paths have a different input. `PathDefect.telescope` uses the
actual suffix products, so it allows zero increments and repeated
values. With increments of norm at most one, the squared endpoint
error is at most path length times the sum of squared local errors.
`CycleLift.cycle_bound` measures holonomy error for a given system
of unit phases. Choosing consistent phases is a separate problem.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and example developed
for this project with OpenAI Codex (GPT-6.3 Astra). No mathematical
priority is claimed. No third-party proof code was copied or adapted.
The module imports only Mathlib and uses only the standard kernel axiom
allowance. No independent human verification is claimed.
