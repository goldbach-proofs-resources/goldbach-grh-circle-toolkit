# AssignmentRectangleKit

The theorem rectangle turns a lower bound on every permutation cost in a bounded square array into a rectangle above a strict threshold.

[Lean module](../../lean/GoldbachCircleToolkit/AssignmentRectangleKit.lean) · [Worked example](../../lean/Examples/AssignmentRectangleKitDemo.lean)

For an n by n real array bounded above by U, suppose every assignment
costs at least T and T > nτ. The output sets A and B have all entries
strictly above τ. They satisfy |A| + |B| > n and

$$ (|A|+|B|-n)(U-τ) ≥ T-nτ. $$

Take a set of rows maximizing the Hall deficiency of the edges of cost at
most τ. Extra labels permit matching all rows. Complete the matching on
the real columns to a permutation and charge U on omitted rows. This also
handles negative thresholds and needs no lower bound on entries.

[HallDeficiencyKit](../../lean/GoldbachCircleToolkit/HallDeficiencyKit.lean)
computes how many omissions are unavoidable in general lists. This module
uses an independent private matching step to produce a real cost certificate
and a strict rectangular obstruction. The demo extracts a rectangle with
prescribed excess side length. A single expensive assignment is insufficient.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and worked example developed
with OpenAI Codex (GPT-6.3 Astra). No third-party proof code was copied or
adapted. The module imports only Mathlib. No mathematical priority or
independent human verification is claimed.
