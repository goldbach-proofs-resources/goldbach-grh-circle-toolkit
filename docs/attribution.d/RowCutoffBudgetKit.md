# RowCutoffBudgetKit

Original Lean formalization for @hongwei-2026, released under Apache-2.0.
Developed with AI assistance from OpenAI gpt-6.1-sol. No external proof code
was copied or adapted, and no human mathematical review is claimed.

## Scope

The [module](../../lean/GoldbachCircleToolkit/RowCutoffBudgetKit.lean) rounds
a real budget divided by its complete row-dependent cost to a natural cutoff.
It gives an exact integer budget criterion and a lower bound derived from an
explicit input ratio comparison. Its finite critical-power coverage theorem
retains the full loss factor in the permitted row range, including at an
equality of power exponents.

The mass transport theorem combines an input loss and a target loss by adding
their exponents in the cutoff. A finite weighted-sum version allows each row
to have its own cost and any nonnegative external weight. The input ratio and
mass estimates must be proved separately; this module supplies no signed
cancellation estimate.

The [examples](../../lean/Examples/RowCutoffBudgetKitDemo.lean) cover numeric
rounding, a symbolic square-root critical range with its loss factor retained,
and the normalization of an input moment estimate.

## Related tools

[RealGrowthBoundsKit](../../lean/GoldbachCircleToolkit/RealGrowthBoundsKit.lean)
provides logarithmic, power and exponential growth bounds. This module handles
the integer cutoff and finite budget calculations after such estimates, and
does not depend on that module.

## Validation

Pure Mathlib, Lean 4.36.0. The allowed axioms are propext, Classical.choice and
Quot.sound. Compilation, declaration-level axiom audits and repository checks
are recorded in the associated pull request.
