# TwoSidedSpectralCoverKit

Round two retention profiles into one pair of row and column deletions for every nonnegative table in a family.

[Lean module](../../lean/GoldbachCircleToolkit/TwoSidedSpectralCoverKit.lean) · [Worked example](../../lean/Examples/TwoSidedSpectralCoverKitDemo.lean)

Use `roundCover` with independently chosen thresholds r and t in (0,1).
The missing-weight budgets A and B give row and column charges at most
A/(1-r) and B/(1-t). Each table with weighted energy E has residual at
most E/(rt). The family itself may be infinite. With equal budgets the
half thresholds give `eight`. With squared singular values and the
corresponding resolvent weights, `clipped_bound` improves the total
charge to 2s + 4e for clipped trace bounds s and weighted tail bound e.

The example has large entries on opposite arms of a cross. The two
coordinate sets are selected before the table. Constructing spectral
bases, justifying a change of basis, and proving the input bounds are
separate problems.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and example developed
with OpenAI Codex (GPT-6 family, including GPT-6.3 Astra). The mathematics
uses finite nonnegative sums and independent threshold rounding.
No mathematical priority is claimed. No third-party proof code was copied
or adapted. The module imports only Mathlib and uses only the standard
kernel axiom allowance. No independent human verification is claimed.
