# CouplingReuseKit

Compare two nonnegative arrays with matching marginals by swap_bound, then use shared to extract a repeatedly used label of positive mass.

[Lean module](../../lean/GoldbachCircleToolkit/CouplingReuseKit.lean) · [Worked example](../../lean/Examples/CouplingReuseKitDemo.lean)

Supply nonnegative couplings with equal row and column sums and
conditional cancellation against the opposite reference profile. The
change in the bilinear reading is bounded by the sum of the squared
residuals integrated against the first coupling. No probability
normalization or support-size factor occurs.

The example assumes that each observed change is at least τ in absolute
value, and the residual energy is bounded by a weighted sum of nonnegative
label masses of total at most M. If all labels outside the selected class
have column sum at most U ≥ 0 and |Q|τ > 2UM, some selected label of
positive mass has column sum r with 2Mr > |Q|τ. The class may encode low
conductors. This does not establish the needed arithmetic incidence bounds.

Use Columns for lower bounds from injective witnesses and Overlap for a
two-table truncation retaining half the guaranteed mass in one table.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and worked example developed
with OpenAI Codex (GPT-6.3 Astra). No third-party proof code was copied or
adapted. The module imports only Mathlib. No mathematical priority or
independent human verification is claimed.
