# ShiftPhaseKit

Recover coefficients and bound large readings for rectangular arrays with orthogonal columns. Separate formal mixed phases from estimates on actual shifts.

[Lean module](../../lean/GoldbachCircleToolkit/ShiftPhaseKit.lean) · [Worked example](../../lean/Examples/ShiftPhaseKitDemo.lean)

In parseval the columns are orthogonal with squared length equal to
the number of shifts. No square matrix is required. The demo gives an
exact mean-square error for any coefficient model and extracts a shift
at least that large. The list bound charges the largest squared multiplier
times the input energy, times the row count. Window.gate_wrap uses a
supplied transform identity with two pieces and costs a factor of two.

Orbit.average allows repeated shifts up to D with a 2D boundary term
for a sequence bounded by one. Variation.bound retains multiplication
order for right factors in a normed ring, with a freely chosen terminal value. Spectrum.perturb_abs uses the exceptional
mass after permutation at threshold r−δ. Alias.joint_gap tests two fits
on the same samples. Triple.replicate uses zero sums for both triples
and a factor 1 + 4·2^(2t).

Mixed.nonzero reads coefficients in a polynomial ring over a commutative
ring when the distinguished exponent lies outside the other support.
Formal nonvanishing alone gives no pointwise nonvanishing or cancellation
over a finite field. Supply the column orthogonality separately.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and worked example developed
with OpenAI Codex (GPT-6.3 Astra). No third-party proof code was copied or
adapted. The module imports only Mathlib. No mathematical priority or
independent human verification is claimed.
