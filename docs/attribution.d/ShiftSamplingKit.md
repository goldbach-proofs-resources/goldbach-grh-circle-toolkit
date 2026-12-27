# ShiftSamplingKit

Bound exceptional common shifts of finite complex rows from bandwise dual majorants or nonnegative tests with a linear error term.

[Lean module](../../lean/GoldbachCircleToolkit/ShiftSamplingKit.lean) · [Worked example](../../lean/Examples/ShiftSamplingKitDemo.lean)

Use `Bands.sampling` with a per-band bound D on the squared weights.
For each dual vector a, provide a nonnegative envelope for the squared
dual transform, constant on each band and with sum over bands at most
L times the squared norm of a. Finite Hilbert space duality then gives
a squared sampling bound DL. No spacing hypothesis is needed.

`exceptional_shifts` allows a different partition in each row. With
row weight and input budgets DP and e, summed P and e bounded by N
and Q, and a columnwise sum of error norms at most E, the number of
columns whose sum of norms reaches τ, times (τ − E)², is at most DLNQ
for τ ≥ E. This becomes informative for τ strictly above E.

Alternatively, use `Clip.complex_split` for a row tested against all
nonnegative vectors with cost A times the Euclidean norm plus B times
the one-norm. Radial clipping leaves a remainder bounded by B and an
excess of squared norm at most A². Apply `clipped_exceptional` when
A² ≤ DPe row by row and the sum of the caps is at most E.
The demo takes P = e = A ≥ 0 and τ twice the positive sum of caps.

For real subset tests, `Restricted.selected` allows different subsets
of the same cardinality in each row. `Restricted.exceptional` uses a
common exceptional subset. Its count bound needs τ² > NQB for division.
These arguments use finite Cauchy–Schwarz and require the input tests.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and worked example
developed for this project with OpenAI Codex (GPT-6.3 Astra).
No mathematical priority is claimed. No third-party proof code was
copied or adapted. The module imports only Mathlib and uses only the
standard kernel axiom allowance. No independent human verification is claimed.
