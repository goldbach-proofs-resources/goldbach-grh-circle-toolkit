# NestedSpectralSweepKit

Select a positive eigenvalue threshold that retains both mass and dimension and controls unweighted mean error.

[Lean module](../../lean/GoldbachCircleToolkit/NestedSpectralSweepKit.lean) · [Worked example](../../lean/Examples/NestedSpectralSweepKitDemo.lean)

Supply a finite set of directions, weights in [0,z] of total M > 0,
and nonnegative errors of weighted sum at most E. The theorem
`exists_threshold` chooses a positive weight t from that set. The full
superlevel set, including all ties, has size at least M/(4z), mass at
least M/4 and mean error at most 2E/M. The construction derives
the finite layer widths internally. `layer_sum` also accepts signed data.

The example forces the higher threshold and keeps both tied directions.
A matrix application must supply the spectral weights and per-direction
errors. No choice of eigenbasis is made here.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and example developed
with OpenAI Codex (GPT-6 family, including GPT-6.3 Astra). The mathematics
uses finite layer integration and nested superlevel sets.
No mathematical priority is claimed. No third-party proof code was copied
or adapted. The module imports only Mathlib and uses only the standard
kernel axiom allowance. No independent human verification is claimed.
