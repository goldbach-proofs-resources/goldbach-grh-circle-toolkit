# ThresholdStabilityKit

Choose one threshold from a separated finite set to bound the weighted mass of crossings for every later perturbation of a real signal or a seminorm.

[Lean module](../../lean/GoldbachCircleToolkit/ThresholdStabilityKit.lean) · [Worked example](../../lean/Examples/ThresholdStabilityKitDemo.lean)

Use `simultaneous_real` or `simultaneous_norm` with nonnegative
weights, a radius δ > 0 and a nonempty menu T with gaps at least 2δ.
The reference values determine the threshold. For each comparison,
the bound is total weight divided by |T| plus weighted squared error
divided by δ². Ties at either endpoint count as crossings. The open
strips in `sum_slices` allow gaps exactly equal to 2δ.

For an externally fixed threshold, `crossing_mass` and
`norm_crossing_mass` keep the actual weight inside its open strip
instead of the menu average. The example combines threshold selection
with `pair_perturbation` for real parts of complex correlations.
Only the reference left factor and the comparison right factor need
the uniform bound R. The cost factor for their two input errors is 2R².

## Attribution

The proof uses finite averaging, the second moment inequality and the reverse triangle inequality.

ZanyDReam, Apache-2.0. Original Lean implementation and worked example
developed for this project with OpenAI Codex (GPT-6.3 Astra).
No mathematical priority is claimed. No third-party proof code was
copied or adapted. This module imports only Mathlib
and uses only the standard kernel axiom allowance.
No independent human verification is claimed.
