# LocalPhaseSamplingKit

Transfer large values of finite exponential sums to nearby samples by a common phase rotation and a squared angular error bound.

[Lean module](../../lean/GoldbachCircleToolkit/LocalPhaseSamplingKit.lean) · [Worked example](../../lean/Examples/LocalPhaseSamplingKitDemo.lean)

Use angular frequencies in radians. For frequencies in cycles, multiply
by twice pi first. The chord length inequality and Cauchy–Schwarz give
`local_sq`, allowing any representative of each residual phase.
For a real displacement, `step_difference` centers the frequencies at
a chosen value before estimating the error. The demo shows exact
rotation for constant frequency.

Use `sample_lower` with loss ε when the coefficient energy times
the sum of squared centered angular displacements is at most ε².
For level L ≥ ε, `peak_count` bounds the number of displaced peaks
times (L − ε)² by the supplied energy bound at the samples. A positive
gap is needed to divide this inequality. Sample energy and any coverage
or separation assumptions for continuous applications remain external.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and worked example
developed for this project with OpenAI Codex (GPT-6.3 Astra).
No mathematical priority or independent human verification is claimed.
No third-party proof code was copied or adapted.
This module imports Mathlib and `GoldbachCircleToolkit.PhasePerturbationBudgetKit`
and uses `PhasePerturbation.phase`.
