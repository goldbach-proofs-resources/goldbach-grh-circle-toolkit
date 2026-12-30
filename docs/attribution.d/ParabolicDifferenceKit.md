# ParabolicDifferenceKit

Exact differences and weighted energy of scaled parabolas, with bounds for repeated labels and correlated pairs.

[Lean module](../../lean/GoldbachCircleToolkit/ParabolicDifferenceKit.lean) · [Worked example](../../lean/Examples/ParabolicDifferenceKitDemo.lean)

For a field of characteristic different from two and nonzero scales, `PhaseParabola.existsUnique_difference` reconstructs an ordered pair from a difference with nonzero first coordinate. Nonzero vertical differences never occur. `PhaseParabola.weighted_energy` keeps the full diagonal and subtracts double counting. The identity uses algebraic squares of the chosen weights.

The demo applies `PhaseFiber.parabola_sq` to off-diagonal pairs. Repeated parametrizations require a bound on their multiplicity. `PhaseOrbit.card_ratio_neighbors` bounds exceptional ratios when a nonempty support is preserved. `OrbitReturn.return_bound` gives a converse count of ordered correlated pairs from a common real projection. These estimates require separate information about the input labels or projections.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and examples by this project
with OpenAI Codex (GPT-6.3 Astra). No mathematical priority is claimed.
No third-party proof code was copied or adapted. The module imports only
Mathlib and uses only the standard kernel axiom allowance.
No independent human verification is claimed.
