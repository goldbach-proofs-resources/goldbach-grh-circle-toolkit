# WeightedScoreCoverKit

Convert local correlation and subset budgets into simultaneous weighted covers and finite nets.

[Lean module](../../lean/GoldbachCircleToolkit/WeightedScoreCoverKit.lean) · [Worked example](../../lean/Examples/WeightedScoreCoverKitDemo.lean)

Suppose every subset T of a finite row satisfies
∑(i in T) s(i) ≤ a + |T|e. Apply `ExcessBudget.excess` to the indices above
the floor e. In `common_coverDemo`, the row budgets a sum to at most one.
For any family of subsets of the row-index product and δ > 0,
`ScoreGreedy.exists_cover` selects at most 1/δ members whose union leaves
at most δ positive excess in each candidate. The candidates may form an
infinite type. The conclusion concerns weighted excess, without a guarantee
on the number of uncovered indices.

For a source of the row inequality, `ScoreBudget.score_budget` uses a common
unit-ball vector A and scores ⟪A,Tᵢ⟫ ≥ ‖Tᵢ‖². An upper bound ε² on distinct
inner products gives intercept one and slope ε ≥ 0 on every subset.
`LocalGram.projection` provides a squared-score alternative using off-diagonal
Gram energy. For separation, `CommonPacking.packing` gives 2/η² candidates
when correlations with a common direction are at least η > 0 and mutual
inner products are at most η²/2 inside the unit ball. Use
`OrbitNet.exists_net` with a symmetric relation and a uniform packing bound.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and examples developed
by this project with OpenAI Codex (GPT-6.3 Astra). No mathematical priority
is claimed. No third-party proof code was copied or adapted. The module
imports only Mathlib and uses only the standard kernel axiom allowance.
No independent human verification is claimed.
