# SharedResidualResponseKit

Count labels simultaneously surviving rowwise exclusions and energy losses. Fold signed kernels before taking absolute values and separate diagonal from off-diagonal lag contributions.

[Lean module](../../lean/GoldbachCircleToolkit/SharedResidualResponseKit.lean) · [Worked example](../../lean/Examples/SharedResidualResponseKitDemo.lean)

For every row let y = r + p with p ≥ 0, y ≤ C, ∑ y ≥ B and ∑ p ≤ D.
Exclude a row-dependent subset E of a common finite label set T.
For C > 0 and τ, δ ≥ 0, the worked example assumes in every row

    D + |E| C + |T| τ + 2 δ |T| C ≤ B.

For a nonempty row set, at least δ |T| labels have residual r ≥ τ
outside the exclusion in at least a δ fraction of the rows.
`TwistEscape.sharp` charges τ only on retained failures.
`ManyLabels.many` performs the second count. The successful rows
can differ from one label to another.

To build the required energy bounds, `FoldedSchur.folded` sums signed
kernel contributions before applying a weighted absolute row bound.
`LagMix.sharp` keeps the off-diagonal factor 1 − ∑ wᵢ² for probability
weights, even when the off-diagonal upper bound is negative.
`DigitalMoment.bound` uses an even-moment expansion supplied by the caller.
`HighPass.even_bound` permits a multiplier in [δ,2] at cost 2ε for a
uniform lower-bound error ε. `GraphCenter.bilinearForm` sums Wᵢⱼ uᵢ vⱼ over ordered
vertex pairs. The remaining estimates control row-sum errors of signed
graphs, residual frames, energy of centered group sums
and the mass covered by cells selected using a second weight.
No arithmetic cancellation estimate is assumed implicitly.

## Attribution

ZanyDReam, Apache-2.0. The project developed the original Lean code and
worked example with OpenAI Codex (GPT-6.3 Astra). No mathematical priority
is claimed. No third-party proof code was copied or adapted. The module uses the standard kernel axiom allowance.
For grouped vectors it applies the main toolkit's weighted centering
identity from WeightedCovarianceKit and the row norm bound from
SignedFoldedLagsKit to the fibre sums.
No independent human verification is claimed.
