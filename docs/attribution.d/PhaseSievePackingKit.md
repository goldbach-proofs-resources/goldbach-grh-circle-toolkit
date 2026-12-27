# PhaseSievePackingKit

Control phase lists by cubic harmonic tests, finite group averages and weighted triangle inequalities. Quantify the effect of deleting values from finite samples.

[Lean module](../../lean/GoldbachCircleToolkit/PhaseSievePackingKit.lean) · [Worked example](../../lean/Examples/PhaseSievePackingKitDemo.lean)

The cubic cost `PhasePolynomial.P z` evaluates `LocalSign.P` at Re z,
giving (Re z)²(1 − Re z). On the unit circle it
vanishes at 1 and ±i. `PhasePolynomial.weighted_second` bounds the
second real moment from its mean and this cost. `LocalWitness.local_bound`
transfers two fitting errors to one observed phase with factor 8.
For m ≥ 0 with 2m² = 1, `CubicCap.expansion` resolves a separate
cutoff around Re z = m into harmonics 1, 3, 4, 5 and 7.
Its shortfall is at most 18(Re z − m)².

For a nontrivial unit character on a finite group and a unit rotation c,
the uniform average of P(cχ) is at least 1/4 when χ² is nontrivial.
For a nontrivial quadratic character the average equals (Re c)².
The demos recover the quadratic case from a small average and bound a
list with pair costs at most 1/5. `HaarTriangle.card_le_two` needs
the strict threshold 1/4 and common vertex phases. The edge characters
may vary independently. For varying edge weights, use
`VisibleResidue.card_le_of_visible` with its reference measure hypothesis.

`SieveMoment.character_bias` bounds the magnitude of the surviving
mean after d deletions from N group elements by d/(N−d), for d < N.
`SieveLift.weighted_retained` instead handles nonnegative functions
bounded by K times their uniform mean, retaining a factor 1−Kk/N
under at most k deletions per fiber with the original denominator.
The uniform means use Mathlib's `Finset.expect`. The four-sample demo
uses `SieveLift.survivor_mean` to bound the renormalized mean after
at most one deletion when K = 2.
`PositiveTransfer.positive_transfer` compares products using
one-factor errors. Applying the uniform group inequalities to a
restricted sample requires independent control of the change of measure.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and example developed
for this project with OpenAI Codex (GPT-6.3 Astra). No mathematical
priority is claimed. No third-party proof code was copied or adapted.
Character cancellation uses Mathlib's `sum_hom_units_eq_zero`.
The module imports only Mathlib and uses only the standard kernel axiom
allowance. No independent human verification is claimed.
