# PerturbedLargeSieveKit

[Lean source](../../lean/GoldbachCircleToolkit/PerturbedLargeSieveKit.lean) · [Planar example](../../lean/Examples/PerturbedLargeSieveKitDemo.lean)

## Using the estimate

Let `point i u` be the sample for index `i` and offset `u`. For a positive
radius `r`, suppose every subset of the samples with pairwise distances
at least `r` has energy at most `B`. Energy means the sum of squared
moduli of a complex function `F`. The theorem `perturbed_energy` bounds
the full indexed energy by `K H J B`, including repeated samples.

| Input | What to count |
| --- | --- |
| R | Maximum distance of a sample from the centre of its key |
| J | Centre keys in an open ball of radius `r + R` |
| H | Indices mapping to one key |
| K | Offsets of a fixed index whose samples lie in an open ball of radius `r` |

The centre and offset counts are uniform in the ball centre. In a
pseudometric space the proof selects a heaviest remaining sample and
deletes all indices within distance strictly less than `r`. The selected
points are separated, and every deletion costs at most the weight of
the chosen sample times the local count.

For a bilinear application put `i = (a, j)`. The theorem
`bilinear_perturbed_energy` bounds the sum over `a, u` of the squared
modulus of `∑ j, b j * F (point (a, j) u)` by `K H J B` times the squared
coefficient norm. The offset can depend on the summation variable.
If each row has spacing at least `2 r`, use `count_le_one_of_separated`
to take `K = 1`.

In dimension `m` with the sup metric, `count_sup_ball` gives at most
`⌈2 t / ρ⌉ ^ m` points of spacing at least `ρ > 0` in an open ball of
radius `t`. It applies to the centres with `t = r + R` and also to each
row with `t = r`. On a quotient space, a separate argument is needed
to justify a choice of local lifts.

## Sharpness of the planar example

Take four outer indices with centres at the four corners
`(±3/2, ±3/2)`, five inner indices per key, and a single offset. Every
sample is the origin. All coefficients are one and `F` is the indicator
of the origin. At `r = 1` and `R = 2`, separated energy is bounded by one.
The left side is `4 × 5² = 100`. The right side is `5 × 20 = 100`.
This calculation explains the loss in the example.

## Scope and attribution

The transfer requires a separated energy estimate. One way to supply it
is `separated_energy_of_orthogonal`, which uses Mathlib's finite Bessel
inequality for a family of unit vectors whose Gram kernel vanishes at
the required distances. Applications to a particular Fourier transform
must establish the relevant normalization, kernel or energy estimate,
and geometric hypotheses.

Original Lean implementation and example by dhw1225, Apache-2.0.
AI assistance from OpenAI GPT-6 via Codex. The module uses Mathlib
and the standard axioms only. No external proof code was copied or
adapted. No independent human review is claimed.
