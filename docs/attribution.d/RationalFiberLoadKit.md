# RationalFiberLoadKit

Combine rational spacing and denominator congruences with weighted multigraph load estimates.

[Lean module](../../lean/GoldbachCircleToolkit/RationalFiberLoadKit.lean) · [Worked example](../../lean/Examples/RationalFiberLoadKitDemo.lean)

Use `RationalRows.from_local_fibres` when the edges at a right vertex
lie over rationals in an interval of width s. Positive denominators are
at most W. Each rational has at most M labels and the positive integer
attached to each label has at most D divisors. For a left gcd load at
most L, the squared energy factor is L(1 + sW²)MD. The ambient output
can be any seminormed additive commutative group.

Within a rational and a label, the denominator after cancellation must
be fixed, the denominator-numerator pairs must be distinct, and equal
denominators must give congruent multiplied numerators. `Slots.slot_injOn`
turns these conditions into an injective slot map. `GroupedLoad.right_load`
then charges reciprocal gcd weights. The span and label bounds must come
from the application. Parallel edges count separately.

For non-arithmetic weights, `VectorEnvelope.bound` uses a positive test
vector. `EdgePrice.attained` certifies the exact squared ratio when the
test equations are equalities. `PermutationCover.cover` bounds a residual
using a weighted permutation average and half the average absolute
variation. `ProductAddress.card_products` handles rectangles whose prime
coordinates are larger than all positive second coordinates.

The example checks the factor four for two parallel unit edges and
shows that equal real inputs attain it.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and worked example
developed for this project with OpenAI Codex (GPT-6.3 Astra).
No mathematical priority is claimed. No third-party proof code was
copied or adapted. This module imports only Mathlib
and uses only the standard kernel axiom allowance.
No independent human verification is claimed.
