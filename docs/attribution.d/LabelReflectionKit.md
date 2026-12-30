# LabelReflectionKit

Restrict real Gram sums to equal labels and bound one orientation from below using a nonempty finite label cover and an upper bound for the remainder.

[Lean module](../../lean/GoldbachCircleToolkit/LabelReflectionKit.lean) · [Worked example](../../lean/Examples/LabelReflectionKitDemo.lean)

`group_pair` groups signed weights into fibres of a label map.
`vector_bound` applies Cauchy–Schwarz over the labels separately for
each coordinate. Extra unused labels increase the cardinality factor.

Use `split_sum` with a real symmetric weight and an arbitrary mask A
when the full mask is A plus its transpose plus a remainder R.
For the equal-label mask and real Gram weights, `oriented_lower`
then gives the squared norm of the vector sum divided by twice the
label count, less half the supplied upper bound on the R pairing.
The demo uses the strict lower triangle with an exact diagonal cost.
Possible negative entries and signed mask values are allowed.

Separately, `skew_bound` applies antisymmetric cancellation and the
triangle inequality to a kernel of absolute value at most one.
Its cost is the first weight's ℓ¹ norm times the ℓ¹ distance between
the two weights. Both weights must use the same support.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and worked example
developed for this project with OpenAI Codex (GPT-6.3 Astra).
No mathematical priority is claimed. No third-party proof code was
copied or adapted. This module imports only Mathlib.
No independent human verification is claimed.
