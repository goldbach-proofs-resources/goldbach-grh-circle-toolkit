# ReflectedProgressionWindowKit

Original formalization contributed by hongwei-2026 under Apache-2.0.
OpenAI GPT-6 in Codex assisted with the Lean implementation and examples.

For a positive step `s`, the reflection `r ↦ N - s*r` maps a clipped row
interval in the class `c` modulo `k` onto a clipped progression in the
class `N - s*c` modulo `s*k`. The inverse `(N - n) / s` transports joint
weights in the original and reflected coordinates. The endpoint formulas
handle empty windows and row intervals extending beyond `N / s`.

A uniform interval error `E` against a continuous mean with lattice density
`μ` gives a weighted row error bounded by `(E + ‖μ‖)` times the endpoint norm
and discrete variation. The `‖μ‖` term accounts for conversion from length
to the exact progression count. The proof calls the existing
[discrete Abel summation](../../lean/GoldbachCircleToolkit/AbelSummationKit.lean)
and [residue class counting](../../lean/GoldbachCircleToolkit/ResidueClassCountKit.lean)
theorems. The [examples](../../lean/Examples/ReflectedProgressionWindowKitDemo.lean)
exercise clipping and a nonconstant ramp weight.
