# WeightedRationalBandKit

Original formalization contributed by hongwei-2026 under Apache-2.0.
OpenAI GPT-6 in Codex assisted with the Lean implementation and examples.

Suppose a nonnegative weight has mass at most `C*(2*H+1)+E` on every window of
radius `H`. The toolkit bounds its mass on bands `|center(a)-n*t| ≤ W`, where
`a` ranges over supplied centers and `n` over supplied positive denominators.
The width term is proportional to `W * ∑ n, 1/n`; endpoint and additive
errors are charged once per center and denominator. A bilinear version lets
the left support and its weights differ from those used on the right.

The module imports the existing
[prime-product ratio relation](../../lean/GoldbachCircleToolkit/PrimeProductRatioFibersKit.lean)
and [weighted union bound](../../lean/GoldbachCircleToolkit/SumBiUnionBoundKit.lean).
The [examples](../../lean/Examples/WeightedRationalBandKitDemo.lean) give the
explicit constants for multipliers at most two and exhibit a doubled label.
