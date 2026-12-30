# QuadraticShiftKit

[Source](../../lean/GoldbachCircleToolkit/QuadraticShiftKit.lean) · [Demo](../../lean/Examples/QuadraticShiftKitDemo.lean)

The module turns two shifted norm evaluations into a single affine trace.
When the shifts have equal norm, the constant cancels. This gives a
direct rewrite for passing from norm differences to trace fibers over a
commutative ring, including finite residue rings.

Mathlib supplies the underlying norm, conjugation and trace formulas.
The module combines them into two shift-rewrite lemmas. The toolkit's
QuadraticNormPrimeKit treats primality from norm data and
FiniteQuadraticFibersKit treats exponential-sum and fiber estimates.

Original Lean implementation for the contributor by OpenAI Codex,
extracted from the golden-integer fixed-shift research. Released under
the repository [Apache-2.0 license](../../LICENSE).
