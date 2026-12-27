# WindowFourierKit

Compute finite windows of restricted energy coefficients through translated complex Fourier samples and successive positive-degree fibre averages.

[Lean module](../../lean/GoldbachCircleToolkit/WindowFourierKit.lean) · [Worked example](../../lean/Examples/WindowFourierKitDemo.lean)

The existing `GoldbachCircleToolkit.CosineTransfer.avg_wave` computes the
real cosine average. The independently proved complex version here
also retains the sine component for products with complex coefficients.

Use the convention wave(k,x) = exp(2πikx), with the conjugated wave
in `coeff`. For an integrable restriction of a finite trigonometric
polynomial, `translated` computes the coefficient at k of its squared
modulus by summing samples at p+k against conjugated coefficients at p.
This is a finite expansion of a product and requires no orthogonality.

The normalized average `avg` takes representatives (y+j)/d for
0 ≤ j < d. The geometric series in `avg_wave` selects multiples of d.
Use `compose` to combine two averages on arbitrary functions, or
`descendant` for polynomials when one positive degree divides another.

For a finite measure and measurable restriction, `nested_energy`
applies both steps to a finite set of shifts. Its divisibility test uses
the product of degrees even when the degrees share factors. The demo
isolates the zero mode of a three-term window by two doublings.
This calculation provides an identity for supplied samples only.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and worked example
developed for this project with OpenAI Codex (GPT-6.3 Astra).
No mathematical priority is claimed. No third-party proof code was
copied or adapted.
This module imports Mathlib and `GoldbachCircleToolkit.BlaschkeEnvelopeKit`
and uses `BlaschkeBound.wave`, `BlaschkeBound.wave_add`, `BlaschkeBound.wave_norm`.
No independent human verification is claimed.
