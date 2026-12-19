# ProjectionPredictionKit

Use conditional atom caps to dominate multiaffine prediction hits and transfer mixed partial vanishing to relative perturbations.

[Lean module](../../lean/GoldbachCircleToolkit/ProjectionPredictionKit.lean) · [Worked examples](../../lean/Examples/ProjectionPredictionKitDemo.lean)

`Suffix.mixed_dominated` bounds every increasing test by sequential Bernoulli
averaging. The cap must hold on each relevant conditional fiber. Separate
marginal bounds alone are insufficient. Under uniform input on a complete
finite field grid the decoder has an exact binomial law, yielding a bound
for the vanishing order. `Suffix.product_uniform_tail` gives equality for
a monomial. The worked examples include unequal conditional caps.

`Jet.mixed_jet` converts vanishing of lower mixed partials to a complex
multiplicative perturbation estimate. `Jet.zero_coordinate_counterexample`
checks why the converse needs nonzero coordinates. The finite expansion
adapts the author's earlier `spectral_jet` proof (copyright 2026 ZanyDReam,
Apache-2.0). The prediction and mixed-partial input is described in
[MultiplicityProjectionKit](MultiplicityProjectionKit.md).

## Attribution

ZanyDReam, Apache-2.0. OpenAI Codex (GPT-6 family) assisted with
implementation, examples and verification. The code uses Mathlib and the
toolkit imports in the catalog. No external PaperLib source was imported or
copied. No claim of mathematical priority or independent human review.
