# SharedColumnSamplingKit

Combine two finite Bessel bounds with a column energy bound and contractive block selection. A diagonal covariance identity handles complex amplitudes under shared colouring.

[Lean module](../../lean/GoldbachCircleToolkit/SharedColumnSamplingKit.lean) · [Worked example](../../lean/Examples/SharedColumnSamplingKitDemo.lean)

Apply `pair_sampling` with squared operator bounds C and D. The shared
coefficient depends on the label and the second input index. A uniform
bound W on the squared column norms gives a total factor CDW.
Use `masked_readout` to form each coefficient from at most M selected
terms of modulus multipliers at most one. Cauchy–Schwarz adds a factor M.

For averaging, `colour_variance` expands a complex squared norm by
conjugation. Supply the centered second moments with a common diagonal
and zero off-diagonal entries. Signed averaging weights are allowed.
The demo reuses one assignment across coordinates. The identity does
not prove the covariance hypothesis for any particular distribution.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and worked example
developed for this project with OpenAI Codex (GPT-6.3 Astra).
No mathematical priority or independent human verification is claimed.
No third-party proof code was copied or adapted. The module imports only Mathlib.
