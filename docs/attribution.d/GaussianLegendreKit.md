# GaussianLegendreKit

Contributed by @dhw1225 under Apache-2.0. The formalization and example
were written with OpenAI GPT-6 in Codex. The only dependency is Mathlib.

The descent swaps the two coefficients and removes square factors before applying the norm identity associated with a short residue. Gaussian division supplies the size decrease. The remaining small classes are handled directly. The proof needs primitivity at every precision away from the prime above two. It does not require a coherent sequence of local roots.

The example builds an affine point in `FractionRing GaussianInt` by dividing through by a nonzero final coordinate.
