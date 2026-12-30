# PolynomialBoundaryKit

Compute the top two coefficients of a product at individually prescribed degree bounds, including varying multiplicities for the top coefficient.

Reflection at the total bound turns the two coefficients into the value and derivative at zero. The bounds may overestimate the degrees. The total bound must be positive for the second formula. Zero-bound factors do not contribute a penultimate coefficient. No monicity or cancellation of leading terms is assumed.

The factors can have different degree bounds. In contrast to a formula for monic factors, the coefficient one step below the bound is a sum of products with one index omitted.

## Application

The examples evaluate an affine product without dividing by its slopes, treat varying exponents and show that two factors missing their bounds force both boundary coefficients to vanish.

Import `GoldbachCircleToolkit.PolynomialBoundaryKit` and open `GoldbachCircleToolkit.PolynomialBoundary`.
Start with [`coeff_prod_below_bound`](../../lean/GoldbachCircleToolkit/PolynomialBoundaryKit.lean).
The [worked examples](../../lean/Examples/PolynomialBoundaryKitDemo.lean) use `affineCorrectionDemo`, `weightedFactorsDemo`, `twoShortFactorsDemo`.

## Attribution

ZanyDReam developed this module from their own Lean work on the
[function-field research desk](https://www.goldbach.tech/problems/langlands-bridges/?lang=zh).
The motivating task is `L-langlands-bridges-danus-abel-product-point-coefficient`.
The implementation uses the Mathlib imports in the [catalog entry](../catalog.d/PolynomialBoundaryKit.json).
No code was taken from other participants' solutions. No claim of mathematical priority is made.

Released under Apache-2.0. Assisted by GPT-6 (OpenAI Codex) and GPT-6.3 Astra in OpenAI Codex Desktop 26.1218.14179.0.
The module uses only standard Lean axioms and has no conjectural inputs.
