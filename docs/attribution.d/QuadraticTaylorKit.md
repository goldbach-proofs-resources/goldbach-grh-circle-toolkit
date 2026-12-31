# QuadraticTaylorKit

Construct an étale parameter chart for a quadratic algebra by square-zero Taylor lifting.

Start with an étale algebra over a polynomial ring. Localize the representing algebra at the norm of the derivative to obtain the étale chart.

Use Mathlib’s coefficient map for the quadratic algebra. The chart construction transports the parameters explicitly and uses square-zero lifting to solve the implicit equation.

## Usage

Import `GoldbachCircleToolkit.QuadraticTaylorKit` and open `GoldbachCircleToolkit.QuadraticTaylor`.
The [module](../../lean/GoldbachCircleToolkit/QuadraticTaylorKit.lean) provides `push`, `taylor`, `represent`, `implicit_lift`, `chart_et`.
See the [worked example](../../lean/Examples/QuadraticTaylorKitDemo.lean) for `quadraticChartDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/QuadraticTaylorKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
