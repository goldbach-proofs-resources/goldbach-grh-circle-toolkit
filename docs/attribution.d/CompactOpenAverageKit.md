# CompactOpenAverageKit

Express locally constant compactly supported functions of integral zero by translation differences.

Use additive Haar measure and the compact open subgroup hypotheses. Finite translates on a compact subgroup convert averaging into an algebraic span argument.

## Usage

Import `GoldbachCircleToolkit.CompactOpenAverageKit` and open `GoldbachCircleToolkit.CompactOpenAverage`.
The [module](../../lean/GoldbachCircleToolkit/CompactOpenAverageKit.lean) provides `finite_translates`, `integral_character_eq_zero`, `mem_of_integral_eq_zero`, `mem_span_translate_sub`.
See the [worked example](../../lean/Examples/CompactOpenAverageKitDemo.lean) for `equalImageDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/CompactOpenAverageKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
