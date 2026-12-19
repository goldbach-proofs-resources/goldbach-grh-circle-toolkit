# MonotoneCurveKit

Original Lean formalization by catouse, contributed under Apache-2.0.

The main results give finite monotone covers for the natural zeros of
a nonzero bivariate rational polynomial and for their nonnegative
coordinate differences. The proof uses resultants, elementary calculus
and compactness. The demo combines both covers to control growth of
the second coordinate by the increment in the first coordinate.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.179.0-alpha.5.1. The contributor authorized submission.
Compilation and axiom checks are automated on Lean 4.36.0. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
