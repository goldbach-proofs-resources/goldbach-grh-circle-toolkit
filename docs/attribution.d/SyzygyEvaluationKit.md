# SyzygyEvaluationKit

Original Lean formalization by catouse, contributed under Apache-2.0.

The module proves a lower bound for the sup norm of integer relations
between evaluated polynomials. It also gives a scale-invariant version
in terms of Mathlib's logarithmic projective height of a rational tuple.
A signed digit expansion gives a finite set of possible quotients.
Each quotient can occur at most once. The example applies the result
to relations involving a ratio of two values.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.179.0-alpha.5.1. The contributor authorized submission.
Compilation and axiom checks are automated on Lean 4.36.0. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
