# FermatFrameKit

Original Lean formalization by catouse, contributed under Apache-2.0.

For every prescribed size and degree at least two, a single positive
integer matrix has full rank on each square column selection and gives
a projectively smooth restriction of the Fermat form on each nonempty
selection of at most the row dimension.

The entries are scaled powers of successive integers. After inverting
the top Vandermonde block and rescaling its columns, the matrix tends
to the coordinate inclusion. A compactness argument on the complex
unit sphere works for every column choice simultaneously. The threshold
on the scale is existential.

The examples use a rectangular frame and give a nonzero-coordinate
test for a stationary point of a composition with coordinate powers.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.178.0-alpha.5. The contributor authorized submission.
Compilation and axiom checks are automated on Lean 4.36.0. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
