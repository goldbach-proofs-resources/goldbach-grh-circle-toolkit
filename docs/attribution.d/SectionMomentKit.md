# SectionMomentKit

Original Lean formalization by catouse, contributed under Apache-2.0.

For an incidence relation on two arbitrary finite sets, associate a nonnegative
weight to each column and a nonnegative mass to each row. The main inequality
retains exact diagonal terms and bounds all mixed contributions using only a
common bound on intersections of two distinct columns. It applies for every
positive integral exponent. A second version uses a common column mass bound.
The proof expands one factor at a time and works with finite sums throughout.

The transfer theorem extends the same comparison to a function per row
whose difference from a common multiple of a positive power is superadditive.
For the minimum of two powers it retains the exact truncated contribution
of each individual incidence. One example treats a fourth power capped
at a varying multiple of a square.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.178.0-alpha.5. The contributor authorized submission.
Compilation and axiom checks are automated on Lean 4.36.0. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
