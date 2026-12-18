# PairSupportMomentKit

Original Lean formalization by catouse, contributed under Apache-2.0.

The table G assigns a finite set of eligible objects to each subset of
a finite vertex set. If every endpoint set of size h certifies its object
on all its subsets, its contribution to the k-th table moment is at least
binom(h,k). A nonnegative binomial majorant of h(h-1) bounds the total
number of directed pairs. Two explicit families are exact at adjacent
integers. An antitone table also bounds the sum of separate maxima over
admissible vertex sets, with arbitrary object-specific masks.

The examples specialize the formulas at order three and apply the
masked bound to a complete directed graph.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.178.0-alpha.5. The contributor authorized submission.
Compilation and axiom checks are automated on Lean 4.36.0. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
