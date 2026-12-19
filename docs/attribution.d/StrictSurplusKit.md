# StrictSurplusKit

Original Lean formalization by catouse, contributed under Apache-2.0.

The main theorem identifies a canonical optimum for a union cost on a
finite ground set. For nonnegative costs the smallest maximizer is the
largest stable subset. Stability is equivalent to positive point rewards
and strict expansion for every nonempty subfamily of active sets.

A block is safe to remove when its deficit dominates that of each of
its subblocks. For positive rewards the greatest such block recovers
the optimum in a single deletion. The dual value holds for nonnegative
rewards too. The cover inequalities also give an explicit way to discount
rewards pointwise, with simultaneous bounds for the selected sets.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.178.0-alpha.5. The contributor authorized submission.
Compilation and axiom checks are automated on Lean 4.36.0. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
