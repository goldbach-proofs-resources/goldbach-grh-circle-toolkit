# CriticalValueKit

Original Lean formalization by catouse, contributed under Apache-2.0.

The main results are `critical_equation`, `critical_values` and
`system_values`. They give an ideal membership statement for one
output and a uniform open set for a whole polynomial system, including
arbitrary parameters. No dominance assumption is needed. For a
nondominant map the open set may miss the image entirely.

The auxiliary lemmas include extension of derivations across a formally
smooth map to a field and elimination of a family of auxiliary equations.
For arbitrary characteristic-zero field extensions the proof uses a
transcendence basis, mathlib's smoothness of the generated field, and
formal étaleness of the remaining separable extension. The smoothness
argument was informed by Andrew Yang's Mathlib.RingTheory.Smooth.Field
and the field-derivation discussion in OpenAI's public Vojta development.
The proofs here use mathlib directly.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.178.0-alpha.5. The contributor authorized submission.
Compilation and axiom checks are automated on Lean 4.36.0. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
