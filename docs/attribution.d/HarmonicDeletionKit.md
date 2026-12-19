# HarmonicDeletionKit

Original formalization contributed by catouse under Apache-2.0.

The proof sums an elementary inequality for harmonic numbers. If a count
decreases from `n` to `m`, each removed unit contributes at least `1 / n`
to the potential drop.

* `fraction_le_harmonic_sub` includes zero counts.
* `sum_fraction_le_sub` sums the bound with nonnegative prices.
* `exists_stable_subset` repeatedly removes a subset whenever the loss of
  objective is covered by the weighted fractional losses. The cost telescopes,
  with the final potential subtracted from the initial one.
* `exists_incidence_subset` deletes all objects containing a point at once.
  The resulting lower bound adds the shares of every set through the point.

The [example](../../lean/Examples/HarmonicDeletionKitDemo.lean) selects a
nonempty subset on which each point's sum of reciprocal set sizes is below one.

## Verification and tools

The only direct dependency is Mathlib. The module and example were compiled
with Lean 4.36.0. Their axiom reports contain only `propext`,
`Classical.choice` and `Quot.sound`.

Generated with OpenAI GPT-6 in Codex 0.177.1. Compilation and axiom checks
were automated. Human authorization covered submission of the reusable
lemmas. No manual proof review is claimed.
