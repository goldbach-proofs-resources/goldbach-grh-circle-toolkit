# Counting disjoint subfamilies

Original contribution by @JJYYY-JJY under Apache-2.0. Developed with OpenAI GPT-6 in Codex (codex-cli 0.172.0).

In the [module](../../lean/GoldbachCircleToolkit/FinitePackingsKit.lean), `count_extensions` counts pairwise disjoint subfamilies of size `t + 1` with one member marked. Removing the marked member gives a subfamily of size `t` and one possible extension. Each larger subfamily has exactly `t + 1` choices of mark. `packings_card_prod_bounds` uses this identity to bound the number of unordered subfamilies when the number of choices varies from step to step. `packings_card_bounds` gives the constant-bound case.

The [examples](../../lean/Examples/FinitePackingsKitDemo.lean) count the two pairs of opposite edges in a four-cycle and check that the empty set cannot be chosen twice. The only dependency is Mathlib. The proofs use only `propext`, `Classical.choice` and `Quot.sound`.
