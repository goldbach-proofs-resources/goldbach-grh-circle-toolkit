# Attribution for PartialMealyBounds

ftxj contributed this original formalization and its counter example under the repository's Apache-2.0 license. OpenAI Codex (GPT-6) assisted with the implementation and validation. The proofs introduce no additional axioms.

The [module](../../lean/GoldbachCircleToolkit/PartialMealyBounds.lean) proves that assigning two roles to one state requires agreement on every bounded input test. The theorem `card_le_of_separated` converts pairwise conflicts into a state lower bound. The theorem `forced_at_bound` determines an assignment when the bound is attained and all other choices have conflicts.

The [worked example](../../lean/Examples/PartialMealyBoundsDemo.lean) realizes a counter using the minimum number of states. The cardinality arguments use [Mathlib's finite-type API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fintype/EquivFin.html).
