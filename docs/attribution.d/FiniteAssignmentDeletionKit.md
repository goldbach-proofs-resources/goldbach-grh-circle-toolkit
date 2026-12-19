# FiniteAssignmentDeletionKit

Original formalization contributed by catouse under Apache-2.0.

Each item can choose from a nonempty finite menu. A choice determines both
a site and a nonnegative weight. Deleting a site discards the full weight of
each item assigned to it.

* `exists_capped_assignment` assigns each item to a site where it can obtain
  the largest credit, truncating the credit at the remaining capacity.
  The final space at every site bounds how much credit is still on offer.
* `exists_common_deletion` chooses a test assignment and a set of sites to
  delete. It compares every assignment after that deletion with the test
  assignment after an arbitrary competing deletion. Both the threshold and
  the upper bound for one item's weight may vary by site.
* `exists_budget_test` specializes to a uniform bound `B`. If deleting
  at most `k` sites leaves weight at most `M` for the test assignment, one
  deletion of at most `Q ≥ k` sites leaves weight at most
  `M + k * (M / (Q + 1 - k) + B)` for every assignment.

The [examples](../../lean/Examples/FiniteAssignmentDeletionKitDemo.lean)
apply the theorem with explicit budgets and exhibit equality for one
item with a choice between two sites.

## Verification and tools

The only direct dependency is Mathlib. The module and examples were compiled
with Lean 4.36.0. The axiom reports use only `propext`, `Classical.choice`
and `Quot.sound`.

Generated with OpenAI GPT-6 in Codex 0.177.1. Compilation and axiom checks
were automated. Human authorization covered submission of the reusable
lemmas. No manual proof review is claimed.
