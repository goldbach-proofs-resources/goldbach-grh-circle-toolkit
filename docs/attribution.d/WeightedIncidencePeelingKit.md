# WeightedIncidencePeelingKit

Rows are arbitrary predicates on a finite edge set. Each nonempty surviving row must have weight strictly greater than its own nonnegative threshold. `exists_stable_preserving` removes all current incidences of a light row and reconsiders the remaining rows. Each removed edge is charged once. The total removed signed sum is at most the sum of the thresholds.

The deletion argument is classical. This implementation isolates what survives with signed weights, for which there is no absolute loss guarantee. With nonnegative weights, `exists_greatest_stable` contains every stable subset, including isolated edges. `cascadeDemo` computes a three-edge example where one deletion forces another.

The module and its example are independent Mathlib implementations by ZanyDReam, released under Apache-2.0. OpenAI Codex (GPT-6 family) assisted with the Lean code, examples, packaging and checks. No claim of mathematical priority or independent human review is made.
