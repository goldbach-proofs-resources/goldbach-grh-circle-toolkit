# Directed reach delays

Original theorem and Lean formalization by @allezgavin with OpenAI Codex (gpt-6.3-astra), released under Apache-2.0.

The motivation comes from the author's [published argument about short paths](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/257ddeb9a912850969361609ae2aa1786244c039). That argument uses a fixed cutoff on outdegree. Here the proof charges a reciprocal outdegree for each of several distinct sinks. The resulting second moment applies to arbitrary nonnegative target weights and different time budgets. The Lean code is new and imports only Mathlib.

A direct hit takes one step. For every target, assume each nonempty subset of vertices missing it directly has a sink. For each vertex, bound the mass of targets it misses by a vertex-specific allowance times its internal outdegree. If a target still has a waiting vertex after its time budget, its contribution is its mass times the square of its budget. The sum of contributions is at most the sum of the allowances times the number of vertices minus one, with the latter factor truncated at zero.

On a directed cycle of size `n` each vertex can report its own label. Every target still has a waiting vertex after `n - 1` steps. This example attains the bound with unit weights and allowance `n - 1` at each vertex.
