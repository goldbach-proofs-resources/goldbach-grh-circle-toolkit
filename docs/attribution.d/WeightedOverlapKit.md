# WeightedOverlapKit

Contributor: [ywd05](https://github.com/ywd05). License: Apache-2.0.

This pure Mathlib formalization uses cyclic row pairing to bound the total of a finite rational table from a cap on pairwise intersections of its above-threshold entries. The module also derives that cap from quotient multiplicities and constructs a family of two-row equality cases. The demo attains the bound with four rows and seven columns.

The implementation and example were independently prepared for this contribution. The counting argument uses elementary finite sums and injectivity. The existing `IncidenceCollinearityKit` gives related unweighted bounds on the number of edges of a bipartite graph.

OpenAI GPT-6 assisted with proof development and verification using Codex. Human review is unconfirmed. The proofs use only Lean’s standard axioms.
