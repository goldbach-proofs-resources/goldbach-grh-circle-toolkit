# Four-slot screens for one erasure

[Script](../../scripts/four_slot_screens.py) · [Catalog](../catalog.d/four_slot_screens.json)

This is an offline checker for one branch of a reconstruction argument. Use it
when active rows **pairwise intersect** and the application guarantees **equal
coefficients for nested active rows**. It checks a linear independence
condition for every such active set and any one erased row outside that set.
It does not derive the equal-coefficient hypothesis, handle disjoint active
rows, prove full reconstruction or submit anything.

## Generate, then replay

Run from the repository root with Python 3.10+ and standard-library modules only.
Supply your own files; no particular problem instance is required.

```sh
python scripts/four_slot_screens.py --design design.json --vectors vectors.json --out result
python scripts/four_slot_screens.py --design design.json --vectors vectors.json --audit result/screens.json
```

Both commands print a JSON summary on success. The first writes
`result/screens.json` and `result/summary.json` after checking the cover.
The second is read-only: it reads only the design, vectors and screens, not a
previous run's summary. Errors go to stderr with nonzero status.

- **Design:** an object with a `rows` array. There must be n > 5 nonempty,
  distinct rows of distinct integers, together covering exactly the
  coordinates from 0 through n−6. Each row has at most one strict superset
  among the rows. Only the order in `rows` defines the row indices.
- **Vectors:** an array of n arrays of five integers in that row order.
  Write the vector at row i as Vᵢ. For each coordinate x the checker requires
  that the sum of Vᵢ over rows containing x equals the sum over all other rows.
  These are the five signed relations. No assumption of their independence
  replaces the rank tests below.
- **Screens:** an array of screens. Each screen consists of one to four
  slots with disjoint row indices. A slot is either a singleton or a pair of
  strictly nested rows. For instance, `[[0], [1, 4], [7]]` denotes one screen,
  not a complete certificate. The numbers are zero-based **row indices**.

## Why a certificate can be shared

1. Enumerate every clique of the row intersection graph, including the empty
   set. Within each clique, group an active child with its active parent;
   otherwise each row stands alone. Reject any group requiring more than
   four slots or any slot with more than two members.
2. A slot contributes the sum of its row vectors. Pad a screen of k slots
   with the last 4−k fixed columns from `PADDING`. A nonzero cofactor normal
   certifies independence of the four columns. Compute its integer dot
   product with every Vᵢ. This must vanish **exactly** at the singleton slots.
   In particular, neither member of a paired slot is exempt.
3. A screen covers a clique only if the clique's **whole slots** form a
   subset of the screen. The slot `[1, 4]` does not cover `[1]`. For an
   erased row outside the clique, its vector either lies outside the
   screen's span by the dot test, or is itself a singleton column not used
   in this clique. In both cases the clique's slot vectors and the erased
   vector are jointly independent.

Generation keeps inclusion-maximal slot sets, then greedily tries to share
one four-slot screen between two triples sharing two slots. A screen need
not itself arise from a clique. Replay checks every screen and every clique
without relying on the planner's choices. There is no global minimality claim:
failure with a fixed padding or a greedy choice is not an impossibility proof.

## Interpreting the cost

`baseline_group_dot_tests` and `merged_group_dot_tests` count row-vector
dot products for one normal per clique and one per selected screen,
respectively. They exclude planning, computing normals, and enumerating and
checking coverage. In a contributor benchmark with 176 rows, 14,231 cliques
were covered by 4,741 screens (2,504,656 versus 834,416 row tests, about
66.69% fewer). This is a measured count for one input, not a bound on other
inputs, a wall-time speedup or a Lean verification result. Large dense
intersection graphs and bins with many compatible triples can be expensive.

## Attribution

Copyright (c) 2026 YueNing0327. Released under Apache-2.0.
Adapted from the contributor's own Python prototype. The mathematical method
draws on carl-joseph-lee's public OH05 work:
[slot choices](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5278f296b90cfcee95b6eac4669181c8904a5908/lean/Conjectures/TriangleLogSaving/Oh05/Frames.lean#L348-L363),
[coverage](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5278f296b90cfcee95b6eac4669181c8904a5908/lean/Conjectures/TriangleLogSaving/Oh05/Coverage.lean#L381-L445)
and [separation](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5278f296b90cfcee95b6eac4669181c8904a5908/lean/Conjectures/TriangleLogSaving/Oh05/Separation.lean#L407-L499).
No third-party source or upstream certificate table was copied. No claim
of mathematical priority. This is finite integer computation, not a new
Lean axiom or proof. Prepared with OpenAI GPT-6, OpenAI Codex Desktop
(local codex-cli 0.180.0); the prototype's model version is unconfirmed.
