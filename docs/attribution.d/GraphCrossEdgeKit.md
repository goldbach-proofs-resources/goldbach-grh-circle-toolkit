- **Contributor and license.** `nickname-debug-friend`, Apache-2.0 (see [LICENSE](../../LICENSE)).

- **Module, example and catalog.** [GraphCrossEdgeKit.lean](../../lean/GoldbachCircleToolkit/GraphCrossEdgeKit.lean), [GraphCrossEdgeKitDemo.lean](../../lean/Examples/GraphCrossEdgeKitDemo.lean), [GraphCrossEdgeKit.json](../../docs/catalog.d/GraphCrossEdgeKit.json).

- **Nature of the contribution: adapted, not an independent rewrite.** The module is an **adapted rewrite** of four lemma clusters of the MIT-licensed file `Conjectures/Erdos/P561/M01.lean` of the public repository `rleshner/erdos-561`, at commit `1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc`. Statements and proofs are carried over unchanged apart from the namespace (`GoldbachCircleToolkit.GraphCrossEdge`), the docstrings, and the marking of the implementation helpers as `private`; the source's problem-specific material (its Ramsey-arrow, star-forest and colouring statements) is deliberately not taken.

  | Source cluster (lines in `Conjectures/Erdos/P561/M01.lean`) | Declarations carried over |
  | --- | --- |
  | cut edges and degree partitions, lines 113–164 | `crossEdges`, `crossEdges_symm`, `card_crossEdges_eq_sum`, `sum_degree_eq_crossEdges_univ`, `sum_degree_partition`, and the private helper `crossEdges_union_right` |
  | Lovász-type inequality, lines 165–211 | `lovaszA`, `lovaszA_ineq` |
  | boundary smaller than the degree, lines 212–254 | `component_card_ge_of_boundary_lt` |
  | balanced orientations, lines 867–1246 | `Orientation`, `Orientation.outDeg`, `Orientation.inDeg`, `Orientation.outDeg_add_inDeg`, `Orientation.rev`, `Orientation.rev_outDeg`, `Orientation.rev_inDeg`, `Orientation.initial`, `exists_balanced_orientation`, and the private helpers `Orientation.potential`, `Orientation.rev_potential`, `Orientation.flipEdge`, `Orientation.flipEdge_diff`, `exists_nodup_path`, `Orientation.exists_flip_nodup_path` |

  The seven private helpers are implementation detail and are not part of the public interface: the module exposes seventeen public declarations in total (six `def`s, one `structure`, seven `lemma`s and three `theorem`s, counting the structure's projections through `Orientation`). The source file's header notice, reproduced below, travels with the code.

- **Upstream copyright and licence notice** (verbatim, MIT):

  ```text
  Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc).
  Copyright (c) 2026 Robert Leshner
  Permission is hereby granted, free of charge, to any person obtaining a copy of this
  software and associated documentation files (the "Software"), to deal in the Software
  without restriction, including without limitation the rights to use, copy, modify, merge,
  publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons
  to whom the Software is furnished to do so, subject to the following conditions:
  The above copyright notice and this permission notice shall be included in all copies or
  substantial portions of the Software.
  THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED,
  INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR
  PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE
  FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
  OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
  DEALINGS IN THE SOFTWARE.
  ```

- **What the module states.** For a finite simple graph `G` on a fintype `V` with decidable adjacency, `crossEdges G X Y` is the finset of ordered pairs `(x, y)` with `x ∈ X`, `y ∈ Y`, `G.Adj x y`; its cardinality is symmetric in the two sides (`crossEdges_symm`), is the double sum of the neighbour counts (`card_crossEdges_eq_sum`), and the degree sum over `X` counts the cut towards the whole vertex set (`sum_degree_eq_crossEdges_univ`); `sum_degree_partition` splits the degree sum over `S` into the edges inside `S`, the edges to `T`, and the edges to `V \ (S ∪ T)`. With `α β : ℕ` and `G.degree v ≤ α + β` everywhere, `lovaszA G α β S T = α * |S| + Σ_{v ∈ T} min (G.degree v) β - |crossEdges G S T|` and `lovaszA_ineq` bounds the two outgoing cut counts by `(α + β) * lovaszA G α β S T`. `component_card_ge_of_boundary_lt` states that a nonempty `C` with `G.degree v = D` on `C` and fewer than `D` cut edges leaving `C` has `D + 1 ≤ |C|`. Finally `Orientation G` is a loopless antisymmetric Boolean orientation of the adjacency relation, `outDeg`/`inDeg` count the oriented edges at a vertex, `outDeg_add_inDeg` recovers `G.degree`, `rev` reverses the orientation, `initial` orients every edge towards the larger label of `Fintype.equivFin`, and `exists_balanced_orientation` produces an orientation with `|outDeg v - inDeg v| ≤ 1` at every vertex, by strict decrease of the potential `Σ_v |outDeg v - inDeg v| ^ 2` along a flipped directed path.

- **Mathlib API used** (Mathlib v4.36.0, paths relative to `Mathlib/`): `SimpleGraph.fromRel` (`Combinatorics/SimpleGraph/Basic.lean:135`) with its `DecidableRel` instance (`…:146`), `SimpleGraph.degree` (`Combinatorics/SimpleGraph/Finite.lean:241`), `SimpleGraph.card_neighborFinset_eq_degree` (`…:244`), `SimpleGraph.neighborFinset` (`…:168`), `SimpleGraph.loopless` (`Combinatorics/SimpleGraph/Basic.lean`), `Finset.mem_neighborFinset`, `Finset.card_bij`, `Finset.card_eq_sum_ones`, `Finset.sum_filter`, `Finset.sum_product`, `Finset.filter_union`, `Finset.card_union_of_disjoint`, `Finset.disjoint_filter_filter`, `Finset.sum_subset`, `Finset.sum_lt_sum`, `Finset.card_erase_of_mem`, `Finset.add_sum_erase`, `Finset.mem_of_mem_erase`, `List.nodup_append`, `List.isChain_append`, `List.isChain_cons_cons`, `List.getLast?_singleton`, `List.append_of_mem`, `Option.some_injective`, `Relation.ReflTransGen`, `Int.natAbs_neg`, `sq_abs`, `Nat.strong_induction_on`, plus the tactics `simp`, `omega`, `linarith`, `nlinarith`, `ring`, `push_cast`, `zify`, `exact_mod_cast`, `Finset.card_bij`, `decide`. The module imports only `Mathlib`.

- **Relation to the nearest kits.** `OrderedGraphCrossingKit` counts crossings of an ordered-pair `Layout` and never mentions `SimpleGraph`; `BipartiteFourCycleKit` counts `C4`s in a binary relation on a finite set with its own `edgeCount`/`codegree`; `OddPerfectSigmaGraphKit`'s `strict_orientation` is a sign property of an Euler form on a σ-graph, not a `SimpleGraph.Orientation`. No other toolkit module uses the Mathlib finite-graph API, so there is no duplicate of `crossEdges`, `lovaszA`, `Orientation` or of any theorem above.

- **Verification evidence.** `GraphCrossEdgeKit.lean` and `GraphCrossEdgeKitDemo.lean` compile under the pinned Lean `4.36.0` + Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with **zero** compiler/linter warnings and zero errors. The pruned-tree `verify.py` run reports `RESULT: ALL CHECKS PASSED` and its axiom audit lists exactly `[propext, Classical.choice, Quot.sound]` for all declarations, both public and auxiliary; the module contains no `sorry`, `admit`, `axiom`, `unsafe` or `native_decide`. The repository offline gates `main_guard.py`, `check_tool_catalog.py`, `check_links.py` and the `tests/` unit suite all exit 0. Every public lemma and theorem of the kit has at least one worked numeric instance in the demo (`P3` on `Fin 3` with edges `{0,1}`, `{1,2}`; `K3` and `K4` the complete graphs on `Fin 3` and `Fin 4`; `C4` on `Fin 4` with edges `{0,1}`, `{1,2}`, `{2,3}`, `{3,0}`; `K3plus1` on `Fin 4` with the triangle on `{0,1,2}` and vertex `3` isolated).
