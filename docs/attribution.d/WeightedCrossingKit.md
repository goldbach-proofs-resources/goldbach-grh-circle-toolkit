# WeightedCrossingKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Statement

Use two linearly ordered sets for horizontal and vertical coordinates.
Arcs run strictly to the right. Arcs leaving a common vertex have a
rank giving their strict vertical order up to and including the earlier
destination. Arcs from distinct sources may touch. A vertex may lie in
the interior of an arc. No interpolation or continuity is assumed.

Let B contain at least one orientation of each pair of arcs whose
heights have strict comparisons in opposite directions on their common
interval. Give each vertex a weight w(v) between zero and one. Then

```text
∑ over arcs e of w(src e) w(dst e)
    ≤ 3 ∑ over vertices v of w(v)
      + ∑ over pairs p in B of ∏ over distinct endpoints v of p of w(v).
```

For a constant probability s each pair with four distinct ends thus
contributes s⁴. The [demo](../../lean/Examples/WeightedCrossingKitDemo.lean)
also treats a horizontal arc through an interior vertex.

## Proof and relation to existing tools

Charge each gap between consecutive outgoing arcs to the first
vertex between them, with one bit recording equality with the
lower height. Without reversals this determines the source and both
arcs. The resulting bound is 3|V|. Remove one arc per listed
obstruction to apply it, then sum over independent retentions of all
vertices. Shared vertices contribute just once.

[OrderedGraphCrossingKit](../../lean/GoldbachCircleToolkit/OrderedGraphCrossingKit.lean)
uses strict comparisons at interior vertices and a uniform sampling
bound. The present proof handles interior equality and repeated
horizontal coordinates and allows a separate probability per vertex.
The general sampling idea follows [Székely's crossing-number method](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/crossing-numbers-and-hard-erdos-problems-in-discrete-geometry/974E3476F873F697873149A883F852B6).

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.177.4. The contributor authorized submission. Compilation and
axiom checks are automated on Lean 4.36.0. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
