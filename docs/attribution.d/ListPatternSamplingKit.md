# ListPatternSamplingKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Statement

Let H be a finite directed graph without loops, C a finite set of labels,
and Aᵢ ⊆ C the list of allowed labels for vertex i. Assume that
|Aᵢ||Aⱼ| ≥ k > 0 on every directed edge. Each index z in a nonempty
finite set Z has a nonnegative defect D_z on ordered pairs of labels.
For nonnegative parameters p, r, s assume

    s r p |H| ∑_{z ∈ Z} ∑_{y ∈ C × C} D_z(y) ≤ k |Z|.

Write Q for the set of all list labellings. There is G ⊆ Q satisfying
s |Q ∖ G| ≤ |Q|. For every F ⊆ G one can choose W ⊆ Z with
r |Z ∖ W| ≤ |F| |Z|. For every labelling x ∈ F and every z ∈ W,
each edge (i,j) satisfies p D_z(xᵢ,xⱼ) < 1.

## Proof

An involution exchanges two coordinates with a spare ordered pair.
This gives the exact two-coordinate sum, including the empty-list
case. Summing over edges bounds the total weighted defect. Count
each failed index once, discard labellings with too many failures,
and bound the union of failures within any later batch.

The [example](../../lean/Examples/ListPatternSamplingKitDemo.lean)
uses missing edges of a family of directed graphs. All labellings
in the chosen batch give homomorphisms to the same surviving graphs.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.177.4. The contributor authorized submission. Compilation and
axiom checks are automated on Lean 4.36.0. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
