# PopularSumGraphKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Setting and conclusions

Let D and H be finite subsets of an abelian group. Declare x and y in
D adjacent when x + y lies in H, counting a loop once. Suppose every
vertex has at least j neighbours, with j positive. Write d = |D| and
h = |H|. For each v we construct a subset Kᵥ of its neighbours.

- `kept_many` places each x in at least j/2 of the sets Kᵥ.
- `expansion` finds a nonempty Y ⊆ D for each v such that
  j⁵ |Kᵥ + Y| ≤ 8 d² h³ |Y|.
- `growth` bounds |mX − nX| by d (8 d² h³ / j⁵)^(m+n) for all
  X ⊆ Kᵥ and all nonnegative integers m and n.
- `retain_sample` applies to a sample of vertices with arbitrary
  repetitions. One of the sets Kᵥ captures at least a fraction
  j/(2d) of the sample.

## Counting argument

For each x, call u exceptional when x and u have fewer than j³/(4d²)
common neighbours. Summing over v adjacent to x counts each such u
fewer than j³/(4d²) times. Keep x at v if at most j²/(2d) neighbours
of v are exceptional for x. This proves the pointwise coverage.

Let w(y) be the positive part of the number of common neighbours of
v and y minus the integer part of j²/(2d). These weights sum to at
least j²/2. For every retained x there are at least w(y) j³/(4d²)
paths x,r,u,y of length three. Each path yields the triple of edge
sums (x+r,r+u,u+y) in H³, with alternating sum x+y. For fixed endpoints
this triple determines the path.

Apply `level_expansion` to the weights and the multiplicities of
alternating sums in H³. Summing over integer thresholds gives a
single nonempty level set Y with the claimed expansion bound. The
last step uses Mathlib's Plünnecke–Ruzsa inequality.

The [examples](../../lean/Examples/PopularSumGraphKitDemo.lean) treat
an arbitrary sample and the set of values x + y − z.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.177.4. The contributor authorized submission. Compilation and
axiom checks are automated on Lean 4.36.0. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
