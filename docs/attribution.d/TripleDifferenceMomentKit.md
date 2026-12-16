# TripleDifferenceMomentKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Statement

Take finite sets A, B and T of integers. From the triples (z,p,q) with
z in B and distinct p,q in A, choose any family E. Denote by w(t) the
number of its members with p + q − z = t. Assume that

- for each nonzero shift, at most K ordered pairs in A have this
  difference, and likewise in B,
- at each t, specifying any one coordinate leaves at most D triples,
- K and D are at least one.

Let r(d) count ordered quadruples of **four distinct** elements of A
with p + q − u − v = d. Take U ≥ max(|A|, |B|) with

    ∑ r(d)⁴ ≤ U⁴,     d ∈ ((B − B) ∪ (T − T)) ∖ {0}.

Then `Bounds.fourth` gives

    ∑ w(t)⁴ ≤ harmonic(|T|) (7 K D² |B| U)²,     t ∈ T.

`Bounds.tail` gives |V| r⁴ ≤ (7 K D² |B| U)² whenever V ⊆ T and
w(t) ≥ r ≥ 0 throughout V. There is no harmonic factor at a single
threshold. The theorem `matching` takes D = 1 when each coordinate
determines the triple within each target separately.

## Counting the two kinds of pairs

Restrict to targets in a nonempty V ⊆ T. Put h = |V|, b = |B| and
J = ∑ w(t) over V. Compare two bounds for J².

For h ≥ b, group pairs of triples by their common target.
Equal first coordinates or a shared endpoint cost at most 5 D J
pairs. Otherwise the endpoints determine a nonzero difference of
first coordinates, which can be realized at most K ways. The sum of
r(d) over nonzero differences of B is at most b^(3/2) U.

For h ≤ b, group pairs of triples by their common first coordinate.
At each nonzero target difference d let M(d) count such pairs with
four distinct endpoints and let h(d) count representations of d in
V − V. Two distinct pairs counted by M(d) with the same four endpoints
determine a nonzero difference of first coordinates from their four
targets. Counting these repetitions and applying Cauchy–Schwarz gives

    M(d)² ≤ r(d) (M(d) + K D² h(d)²).

Since ∑ h(d) r(d) ≤ h² U and h ≤ U, summing gives
∑ M(d) ≤ 2 K D h^(3/2) U. Equal targets and shared endpoints are
estimated separately. Both arguments yield the bound

    J² ≤ 7 K D² b U h^(3/2).

The [example](../../lean/Examples/TripleDifferenceMomentKitDemo.lean)
uses all triples with p < q when A and B are Sidon sets with disjoint
nonzero difference sets.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.177.4. The contributor authorized submission. Compilation and
axiom checks are automated on Lean 4.36.0. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
