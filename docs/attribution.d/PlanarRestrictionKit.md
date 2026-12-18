# PlanarRestrictionKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Statement

Let A be a finite set of natural numbers. Its width H is one plus the
diameter, with width zero assigned to the empty set. For f mapping A to
an abelian group, let E count pairs of ordered triples of elements of A
with equal f(x) + f(y) − f(z). Exchanging the negative entries turns
this into the count for ordinary triple sums.

For every ρ > 0 the main bound is

```text
E ≤ C(K, ρ) H^ρ |A|³.
```

The theorem `sixth` assumes only a separation property for collisions.
If B and D are ordered with gap a > 0 and two triples in B × D × B
collide, then the two D entries must be within K width(B)² / a.

The theorem `rounded` proves the same estimate for f(x) = (x, k(x))
with |k(x) − F(x)| ≤ 1 and assigned slopes g satisfying

```text
(x−y)² ≤ F(x) − F(y) − g(y)(x−y) ≤ K (x−y)².
```

The inequalities need hold only on the given finite set.
The [examples](../../lean/Examples/PlanarRestrictionKitDemo.lean)
include arbitrary linear terms and the integer part of x² + u x³
on 0 ≤ x ≤ H when u ≥ 0 and uH ≤ 1.

## Proof

The proof selects a subset maximizing the normalized sixth moment.
For two separated pieces, a collision localizes one coordinate on a
scale quadratic in the opposite interval length. Switching the pieces
and applying Cauchy–Schwarz iterates this gain. A partition into nearby
and separated inputs bounds the diameter of any maximizing set.
`MixedAdditiveEnergyKit` supplies the finite coincidence inequality.

The scale iteration is inspired by [Li on decoupling for the parabola](https://arxiv.org/abs/1805.10551)
and [Guo, Li, Yung and Zorin-Kranich on the moment curve](https://arxiv.org/abs/1912.09798).
The Lean argument uses only finite-set counts and inequalities.
No external proof code was adapted.

## Provenance and checks

Generated with OpenAI GPT-6 in Codex 0.177.4. The contributor authorized
submission. Compilation and axiom checks are automated on Lean 4.36.0.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
