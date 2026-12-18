# RestrictedFourSumKit

Original Lean formalization by catouse, contributed under Apache-2.0.

Let f label the members of a finite set A by elements of an additive
commutative group. Different indices may have the same label. Write E(A)
for the number of ordered pairs of triples from A with equal sums of labels.
For a finite set H of group elements, let M count ordered quadruples in
A × B × C × D whose first two labels sum to their last two plus a member
of H. The results include

```text
M⁶ ≤ E(A) E(B) E(C) E(D) |H|⁴
M³ ≤ E(A)² |H|²                      when all four sets are A
k³ |H| ≤ E(A)²                       when each target has at least k
                                      representations on A.
```

The [examples](../../lean/Examples/RestrictedFourSumKitDemo.lean) specialize
the second inequality to cyclic groups and verify equality for constant
labels and H = {0}.

## Proof

All counts are natural numbers. Cauchy–Schwarz first bounds M² by the
product of a mixed triple energy and the collision count Z of f(d) + h
on D × H. Reordering the six variables in two equal triples and applying
Cauchy–Schwarz gives the three-set energy bound. For the second factor,
let Q count collisions of f(d) − f(d′) + h on D × D × H. Regrouping by a
target and applying Cauchy–Schwarz gives Z² ≤ Q |H| and
Q² ≤ |H|² E(D) Z. Thus Z³ ≤ E(D) |H|⁴, including the case Z = 0.
Multiplication and grouping by targets give the displayed inequalities.

## Dependencies and checks

The module uses Mathlib and the definition `collisionCount` from
[PolynomialMomentBarrierKit](../../lean/GoldbachCircleToolkit/PolynomialMomentBarrierKit.lean).
All other steps use finite sums, rearrangements and inequalities.

Generated with OpenAI GPT-6 in Codex 0.177.4. The contributor authorized
submission. Lean 4.36.0 compilation and axiom checks are automated.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
