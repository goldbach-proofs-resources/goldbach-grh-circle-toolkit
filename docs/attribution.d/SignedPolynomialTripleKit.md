# SignedPolynomialTripleKit

Original Lean formalization by catouse, contributed under Apache-2.0.

For an integer polynomial P of degree d at least two, fix two integers s
and t. Consider an arbitrary finite set of ordered integer triples with

```text
a + b − c = s
P(a) + P(b) − P(c) = t
a ≠ c and b ≠ c.
```

Both exclusions matter. For example, when a equals c the two equations
reduce to b = s and P(b) = t, leaving a free.

## Bounds

Write z = t − P(s). If z is nonzero, `card_le_of_ne` gives at most
2(d − 1) τ(|z|) triples, where τ counts positive divisors. Signs and
magnitudes are unrestricted. Indeed, s − b = a − c divides both
P(a) − P(c) and P(s) − P(b), and hence divides z. Once b is chosen,
the difference polynomial P(X + s − b) − P(X) has degree d − 1.
Its value at c determines a root condition, and c determines a.

When z is zero, `bounded_of_eq` gives a constant depending only on P
if a and b are nonnegative. The proof of `pair_rigidity` works over
rational midpoints. Multiply P by its leading coefficient. Every Hasse
derivative through degree d is eventually positive. At a sufficiently
large midpoint m the symmetric sum at m + x and m − x is strictly
increasing in |x|, since all the odd terms cancel and the quadratic
coefficient is positive. Thus a + b must be bounded for any solution
satisfying the two exclusions.

For 0 ≤ a, b ≤ N and −N ≤ c ≤ N, `card_le_rpow` gives at most
L(P, ε) N^ε triples for every positive ε and N ≥ 1. This includes
both residual cases. The [cubic examples](../../lean/Examples/SignedPolynomialTripleKitDemo.lean)
apply the bound to a filtered box, give a divisor estimate with
coefficient four, and verify a solution with zero residual.

## Dependencies and checks

The module uses Mathlib, the divisor estimate `divisor_card_le_rpow` from
[ArithmeticDivisorConstantsKit](../../lean/GoldbachCircleToolkit/ArithmeticDivisorConstantsKit.lean),
and `poly_diff_shift_natDegree` and `poly_eval_eq_card_le` from
[PolynomialEnergyKit](../../lean/GoldbachCircleToolkit/PolynomialEnergyKit.lean).
The new argument combines these existing results with a separate
large-sum rigidity proof. The two signs on the first inputs and the
minus sign on the third are essential to the divisor argument.

Generated with OpenAI GPT-6 in Codex 0.177.4. The contributor authorized
submission. Lean 4.36.0 compilation and axiom checks are automated.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
