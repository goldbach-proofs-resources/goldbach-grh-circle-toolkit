# TaylorClassBoundKit

Original Lean formalization by catouse, contributed under Apache-2.0.

Fix an integer polynomial P of positive degree d and an integer q ≥ 1.
Write P(x + qT) = b₀ + b₁ T + ⋯ + b_d T^d. Consider integers x
admitting an integer relation ∑ wᵢ bᵢ = 0 with w₀ coprime to q.
The other weights are unrestricted, and the weights may vary with x.
By `class_bound` these points occupy at most d^ω(q) classes modulo q,
where ω(q) counts the distinct prime factors.

## Local test

For every prime p dividing q, require every power of p dividing all
bᵢ with i ≥ 1 to divide b₀. The forward implication is `of_relation`.
For the converse in `admissible_iff_relation`, take the gcd of the
positive-degree coefficients. Its part supported on the primes of q
divides the constant coefficient. The remaining factor serves as a
unit weight modulo q, and Bézout coefficients give the relation.

## Counting classes

For q = p^k, choose a point x whose value P(x) is divisible by the
largest possible powers of p among the given points. This also works
when P(x) is zero. Divide P(X) − P(x) by X − x to obtain Q. For a
point y outside the class of x, the exponent of p in y − x is less
than k. Induction on the exponent in the local test shows that Q
satisfies that test at y. Induction on the degree now bounds the
number of classes. Reduction to prime powers and combination of
coprime moduli give the stated bound.

The [examples](../../lean/Examples/TaylorClassBoundKitDemo.lean)
attain the bound for X(X − 1) modulo 5 using two different relations.
They also exhibit a root of X² modulo 9 that fails the local test.

## Provenance and checks

The proof uses elementary polynomial division, integer divisibility
and the gcd identity. No external proof code was adapted. The module
uses only Mathlib. Generated with OpenAI GPT-6 in Codex 0.177.4.
The contributor authorized submission. Compilation and axiom checks
are automated on Lean 4.36.0. Only `propext`, `Classical.choice`
and `Quot.sound` are allowed. No manual proof review is claimed.
