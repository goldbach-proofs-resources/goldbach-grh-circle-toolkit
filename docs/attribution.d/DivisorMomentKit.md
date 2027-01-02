# DivisorMomentKit

Original Lean formalization by githubofhuo with OpenAI GPT-6 via Codex CLI
0.177.3. Distributed under the [Apache License 2.0](../../LICENSE).
The [module](../../lean/GoldbachCircleToolkit/DivisorMomentKit.lean) uses
only Mathlib. The proofs require no additional axioms.

Write `τ(n)` for the number of positive divisors of `n`. The theorem
`moment_le` gives a bound for all natural numbers `N` and `k`.

```text
∑_{1 ≤ n ≤ N} τ(n)^k / n ≤ (1 + log N)^(2^k)
```

For the induction step, count a divisor `d` of `n` by the pair `(d, n/d)`.
The inequality `τ(ab) ≤ τ(a)τ(b)` holds even when the factors have
common divisors. The weight `1/n` splits exactly into `1/d` times
`1/(n/d)`. Extending the sum over pairs to the square gives
`moment_succ_le_sq`. The base case uses Mathlib’s `harmonic_le_one_add_log`.
The induction applies `Nat.divisors_mul` and `Finset.card_mul_le` directly,
as in wuyichao71’s [interval energy module](../../lean/GoldbachCircleToolkit/IntervalMultiplicativeEnergyKit.lean).
This keeps the module independent of the larger energy and Weyl toolkits.

The [example](../../lean/Examples/DivisorMomentKitDemo.lean) restricts
the sum to integers with at least a given number of divisors. It bounds
their total reciprocal weight for any choice of moment order.
