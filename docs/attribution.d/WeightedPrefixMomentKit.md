# WeightedPrefixMomentKit

Original Lean formalization contributed by githubofhuo with OpenAI GPT-6
via Codex CLI 0.177.3. Distributed under the [Apache License 2.0](../../LICENSE).

The [module](../../lean/GoldbachCircleToolkit/WeightedPrefixMomentKit.lean)
works with nonnegative real weights on a finite set in any linear order.
For each point `a`, let `u a` bound the total weight through `a`, including
the weight at `a` itself. Assume each `u a` is at most a common bound
`T ≥ 0`. The bounds may vary without being monotone.

Write `W` for the total weight. For every natural number `k`,
`weighted_moment_with_remainder` proves both `W ≤ T` and

```text
(k + 1) ∑ a, w a · (T - u a)^k ≤ T^(k + 1) - (T - W)^(k + 1).
```

The proof inserts the largest point last. If this point has weight `x`
and the unused weight after insertion is `y`, then `power_increment`
bounds `(k + 1) · x · y^k` by `(x + y)^(k + 1) - y^(k + 1)`.
The differences telescope. The theorem `weighted_moment_le` drops the
nonnegative remainder `(T - W)^(k + 1)`.

The [example](../../lean/Examples/WeightedPrefixMomentKitDemo.lean) takes
`T = W` and uses the actual prefix sums for `u`. It expresses each
difference `T - u a` as the total weight strictly after `a`.
