# SquareDivisorPackingKit

Original Lean formalization contributed by githubofhuo with OpenAI GPT-6
via Codex. Distributed under the [Apache License 2.0](../../LICENSE).

For each positive integer `n ≤ N` in the family, choose one `q > z ≥ 1`
such that `q * q` divides `n`. Write `r = n / (q * q)`. The lemma
`square_slot` places `N / q + r` in the interval `(N / q, N / (q - 1)]`
using integer division. These intervals are disjoint, so the assigned
integer determines both `q` and `r`. The theorem `square_packing` uses this
injection to bound the size of the family by `N / z`.

The [example](../../lean/Examples/SquareDivisorPackingKitDemo.lean) applies
the bound to all integers in `[1, N]` divisible by at least one such square.
The module depends only on Mathlib and introduces no additional axioms.
