# SmoothMoebiusKit

Original Lean formalization contributed by githubofhuo, generated with OpenAI GPT-6
using Codex CLI 0.177.3. Distributed under the [Apache License 2.0](../../LICENSE).

The argument uses Mathlib's multiplicative Euler product over the prime factors of
an integer. Restricting Möbius inversion to rough divisors gives the smoothness
indicator in `rough_divisor_sum`. Summing over the interval gives `smooth_count`.
The two bounds in `smooth_error` count the nondivisors of each Möbius sign separately.
The corollary `rough_reciprocal_lower` discards the nonnegative count of smooth numbers.

The [worked example](../../lean/Examples/SmoothMoebiusKitDemo.lean) specializes the
identity to `1 ≤ Y ≤ s²`, where all nonunit rough integers in the interval are prime.
The module depends only on Mathlib and introduces no additional axioms.
