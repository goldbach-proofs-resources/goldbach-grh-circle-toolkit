# SmoothDensityKit

Original Lean formalization contributed by githubofhuo with OpenAI GPT-6
and Codex CLI 0.177.3. Distributed under the [Apache License 2.0](../../LICENSE).

The proof uses the classical identity that the von Mangoldt function sums
to log n over the divisors of n. For s at least 16, the sum of Λ(d)/d
over d at most s with d⁸ greater than s is at least (log s)/8.
Counting multiples inside the smooth set gives an induction on the
largest allowed value of X⁸. Each step increases the exponent of s by one.

The bound in `smooth_density` holds for every natural exponent r and every
X at most sʳ, including the zero cases. The constant is deliberately coarse.
The [example](../../lean/Examples/SmoothDensityKitDemo.lean) specializes
the result to a square root cutoff. The module uses only Mathlib.
