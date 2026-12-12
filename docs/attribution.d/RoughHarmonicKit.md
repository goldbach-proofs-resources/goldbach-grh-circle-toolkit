# RoughHarmonicKit

Original Lean formalization contributed by githubofhuo with OpenAI GPT-6
and Codex CLI 0.177.3. Distributed under the [Apache License 2.0](../../LICENSE).

An integer with no prime factors at most `s` is coprime to every positive
integer up to `s`. This makes the multiplication map in `rough_mul_injective`
injective. The proof of `rough_mul_harmonic` sums the reciprocals of the
distinct products. Comparing consecutive blocks of a harmonic sum gives
`harmonic_mul` and the power bound in `rough_reciprocal_pow`.

The [example](../../lean/Examples/RoughHarmonicKitDemo.lean) bounds the sum of
reciprocals of primes in a power interval. The module depends only on Mathlib
and introduces no additional axioms.
