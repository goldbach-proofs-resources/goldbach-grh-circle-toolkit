# DyadicTotientMomentKit

ftxj contributed the [module](../../lean/GoldbachCircleToolkit/DyadicTotientMomentKit.lean) and [examples](../../lean/Examples/DyadicTotientMomentKitDemo.lean) under Apache-2.0. OpenAI Codex (GPT-6) assisted with the Lean implementation and checks.

This is an original Lean formalization of a multiplicative-order argument. It uses Mathlib's Chebyshev bound and Euler totient formula. It introduces no additional axioms. For background on the role of multiplicative orders in sums involving powers of two, see [On the almost Goldbach problem of Linnik](https://www.numdam.org/article/JTNB_1999__11_1_133_0.pdf#page=9).

The theorem `combined_count` bounds the two signs together when the order of 2 modulo an odd integer greater than 1 is odd. The theorem `totient_second_moment` bounds the mean square of the ratio of a positive integer to its totient over the indicated shifts, uniformly in the center. Its constant is existential.
