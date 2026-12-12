/-
Copyright (c) 2026 21dora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Discrete summation by parts (Abel transformation).

For sequences `a b : ℕ → R` in a commutative ring,

  `∑_{k<n} a k * (b (k+1) - b k) = a n * b n - a 0 * b 0 - ∑_{k<n} (a (k+1) - a k) * b (k+1)`,

which is the discrete analogue of integration by parts and the workhorse of every partial
summation / Abel-summation argument in analytic number theory. The file also records the
`n+1`-indexed variant using `Finset.range (n+1)`.
-/
import Mathlib

namespace GoldbachCircleToolkit.AbelSummation

/-- **Discrete summation by parts.** For sequences in a commutative ring,
`∑_{k<n} a k * (b (k+1) - b k) = a n * b n - a 0 * b 0 - ∑_{k<n} (a (k+1) - a k) * b (k+1)`. -/
theorem sum_range_mul_sub {R : Type*} [CommRing R] (a b : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range n, a k * (b (k + 1) - b k)
      = a n * b n - a 0 * b 0
        - ∑ k ∈ Finset.range n, (a (k + 1) - a k) * b (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ k ∈ Finset.range (n + 1), a k * (b (k + 1) - b k)
        = (∑ k ∈ Finset.range n, a k * (b (k + 1) - b k))
          + a n * (b (n + 1) - b n) :=
      Finset.sum_range_succ _ _
    have h2 : ∑ k ∈ Finset.range (n + 1), (a (k + 1) - a k) * b (k + 1)
        = (∑ k ∈ Finset.range n, (a (k + 1) - a k) * b (k + 1))
          + (a (n + 1) - a n) * b (n + 1) :=
      Finset.sum_range_succ _ _
    rw [h1, ih, h2]
    ring

/-- The `range (n+1)`-indexed form of discrete summation by parts. -/
theorem sum_range_succ_mul_sub {R : Type*} [CommRing R] (a b : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), a k * (b (k + 1) - b k)
      = a (n + 1) * b (n + 1) - a 0 * b 0
        - ∑ k ∈ Finset.range (n + 1), (a (k + 1) - a k) * b (k + 1) := by
  induction n with
  | zero =>
    simp
    ring
  | succ n ih =>
    have h1 : ∑ k ∈ Finset.range (n + 1 + 1), a k * (b (k + 1) - b k)
        = (∑ k ∈ Finset.range (n + 1), a k * (b (k + 1) - b k))
          + a (n + 1) * (b (n + 1 + 1) - b (n + 1)) :=
      Finset.sum_range_succ _ _
    have h2 : ∑ k ∈ Finset.range (n + 1 + 1), (a (k + 1) - a k) * b (k + 1)
        = (∑ k ∈ Finset.range (n + 1), (a (k + 1) - a k) * b (k + 1))
          + (a (n + 1 + 1) - a (n + 1)) * b (n + 1 + 1) :=
      Finset.sum_range_succ _ _
    rw [h1, ih, h2]
    ring

/-- The rearranged form: the `Δa · b` sum in terms of the `a · Δb` sum. -/
theorem sum_range_sub_mul_comm {R : Type*} [CommRing R] (a b : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range n, (a (k + 1) - a k) * b (k + 1)
      = a n * b n - a 0 * b 0
        - ∑ k ∈ Finset.range n, a k * (b (k + 1) - b k) := by
  rw [sum_range_mul_sub]
  ring

end GoldbachCircleToolkit.AbelSummation
