import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring.Basic

/-!
# Multiplicative twists of finite Fourier polynomials

`F_mul` expresses a twist in terms of prefix sums. The difference formula
`F_mul_sub` uses only tails and needs no division by `z - 1`.

Independent Mathlib implementation with OpenAI Codex assistance.
Released under Apache-2.0.
-/

namespace GoldbachCircleToolkit.FiniteFourierTwistKit

open Finset

variable {R : Type*} [CommRing R] (a : ℕ → R) (N : ℕ) (u z : R)

/-- The finite Fourier polynomial on the half-open interval `0 ≤ j < N`. -/
def F : R := ∑ j ∈ range N, a j * u ^ j

/-- Extending the prefix by one index adds a single monomial. -/
theorem F_succ : F a (N + 1) u = F a N u + a N * u ^ N :=
  sum_range_succ (fun j => a j * u ^ j) N

/-- Summation by parts for a multiplicative twist, including the empty sum. -/
theorem F_mul :
    F a N (u * z) = z ^ N * F a N u +
      (1 - z) * ∑ k ∈ range N, z ^ k * F a (k + 1) u := by
  induction N with
  | zero => simp [F]
  | succ N ih =>
    rw [F_succ, ih, sum_range_succ, F_succ, mul_pow, pow_succ]
    ring1

/-- The difference factors through `z - 1` with a weighted sum of tails. -/
theorem F_mul_sub :
    F a N (u * z) - F a N u =
      (z - 1) * ∑ k ∈ range N, z ^ k * (F a N u - F a (k + 1) u) := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, mul_sub, ← mul_assoc, mul_geom_sum, F_mul]
  ring1

end GoldbachCircleToolkit.FiniteFourierTwistKit
