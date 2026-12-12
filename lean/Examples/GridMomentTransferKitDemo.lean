/- Copyright (c) 2026 Hao Wu (@thehowiewu). Released under Apache-2.0. -/
import GoldbachCircleToolkit.GridMomentTransferKit

open GoldbachCircleToolkit.ContinuousParseval
open GoldbachCircleToolkit.GridMomentTransfer

namespace GoldbachCircleToolkitExamples

/-- The translated block in issue #524. A squarefree modulus loses at most a
factor of two in the grid size, regardless of the starting exponent h. -/
theorem dyadicGridMomentDemo {q : ℕ} [NeZero q] (hq : Squarefree q)
    (h L k : ℕ) (β : ℝ) (w : ℕ → ℂ) (hsize : 2 * (k * 2 ^ L) < q) :
    (∑ u : ZMod q, ‖∑ j ∈ Finset.range L,
      w j * eChar (2 ^ j * (β + 2 ^ h * (u.val : ℝ) / q))‖ ^ (2 * k)) =
      q * ∫ t in (0 : ℝ)..1, ‖∑ j ∈ Finset.range L, w j * eChar (2 ^ j * t)‖ ^ (2 * k) := by
  have hg : q.gcd (2 ^ h) ≤ 2 := Nat.le_of_dvd (by decide)
    ((hq.squarefree_of_dvd (Nat.gcd_dvd_left q (2 ^ h))).isRadical
      h 2 (Nat.gcd_dvd_right q (2 ^ h)))
  have hb : k * 2 ^ L < q / q.gcd (2 ^ h) := by
    have : q.gcd (2 ^ h) * (k * 2 ^ L) < q :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hg) hsize
    conv_rhs at this => rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left q (2 ^ h))]
    exact Nat.lt_of_mul_lt_mul_left this
  have hD : ∀ i ∈ Finset.range L, ∀ j ∈ Finset.range L,
      ((2 : ℤ) ^ i - 2 ^ j).natAbs ≤ 2 ^ L := by
    intro i hi j hj
    have hle (r : ℕ) (hr : r ∈ Finset.range L) :
        0 ≤ (2 : ℤ) ^ r ∧ (2 : ℤ) ^ r ≤ ↑((2 : ℕ) ^ L) := by
      push_cast
      exact ⟨by positivity, pow_le_pow_right₀ (by decide) (Finset.mem_range.mp hr).le⟩
    obtain ⟨hi₀, hi₁⟩ := hle i hi
    obtain ⟨hj₀, hj₁⟩ := hle j hj
    omega
  simpa only [Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] using
    grid_even_moment_eq_integral (Finset.range L) (fun j => 2 ^ j) w β (2 ^ h) k hD hb

end GoldbachCircleToolkitExamples
