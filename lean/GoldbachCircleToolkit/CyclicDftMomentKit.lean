import GoldbachCircleToolkit.CyclicDftMaskKit
import Mathlib.Analysis.MeanInequalities

/- Copyright (c) 2026 rikosellic. Released under Apache-2.0. -/

/-!
# Lower bounds for moments of a masked cyclic Fourier transform

For the unnormalized discrete Fourier transform, Parseval determines the
energy left after deleting an arbitrary set of frequencies. The power mean
inequality converts that energy into a lower bound for every real moment
of order at least two. The product form also covers an empty complement.
-/

open Finset ZMod

namespace GoldbachCircleToolkit.CyclicDftMoment

variable {m : ℕ} [NeZero m]

/-- A lower bound on the moment of order p outside the frequency set H.
The left side uses only the input energy and the coefficients on H. -/
theorem complement_moment (f : ZMod m → ℂ) (H : Finset (ZMod m))
    {p : ℝ} (hp : 2 ≤ p) :
    ((m : ℝ) * (∑ x, ‖f x‖ ^ 2) - ∑ k ∈ H, ‖dft f k‖ ^ 2) ^ (p / 2) ≤
      ((Hᶜ.card : ℝ) ^ (p / 2 - 1)) * ∑ k ∈ Hᶜ, ‖dft f k‖ ^ p := by
  have henergy : (m : ℝ) * (∑ x, ‖f x‖ ^ 2) - (∑ k ∈ H, ‖dft f k‖ ^ 2) =
      ∑ k ∈ Hᶜ, ‖dft f k‖ ^ 2 := by
    rw [← CyclicDftMask.parseval, sub_eq_iff_eq_add, add_comm, sum_add_sum_compl]
  rw [henergy]
  have hpow (k : ZMod m) : (‖dft f k‖ ^ 2) ^ (p / 2) = ‖dft f k‖ ^ p := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    norm_num
    rw [show 2 * (p / 2) = p by ring]
  simpa only [hpow] using Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Hᶜ
    (f := fun k => ‖dft f k‖ ^ 2) (show 1 ≤ p / 2 by linarith) (fun k _ => sq_nonneg _)

end GoldbachCircleToolkit.CyclicDftMoment
