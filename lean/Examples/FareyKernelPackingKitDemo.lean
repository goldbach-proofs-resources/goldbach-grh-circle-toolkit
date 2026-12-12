/- Copyright (c) 2026 Hao Wu (@thehowiewu). Released under Apache-2.0. -/
import GoldbachCircleToolkit.FareyKernelPackingKit

open Finset GoldbachCircleToolkit.FareyKernelPacking

namespace GoldbachCircleToolkitExamples

/-- A full interval of denominators with reciprocal weights. Only the sum
of individual squared kernels can contribute beyond the logarithmic term. -/
theorem fareyReciprocalPacketDemo (Q R X : ℕ) (hR : 0 < R) (x : ℝ) :
    ‖packet (Ioc Q R) (fun q => (q : ℂ)⁻¹) X x‖ ^ 2 ≤
      2 * (4 * R * Real.log (2 * (R : ℝ) ^ 2)) ^ 2 +
      2 * ∑ q ∈ Ioc Q R, ∑ u ∈ reduced q,
        (‖sharpKernel X (x - (u : ℝ) / q)‖ / q) ^ 2 := by
  have hs (q : ℕ) (hq : q ∈ Ioc Q R) : 0 < q ∧ q ≤ R :=
    ⟨(Nat.zero_le Q).trans_lt (mem_Ioc.mp hq).1, (mem_Ioc.mp hq).2⟩
  have hc (q : ℕ) (hq : q ∈ Ioc Q R) : ‖(q : ℂ)⁻¹‖ * q ≤ 1 := by
    have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hs q hq).1.ne'
    rw [norm_inv, Complex.norm_natCast, inv_mul_cancel₀ hq']
  simpa only [mul_one, inv_mul_eq_div, norm_div, Complex.norm_natCast] using
    packet_sq_le (Ioc Q R) hR hs (fun q => (q : ℂ)⁻¹) zero_le_one hc X x

end GoldbachCircleToolkitExamples
