/- Copyright (c) 2026 hoot22. Released under Apache-2.0; see LICENSE. -/
import GoldbachCircleToolkit.BinaryLayerFourierKit

namespace GoldbachCircleToolkitExamples
open Finset GoldbachCircleToolkit.BinaryLayerFourier

/-- The complete central layer on nine-bit blocks, with a nontrivial affine
    permutation modulo the composite 15. The offset and target are arbitrary. -/
theorem affineLayerModFifteenDemo (t c z : ℕ) :
    |(15 : ℝ) * affineCount (18 * t) (9 * t) 15 8 c z - ↑((18 * t).choose (9 * t))| ≤
      14 * (2 : ℝ) ^ (18 * t) * (7 / 8) ^ (2 * t) := by
  have h := discrepancy (m := 15) (k := 4) (a := 8) (n := 18 * t) (r := 9 * t)
    (by decide) (by decide) (by decide) (by omega) (2 * t) (by omega) c z
  norm_num only [Nat.cast_ofNat, show (15 : ℝ) - 1 = 14 by norm_num] at h
  exact h

/-- No orientation or root of unity has to be supplied by the caller. -/
theorem centralFourierGridDemo (j : ℕ) :
    ∃ v : ℂ, IsPrimitiveRoot v (4 ^ j) ∧
      (∑ a ∈ range (4 ^ j), ‖layerSum (2 * j) j (v ^ a)‖) ≤ (4 * (37 / 20 : ℝ)) ^ j := by
  obtain ⟨v, hv, hi⟩ := orientedGrid j
  exact ⟨v, hv, gridLayer (hv.norm'_eq_one (by positivity)) j j (by omega) hi⟩

/-- Sample an odd-length word on the shorter grid. Here the kernel budget
    is proved exactly rather than left as a spacing hypothesis. -/
theorem extraBitSamplingDemo (j : ℕ) :
    ∃ v : ℂ, IsPrimitiveRoot v (4 ^ j) ∧
      (∑ i ∈ range (4 ^ j), ‖layerSum (2 * j + 1) j (v ^ i)‖) ≤
        2 * (4 * (37 / 20 : ℝ)) ^ j := by
  obtain ⟨v, hv, hi⟩ := orientedGrid j
  have pm : 0 < (4 : ℕ) ^ j := by positivity
  have rows (a : ℕ) (ha : a ∈ range (4 ^ j)) :
      ∑ i ∈ range (4 ^ j), ‖gridKernel (4 ^ j) (v ^ i) (v ^ a)‖ ≤ (↑(4 ^ j : ℕ) : ℝ) := by
    rw [sum_eq_single_of_mem a ha]
    · simp [gridKernel_eq pm hv]
    · intro i hmem hne
      rw [gridKernel_eq pm hv, Nat.mod_eq_of_lt (mem_range.mp hmem),
        Nat.mod_eq_of_lt (mem_range.mp ha), ite_eq_right hne, norm_zero]
  have h := sample _ (fun i => v ^ i) (fun i _ => by rw [norm_pow, hv.norm'_eq_one pm.ne', one_pow])
    j 1 j (by omega) hv hi (by positivity) rows
  refine ⟨v, hv, ?_⟩
  rw [pow_one, mul_comm _ (↑(4 ^ j : ℕ) : ℝ)] at h
  exact le_of_mul_le_mul_left h (by positivity)

end GoldbachCircleToolkitExamples
