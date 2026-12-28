/-
Copyright (c) 2026 dhw1225. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.GeometricSumBoundKit
import GoldbachCircleToolkit.FourDimPolarConvKit

/-!
# Worked examples for `FourDimPolarConvKit`

End-to-end demonstrations of 4D torus convolution (`conv4_dft`), Plancherel (`parseval4`),
exact angular-wrapping-invariant polar-log cell volume ratios (`cellVol_ratio`),
high-frequency `J = 2` angular jitter (`jitter1D_high_freq`), and the 2nd-moment Cauchy
mid-frequency multiplier bound (`mid_freq_multiplier_bound`).
-/

namespace GoldbachCircleToolkitExamples

open Finset
open scoped Classical BigOperators
open GoldbachCircleToolkit.FourDimPolarConv

/-- On the 4D torus `(ZMod m₀)^4`, cyclic convolution diagonalizes under `dft4` and
    satisfies the exact Plancherel energy identity. -/
theorem fourDimPolarConvTorusDemo {m₀ : ℕ} [NeZero m₀]
    (a b : Torus m₀ → ℂ) (k : Torus m₀) :
    dft4 (conv4 a b) k = dft4 a k * dft4 b k ∧
    ∑ x : Torus m₀, ‖dft4 a x‖ ^ 2 = (m₀ ^ 4 : ℝ) * ∑ x : Torus m₀, ‖a x‖ ^ 2 :=
  ⟨conv4_dft a b k, parseval4 a⟩

/-- On the angular axis (`c = 0`), high-frequency `J = 2` jitter satisfies `‖jitter1D‖ ≤ 1/2`
    exactly for every `m₀ / 3 ≤ k ≤ m₀ / 2`. -/
theorem fourDimPolarConvAngularJitterDemo {m₀ k : ℕ}
    (hm₀ : 0 < m₀) (hlo : m₀ ≤ 3 * k) (hhi : 2 * k ≤ m₀) (h_g : ℝ) :
    ‖jitter1D m₀ 0 h_g k‖ ≤ 1 / 2 := by
  have h := jitter1D_high_freq hm₀ hlo hhi (c := 0) (h_g := h_g) (by simp)
  simpa using h

/-- Exact polar-log cell volume ratio invariance under wrapped angular shifts. -/
theorem fourDimPolarConvCellRatioDemo {m₀ : ℕ} (h_g : ℝ) (j₄ i₄ : ZMod m₀) :
    cellVol 1 h_g (5 - 1, 3 - 2, 7 - 1, j₄ - i₄) / cellVol 1 h_g (5, 3, 7, j₄) =
      Real.exp (-5 * h_g) := by
  have h := cellVol_ratio (m₀ := m₀) (C₀ := 1) (h_g := h_g) one_ne_zero 5 3 7 1 2 1 j₄ i₄
  rw [h]
  congr 1
  norm_num
  ring

-- Normalize the geometric sum at x = θ / (2π) and use the angular separation.
private theorem mean_phase_le {M : ℕ} (hM : 0 < M) {θ : ℝ}
    (h0 : 0 < θ) (hπ : θ < 2 * Real.pi)
    (hsep : 200 ≤ (M : ℝ) * Real.sin (θ / 2)) :
    ‖∑ t ∈ range M, Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I)‖ / (M : ℝ) ≤ 1 / 200 := by
  have hs : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let x := θ / (2 * Real.pi)
  have hx : Real.pi * x = θ / 2 := by unfold x; field_simp [Real.pi_ne_zero]
  have hangle : 2 * Real.pi * x = θ := by linarith
  have h := GoldbachCircleToolkit.GeometricSumBound.norm_geometric_phase_sum_le
    (x := x) (by rw [hx]; exact hs.ne') M
  rw [hx, abs_of_pos hs, hangle] at h
  have hpow (t : ℕ) : Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I) =
      Complex.exp (Complex.I * (θ : ℂ)) ^ t := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hpow]
  rw [div_le_iff₀ (Nat.cast_pos.mpr hM : (0 : ℝ) < M)]
  refine h.trans ?_
  rw [div_le_iff₀ hs]
  linarith

/-- Away from resonance at both frequencies, a density cap of `2.005/M`
gives a weighted multiplier strictly below `0.72`. -/
theorem fourDimPolarConvMidFrequencyDemo {M : ℕ} (hM : 0 < M)
    (w : ℕ → ℝ) (hw0 : ∀ t ∈ range M, 0 ≤ w t)
    (hw_hi : ∀ t ∈ range M, w t ≤ (2 + 1 / 200) / (M : ℝ))
    (hw1 : ∑ t ∈ range M, w t = 1)
    {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi)
    (h₁ : 200 ≤ (M : ℝ) * Real.sin (θ / 2)) (h₂ : 200 ≤ (M : ℝ) * Real.sin θ) :
    ‖∑ t ∈ range M, (w t : ℂ) * Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I)‖ < 0.72 := by
  have ha := mean_phase_le hM h0 (by linarith) h₁
  have hb := mean_phase_le hM (θ := 2 * θ) (by linarith) (by linarith)
    (by rw [show 2 * θ / 2 = θ by ring]; exact h₂)
  refine lt_of_le_of_lt
    (mid_freq_multiplier_bound hM w (ε := 1 / 200) (by norm_num) hw0 hw_hi hw1 θ) ?_
  refine lt_of_le_of_lt (add_le_add ha (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right hb (by norm_num))) (by norm_num)))) ?_
  rw [← lt_sub_iff_add_lt', Real.sqrt_lt' (by norm_num)]
  norm_num

end GoldbachCircleToolkitExamples
