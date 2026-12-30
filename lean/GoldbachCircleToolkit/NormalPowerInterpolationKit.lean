/-
Copyright 2026 allezgavin

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib

/-!
# Interpolating powers of normal operators

The norms along an orbit of a normal operator are log-convex. We prove a geometric
support inequality for arbitrary nonnegative sequences with this property. It
gives a power interpolation inequality and a bound with a user-chosen scale.

The proof uses Cauchy–Schwarz and works on real and complex Hilbert spaces.
It needs no spectral decomposition or nonvanishing assumption.
-/

namespace GoldbachCircleToolkit.NormalPowerInterpolationKit

/-- A lower bound on the first ratio propagates across a log-convex segment. -/
private theorem propagate (a : ℕ → ℝ) (r : ℝ) (hr : 0 < r) (h0 : 0 < a 0)
    (h1 : a 0 * r ≤ a 1) (n : ℕ)
    (hc : ∀ i, i + 2 ≤ n → a (i + 1) ^ 2 ≤ a i * a (i + 2)) :
    a 0 * r ^ n ≤ a n := by
  have claim (i : ℕ) (hi : i < n) : 0 < a i ∧ a i * r ≤ a (i + 1) := by
    induction i with
    | zero => exact ⟨h0, h1⟩
    | succ i ih =>
      obtain ⟨hp, hs⟩ := ih (by omega)
      have hq := (mul_pos hp hr).trans_le hs
      refine ⟨hq, (mul_le_mul_iff_right₀ hp).mp ?_⟩
      calc
        _ = a i * r * a (i + 1) := by ring
        _ ≤ a (i + 1) ^ 2 := by rw [sq]; gcongr
        _ ≤ _ := hc i hi
  suffices ∀ i, i ≤ n → a 0 * r ^ i ≤ a i from this n le_rfl
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (ih (by omega)) hr.le).trans (claim i hi).2

/-- A geometric sequence through any interior term lies below both endpoints.
The statement allows zeros anywhere in the segment. -/
theorem geometric_support (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    {m n : ℕ} (hm : 0 < m) (hn : m < n)
    (hc : ∀ i, i + 2 ≤ n → a (i + 1) ^ 2 ≤ a i * a (i + 2)) :
    ∃ r : ℝ, 0 < r ∧ a m ≤ a 0 * r ^ m ∧ a m * r ^ (n - m) ≤ a n := by
  rcases (ha m).eq_or_lt with h | h
  · exact ⟨1, one_pos, by simpa [← h] using ha 0, by simpa [← h] using ha n⟩
  obtain _ | m := m
  · omega
  have e := hc m hn
  have hp : 0 < a m := pos_of_mul_pos_left ((pow_pos h 2).trans_le e) (ha _)
  let r := a (m + 1) / a m
  have hr : 0 < r := div_pos h hp
  refine ⟨r, hr, ?_, ?_⟩
  · have h1 : a (m + 1) * r⁻¹ ≤ a m := by
      rw [show r = a (m + 1) / a m from rfl, inv_div, ← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ h.ne']
    have hu := propagate (fun i => a (m + 1 - i)) _ (inv_pos.mpr hr) h h1 (m + 1) (by
      intro i hi
      rw [show m + 1 - i = m + 1 - (i + 2) + 2 by omega,
        show m + 1 - (i + 1) = m + 1 - (i + 2) + 1 by omega, mul_comm]
      exact hc _ (by omega))
    simpa [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hr (m + 1))] using hu
  · have h1 : a (m + 1) * r ≤ a (m + 2) := by
      rw [show r = a (m + 1) / a m from rfl, ← mul_div_assoc, ← sq, div_le_iff₀ hp,
        mul_comm (a (m + 2))]
      exact e
    have hu := propagate (fun i => a (m + 1 + i)) _ hr h h1 (n - (m + 1))
      (fun i hi => hc (m + 1 + i) (by omega))
    simpa only [add_zero, Nat.add_sub_of_le hn.le] using hu

/-- Interpolate two endpoints with integral powers. In particular the bound remains
well defined at a zero endpoint. -/
theorem discrete_interpolation (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    {m n : ℕ} (hm : m ≤ n)
    (hc : ∀ i, i + 2 ≤ n → a (i + 1) ^ 2 ≤ a i * a (i + 2)) :
    a m ^ n ≤ a 0 ^ (n - m) * a n ^ m := by
  rcases (Nat.zero_le m).eq_or_lt with h | h
  · simp [← h]
  rcases hm.eq_or_lt with hn | hn
  · simp [hn]
  obtain ⟨r, hr, h₁, h₂⟩ := geometric_support a ha h hn hc
  apply (mul_le_mul_iff_left₀ (pow_pos (pow_pos hr m) (n - m))).mp
  calc
    _ = a m ^ (n - m) * (a m * r ^ (n - m)) ^ m := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hm]
    _ ≤ (a 0 * r ^ m) ^ (n - m) * a n ^ m := by
      have h₃ := ha 0
      have h₄ := ha m
      gcongr
    _ = _ := by rw [mul_pow, mul_right_comm]

open ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] {T : E →L[𝕜] E}

/-- Adjacent norms along an orbit of a normal operator are log-convex. -/
theorem norm_log_convex (hT : IsStarNormal T) (x : E) (i : ℕ) :
    ‖(T ^ (i + 1)) x‖ ^ 2 ≤ ‖(T ^ i) x‖ * ‖(T ^ (i + 2)) x‖ := by
  have key (y : E) : ‖T y‖ ^ 2 ≤ ‖y‖ * ‖T (T y)‖ := by
    have he := norm_inner_le_norm (𝕜 := 𝕜) y (adjoint T (T y))
    rw [adjoint_inner_right, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _),
      ← isStarNormal_iff_norm_eq_adjoint.mp hT] at he
    exact he
  rw [pow_succ' T (i + 1), pow_succ' T i, mul_apply_eq_comp, mul_apply_eq_comp]
  exact key _

/-- A bound on the final iterate of a vector controls every intermediate iterate. -/
theorem norm_pow_interpolation (hT : IsStarNormal T) (x : E) {m n : ℕ} (hm : m ≤ n) :
    ‖(T ^ m) x‖ ^ n ≤ ‖x‖ ^ (n - m) * ‖(T ^ n) x‖ ^ m := by
  simpa only [pow_zero, show (1 : E →L[𝕜] E) x = x from rfl] using
    discrete_interpolation (fun i => ‖(T ^ i) x‖) (fun _ => norm_nonneg _) hm
      (fun i _ => norm_log_convex hT x i)

/-- At any scale, an intermediate norm is controlled by the larger of the
scaled endpoint norms. This form avoids extracting roots of an estimated sum. -/
theorem norm_pow_le_max (hT : IsStarNormal T) (x : E) {m n : ℕ} (hm : m ≤ n)
    {R : ℝ} (hR : 0 < R) :
    ‖(T ^ m) x‖ ≤ max (‖x‖ * R ^ m) (‖(T ^ n) x‖ / R ^ (n - m)) := by
  rcases (Nat.zero_le m).eq_or_lt with h | h
  · simp [← h]
  rcases hm.eq_or_lt with hn | hn
  · simp [hn]
  obtain ⟨r, hr, h₁, h₂⟩ := geometric_support (fun i => ‖(T ^ i) x‖)
    (fun _ => norm_nonneg _) h hn (fun i _ => norm_log_convex hT x i)
  simp only [pow_zero, show (1 : E →L[𝕜] E) x = x from rfl] at h₁
  rcases le_total r R with hle | hle
  · exact le_max_of_le_left (h₁.trans (by gcongr))
  · apply le_max_of_le_right
    exact (le_div_iff₀ (by positivity)).mpr (le_trans (by gcongr) h₂)

end GoldbachCircleToolkit.NormalPowerInterpolationKit
