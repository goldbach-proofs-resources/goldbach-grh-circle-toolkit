/-
Copyright (c) 2026 282428728. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.ContinuousParsevalTrigKit

open scoped BigOperators Interval
open GoldbachCircleToolkit.ContinuousParseval

namespace GoldbachCircleToolkit.RepeatedFrequencyParseval

/-- On a unit interval, indices at the same integer frequency contribute the
squared norm of their combined coefficient. -/
theorem integral_sq_eq_sum_fibers {ι : Type*} (a : ℝ) (s : Finset ι)
    (freq : ι → ℤ) (w : ι → ℂ) :
    (∫ t : ℝ in a..(a + 1), ‖∑ i ∈ s, w i * eChar ((freq i : ℝ) * t)‖ ^ 2) =
      ∑ k ∈ s.image freq, ‖∑ i ∈ s with freq i = k, w i‖ ^ 2 := by
  let coeff (k : ℤ) := ∑ i ∈ s with freq i = k, w i
  have group (t : ℝ) : trigPoly (s.image freq) coeff t =
      ∑ i ∈ s, w i * eChar ((freq i : ℝ) * t) := by
    unfold trigPoly
    apply Finset.sum_image' (fun i => w i * eChar ((freq i : ℝ) * t))
    intro i _
    rw [show coeff (freq i) = ∑ j ∈ s with freq j = freq i, w j from rfl, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  simpa only [group, coeff] using continuous_parseval_int_shift a (s.image freq) coeff

/-- If each frequency occurs at most M times, the energy is at most M
times the sum of squared coefficient norms. -/
theorem integral_sq_le_multiplicity {ι : Type*} (a : ℝ) (s : Finset ι)
    (freq : ι → ℤ) (w : ι → ℂ) (M : ℕ)
    (hM : ∀ k ∈ s.image freq, (s.filter fun i => freq i = k).card ≤ M) :
    (∫ t : ℝ in a..(a + 1), ‖∑ i ∈ s, w i * eChar ((freq i : ℝ) * t)‖ ^ 2) ≤
      M * ∑ i ∈ s, ‖w i‖ ^ 2 := by
  rw [integral_sq_eq_sum_fibers]
  calc
    _ ≤ ∑ k ∈ s.image freq, (M : ℝ) * ∑ i ∈ s with freq i = k, ‖w i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      let fiber := s.filter fun i => freq i = k
      calc
        ‖∑ i ∈ fiber, w i‖ ^ 2 ≤ (∑ i ∈ fiber, ‖w i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2
        _ ≤ (fiber.card : ℝ) * ∑ i ∈ fiber, ‖w i‖ ^ 2 := by
          simpa using Finset.sum_mul_sq_le_sq_mul_sq fiber (fun _ => (1 : ℝ)) (fun i => ‖w i‖)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hM k hk)
          (Finset.sum_nonneg fun i _ => sq_nonneg ‖w i‖)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem freq hi)]

end GoldbachCircleToolkit.RepeatedFrequencyParseval
