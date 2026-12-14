import GoldbachCircleToolkit.ContourErrorKit

/-!
# Worked examples for `GoldbachCircleToolkit.ContourErrorKit`

1. `scaledContourErrorDemo`: in `E = ℝ`, along the filter `𝓝 0`, the identities read
   `3 = 1 + 2 • (1 - t) + 2 * t`; the residue term `t` is only bounded near `0` and the error
   `2 * t` tends to zero, so `scaled_contour_error_le` bounds `‖(1 / 2) • 3 - 1‖` by
   `(1 / 2) * 1 + 1 = 3 / 2` (the left side is `1 / 2`).
2. `verticalContourErrorDemo`: in `E = ℂ`, `f` is the indicator of `[-1, 1]` (integral `2`) and
   the rectangles grow as `[-n - 2, n + 2]`; every truncated integral is `2` and the identities
   `2 = 1 + 2π • ((1 / 2π) - (1 / (n + 2))) + (2π / (n + 2))` hold, so `vertical_contour_error_le`
   bounds `‖(1 / (2π)) • 2 - (1 / (2π))‖` by `(1 / (2π)) * 1 + 1`.
-/

open Filter MeasureTheory Set GoldbachCircleToolkit.ContourError
open scoped Topology

namespace GoldbachCircleToolkit.ContourErrorDemo

/-- Rectangle identities `3 = 1 + 2 • (1 - t) + 2 * t` along the filter `𝓝 0` on the real line.
The residue term `t` is only eventually bounded (by `1`, near `0`) and the error `2 * t` tends to
zero, so the kit bounds `‖(1 / 2) • 3 - 1‖` by `(1 / 2) * 1 + 1`. -/
theorem scaledContourErrorDemo :
    ‖(1 / (2 : ℝ)) • (3 : ℝ) - (1 : ℝ)‖ ≤ (1 / (2 : ℝ)) * 1 + 1 := by
  refine scaled_contour_error_le (ι := ℝ) (l := 𝓝 0) (E := ℝ) (scale := 2) (Lbound := 1)
    (Zbound := 1) (R := fun _ : ℝ => (3 : ℝ)) (L := fun _ : ℝ => (1 : ℝ))
    (Z := fun t : ℝ => t) (H := fun t : ℝ => (2 : ℝ) * t) (main := (1 : ℝ))
    (fullRight := (3 : ℝ)) (by norm_num) tendsto_const_nhds ?_ ?_ ?_ ?_
  · have h : Tendsto (fun t : ℝ => (2 : ℝ) * t) (𝓝 0) (𝓝 ((2 : ℝ) * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    simpa using h
  · filter_upwards [] with t
    ring
  · filter_upwards [] with t
    simp
  · have hmem : Icc (-1 : ℝ) 1 ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hmem] with t ht
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨ht.1, ht.2⟩

/-- The bound of `scaledContourErrorDemo`, evaluated: the left side is `1 / 2`, the right side
is `3 / 2`. -/
theorem scaledContourErrorDemoBound :
    ‖(1 / (2 : ℝ)) • (3 : ℝ) - (1 : ℝ)‖ = 1 / 2 ∧ (1 / (2 : ℝ)) * 1 + 1 = 3 / 2 := by
  constructor <;> norm_num

/-- The indicator of `[-1, 1]` is Bochner integrable. -/
theorem integrableIndicatorIccDemo :
    Integrable (fun t : ℝ => (Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℂ)) t) volume := by
  have hOn : IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Icc (-1 : ℝ) 1) volume :=
    integrableOn_const (C := (1 : ℂ)) (s := Icc (-1 : ℝ) 1) (by simp) (by simp)
  exact hOn.integrable_indicator measurableSet_Icc

/-- The integral of the indicator of `[-1, 1]` is `2`. -/
theorem integralIndicatorIccDemo :
    (∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℂ)) t) = 2 := by
  rw [integral_indicator measurableSet_Icc, setIntegral_const, MeasureTheory.measureReal_def,
    Real.volume_Icc]
  norm_num

/-- Every rectangle `[-n - 2, n + 2]` already contains `[-1, 1]` in its interior, so each
truncated integral of the indicator of `[-1, 1]` is `2`. -/
theorem truncatedIndicatorIccDemo (n : ℕ) :
    (∫ t : ℝ in (-(((n : ℕ) : ℝ) + 2))..(((n : ℕ) : ℝ) + 2),
        (Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℂ)) t) = 2 := by
  have hn : (0 : ℝ) ≤ (n : ℕ) := Nat.cast_nonneg n
  have hsub : Icc (-1 : ℝ) 1 ⊆ Ioc (-(((n : ℕ) : ℝ) + 2)) (((n : ℕ) : ℝ) + 2) := by
    intro t ht
    simp only [Set.mem_Icc, Set.mem_Ioc] at ht ⊢
    constructor <;> linarith
  rw [intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr hsub, ← integral_indicator measurableSet_Icc,
    integralIndicatorIccDemo]

/-- Growing rectangles `[-n - 2, n + 2]` for the indicator of `[-1, 1]`: each truncated integral is
`2`, and the identities `2 = 1 + 2π • ((1 / 2π) - (1 / (n + 2))) + (2π / (n + 2))` hold for every
`n`, with `1 / (n + 2)` bounded by `1` and `2π / (n + 2)` tending to zero. The kit bounds
`‖(1 / (2π)) • 2 - (1 / (2π))‖` by `(1 / (2π)) * 1 + 1`. -/
theorem verticalContourErrorDemo :
    ‖(1 / (2 * Real.pi)) • (∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℂ)) t)
        - ((1 / (2 * Real.pi) : ℝ) : ℂ)‖ ≤
      (1 / (2 * Real.pi)) * 1 + 1 := by
  have hcast : ∀ n : ℕ, (((n : ℕ) : ℝ) + 2 : ℝ) ≠ 0 := fun _ => by positivity
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero Real.pi_pos.ne'
  have hNat : Tendsto (fun n : ℕ => ((n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hUpper : Tendsto (fun n : ℕ => ((n : ℕ) : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 hNat
  have h0 : Tendsto (fun n : ℕ => (2 * Real.pi) / (((n : ℕ) : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hUpper
  have hH : Tendsto (fun n : ℕ => (((2 * Real.pi) / (((n : ℕ) : ℝ) + 2) : ℝ) : ℂ)) atTop
      (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp h0
  refine vertical_contour_error_le (ι := ℕ) (l := atTop) (E := ℂ)
    (lower := fun n : ℕ => -(((n : ℕ) : ℝ) + 2)) (upper := fun n : ℕ => ((n : ℕ) : ℝ) + 2)
    (L := fun _ : ℕ => (1 : ℂ)) (Z := fun n : ℕ => ((1 / (((n : ℕ) : ℝ) + 2) : ℝ) : ℂ))
    (H := fun n : ℕ => (((2 * Real.pi) / (((n : ℕ) : ℝ) + 2) : ℝ) : ℂ))
    (main := ((1 / (2 * Real.pi) : ℝ) : ℂ)) (Lbound := 1) (Zbound := 1)
    integrableIndicatorIccDemo (tendsto_neg_atTop_atBot.comp hUpper) hUpper hH ?_ ?_ ?_
  · filter_upwards [] with n
    rw [truncatedIndicatorIccDemo n, Complex.real_smul]
    push_cast
    field_simp
    ring
  · exact Filter.Eventually.of_forall (fun _ => by simp)
  · filter_upwards [] with n
    have h1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) + 2 := by
      have hn : (0 : ℝ) ≤ (n : ℕ) := Nat.cast_nonneg n
      linarith
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr h1

/-- The bound of `verticalContourErrorDemo`, evaluated: the left side is `1 / (2π)`, the right
side is `1 / (2π) + 1`. -/
theorem verticalContourErrorDemoBound :
    ‖(1 / (2 * Real.pi)) • ((2 : ℝ) : ℂ) - ((1 / (2 * Real.pi) : ℝ) : ℂ)‖ = 1 / (2 * Real.pi) ∧
      (1 / (2 * Real.pi)) * 1 + 1 = 1 / (2 * Real.pi) + 1 := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  constructor
  · have hA : (1 / (2 * Real.pi) : ℝ) • ((2 : ℝ) : ℂ) = ((1 / Real.pi : ℝ) : ℂ) := by
      rw [Complex.real_smul]
      have h : (1 / (2 * Real.pi) * 2 : ℝ) = 1 / Real.pi := by
        field_simp
      exact_mod_cast h
    have hB : ((1 / Real.pi : ℝ) : ℂ) - ((1 / (2 * Real.pi) : ℝ) : ℂ)
        = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
      have h : (1 / Real.pi - 1 / (2 * Real.pi) : ℝ) = 1 / (2 * Real.pi) := by
        field_simp
        ring
      exact_mod_cast h
    rw [hA, hB, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  · ring

end GoldbachCircleToolkit.ContourErrorDemo
