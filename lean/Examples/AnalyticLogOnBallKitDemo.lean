import GoldbachCircleToolkit.AnalyticLogOnBallKit

/-!
# Examples for `GoldbachCircleToolkit.AnalyticLogOnBall`

Four independent uses of the disk logarithm.  The function `z ↦ 1 + z` is the cheapest witness of
a holomorphic function without a global logarithm: it never vanishes on the unit disk, and it has
no analytic logarithm on any set meeting both `-1` and the complement of the negative real axis.

* `exists_log_one_add_unitDisk`, `exists_log_one_add_halfDisk`: the exp form on two disks.
* `primitive_logDeriv_one_add`: the primitive form, with the derivative and the normalized value
  of the logarithm.
* `normalized_log_re_one_add`: the real part of the normalized logarithm is `log ‖1 + z‖`.

The non-vanishing side condition is proved by noting that `1 + z = 0` forces `z = -1`, whose norm
is `1`, while every point of `ball 0 R` has norm `R < 1`.
-/

noncomputable section

namespace GoldbachCircleToolkitExamples.AnalyticLogOnBallKitDemo

open GoldbachCircleToolkit.AnalyticLogOnBall

/-- `z ↦ 1 + z` is non-zero on the unit disk, hence has an analytic logarithm there. -/
theorem exists_log_one_add_unitDisk :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (g z) = 1 + z := by
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z) ≠ 0 := by
    intro z hz h
    have hz1 : z = -1 := by linear_combination h
    have hnorm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [hz1, norm_neg, norm_one] at hnorm
    exact absurd hnorm (lt_irrefl 1)
  refine exists_analyticLog_on_ball (f := fun z => 1 + z) (c := 0) (R := 1) one_pos ?_ hne
  exact analyticOnNhd_const.add analyticOnNhd_id

/-- The same statement on the disk of radius `1 / 2`: the logarithm exists on every disk that
avoids `-1`. -/
theorem exists_log_one_add_halfDisk :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (1 / 2)) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2), Complex.exp (g z) = 1 + z := by
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2), (1 + z) ≠ 0 := by
    intro z hz h
    have hz1 : z = -1 := by linear_combination h
    have hnorm : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [hz1, norm_neg, norm_one] at hnorm
    exact absurd hnorm (by norm_num)
  refine exists_analyticLog_on_ball (f := fun z => 1 + z) (c := 0) (R := 1 / 2)
    (by norm_num) ?_ hne
  exact analyticOnNhd_const.add analyticOnNhd_id

/-- The primitive form for `z ↦ 1 + z` on the unit disk. -/
theorem primitive_logDeriv_one_add :
    ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt J (logDeriv (fun w => 1 + w) z) z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (J z - J 0) = (1 + z) / (1 + 0) := by
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z) ≠ 0 := by
    intro z hz h
    have hz1 : z = -1 := by linear_combination h
    have hnorm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [hz1, norm_neg, norm_one] at hnorm
    exact absurd hnorm (lt_irrefl 1)
  refine exists_primitive_logDeriv (f := fun w => 1 + w) (c := 0) (R := 1) one_pos ?_ hne
  exact analyticOnNhd_const.add analyticOnNhd_id

/-- The normalized logarithm of `z ↦ 1 + z` on the unit disk has real part `log ‖1 + z‖`. -/
theorem normalized_log_re_one_add :
    ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J (Metric.ball (0 : ℂ) 1) ∧ J 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt J (logDeriv (fun w => 1 + w) z) z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, (J z).re = Real.log ‖1 + z‖) := by
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z) ≠ 0 := by
    intro z hz h
    have hz1 : z = -1 := by linear_combination h
    have hnorm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [hz1, norm_neg, norm_one] at hnorm
    exact absurd hnorm (lt_irrefl 1)
  obtain ⟨J, hJa, hJ0, hJ, -, hre⟩ :=
    exists_normalizedLog_on_ball (f := fun w => 1 + w) (c := 0) (R := 1) one_pos
      (analyticOnNhd_const.add analyticOnNhd_id) hne
  refine ⟨J, hJa, hJ0, hJ, ?_⟩
  intro z hz
  rw [hre z hz]
  simp

end GoldbachCircleToolkitExamples.AnalyticLogOnBallKitDemo
