import Mathlib

/-!
# Analytic logarithms on a disk

Let `f` be analytic and nowhere zero on the open disk `Metric.ball c R`.  Then `f` has an
analytic logarithm there: some `g`, analytic on the same disk, with `Complex.exp (g z) = f z`.

Nothing here is special to `ℂ` beyond the two analytic inputs that Mathlib already supplies, so
the proof is short:

* `logDeriv f = deriv f / f` is analytic on the disk, hence by Morera's theorem for disks
  (`DifferentiableOn.isExactOn_ball`) it has a primitive `J` there.
* `logDeriv (fun z => exp (J z)) = logDeriv f` on the disk, since `logDeriv exp = 1` and
  `J' = logDeriv f`.  The disk is open and preconnected, so `logDeriv_eqOn_iff` yields a constant
  `a` with `a ≠ 0` and `f = a * exp (J z)` on the disk.
* Evaluating at the centre gives `a = f c / exp (J c)`, so `exp (J z - J c) = f z / f c`.
  Multiplying by `f c` and writing `f c = exp (log (f c))` (legitimate because `f c ≠ 0`) turns
  this into a genuine logarithm.

## Main declarations

* `exists_primitive_logDeriv`: an analytic primitive `J` of `logDeriv f` on the disk, normalized
  so that `exp (J z - J c) = f z / f c`.
* `exists_normalizedLog_on_ball`: the same with `J c = 0`, `J' = logDeriv f`,
  `exp (J z) = f z / f c`, and the real part `(J z).re = log ‖f z‖ - log ‖f c‖` recording the
  growth of `f`.
* `exists_analyticLog_on_ball`: the plain logarithm `exp (g z) = f z`.

The hypothesis `0 < R` is carried to match the consumer statements in this repository; the
mathematics does not need it, since for `R ≤ 0` the disk is empty.

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.
-/

noncomputable section

namespace GoldbachCircleToolkit.AnalyticLogOnBall

variable {f : ℂ → ℂ} {c : ℂ} {R : ℝ}

/-- On a disk where `f` is analytic and non-zero, `logDeriv f` has an analytic primitive `J`, and
`J` may be chosen so that `exp (J z - J c) = f z / f c` for every `z` in the disk.  This is the
common core of the two logarithm statements below. -/
theorem exists_primitive_logDeriv (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (Metric.ball c R))
    (hne : ∀ z ∈ Metric.ball c R, f z ≠ 0) :
    ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J (Metric.ball c R) ∧
      (∀ z ∈ Metric.ball c R, HasDerivAt J (logDeriv f z) z) ∧
      ∀ z ∈ Metric.ball c R, Complex.exp (J z - J c) = f z / f c := by
  have hfd : DifferentiableOn ℂ f (Metric.ball c R) := hf.differentiableOn
  obtain ⟨J, hJ⟩ := (hf.deriv.div hf hne).differentiableOn.isExactOn_ball
  have hJd : DifferentiableOn ℂ J (Metric.ball c R) :=
    fun z hz => (hJ z hz).differentiableAt.differentiableWithinAt
  refine ⟨J, hJd.analyticOnNhd Metric.isOpen_ball, hJ, ?_⟩
  have hEd := hJd.cexp
  have hlog : Set.EqOn (logDeriv f) (logDeriv fun z => Complex.exp (J z))
      (Metric.ball c R) := by
    intro z hz
    have hz' : logDeriv (fun z => Complex.exp (J z)) z = logDeriv f z := by
      rw [show logDeriv (fun z => Complex.exp (J z)) = logDeriv (Complex.exp ∘ J) from rfl,
        logDeriv_comp (Complex.hasDerivAt_exp (J z)).differentiableAt
          (hJ z hz).differentiableAt,
        (hJ z hz).deriv, logDeriv_apply, logDeriv_apply, Complex.deriv_exp]
      simp
    exact hz'.symm
  obtain ⟨a, ha0, ha⟩ :=
    (logDeriv_eqOn_iff hfd hEd Metric.isOpen_ball (convex_ball c R).isPreconnected
      (fun z _ => Complex.exp_ne_zero (J z)) hne).mp hlog
  have hfc : f c ≠ 0 := hne c (Metric.mem_ball_self hR)
  have hc : f c = a * Complex.exp (J c) := by
    simpa [smul_eq_mul] using ha (Metric.mem_ball_self hR)
  have haeq : a = f c / Complex.exp (J c) := by
    rw [eq_div_iff (Complex.exp_ne_zero (J c)), ← hc]
  intro z hz
  have hz'' : f z = a * Complex.exp (J z) := by
    simpa [smul_eq_mul] using ha hz
  rw [hz'', haeq, Complex.exp_sub]
  field_simp

/-- The normalized logarithm of `f` on a disk: analytic, vanishing at the centre, with
`J' = logDeriv f`, with `exp (J z) = f z / f c`, and with real part `log ‖f z‖ - log ‖f c‖`. -/
theorem exists_normalizedLog_on_ball (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (Metric.ball c R))
    (hne : ∀ z ∈ Metric.ball c R, f z ≠ 0) :
    ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J (Metric.ball c R) ∧ J c = 0 ∧
      (∀ z ∈ Metric.ball c R, HasDerivAt J (logDeriv f z) z) ∧
      (∀ z ∈ Metric.ball c R, Complex.exp (J z) = f z / f c) ∧
      (∀ z ∈ Metric.ball c R, (J z).re = Real.log ‖f z‖ - Real.log ‖f c‖) := by
  obtain ⟨K, hKa, hK, hKval⟩ :=
    exists_primitive_logDeriv (f := f) (c := c) (R := R) hR hf hne
  have hfc : f c ≠ 0 := hne c (Metric.mem_ball_self hR)
  refine ⟨fun z => K z - K c, ?_, by simp, ?_, ?_, ?_⟩
  · exact hKa.sub analyticOnNhd_const
  · exact fun z hz => (hK z hz).sub_const (K c)
  · exact fun z hz => hKval z hz
  · intro z hz
    have hz0 : f z ≠ 0 := hne z hz
    have hexpz : Real.exp ((K z - K c).re) = ‖f z‖ / ‖f c‖ := by
      rw [← Complex.norm_exp, hKval z hz, norm_div]
    have hre : (K z - K c).re = Real.log (‖f z‖ / ‖f c‖) := by
      rw [← hexpz, Real.log_exp]
    rw [hre, Real.log_div (norm_ne_zero_iff.mpr hz0) (norm_ne_zero_iff.mpr hfc)]

/-- A nowhere-zero analytic function on a disk admits an analytic logarithm there. -/
theorem exists_analyticLog_on_ball (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (Metric.ball c R))
    (hne : ∀ z ∈ Metric.ball c R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball c R) ∧
      ∀ z ∈ Metric.ball c R, Complex.exp (g z) = f z := by
  obtain ⟨J, hJa, -, -, hexp, -⟩ :=
    exists_normalizedLog_on_ball (f := f) (c := c) (R := R) hR hf hne
  have hfc : f c ≠ 0 := hne c (Metric.mem_ball_self hR)
  refine ⟨fun z => J z + Complex.log (f c), hJa.add analyticOnNhd_const, ?_⟩
  intro z hz
  rw [Complex.exp_add, hexp z hz, Complex.exp_log hfc]
  exact div_mul_cancel₀ _ hfc

end GoldbachCircleToolkit.AnalyticLogOnBall
