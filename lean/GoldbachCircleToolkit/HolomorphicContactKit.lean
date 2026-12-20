/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Derivative bounds from contact with a quadratic function

We test a harmonic term and the squared norm of a holomorphic map on a complex line.
Expanding the two squared norms puts the cross terms in a holomorphic scalar.
If the derivative bound fails, the real part of this scalar has a strict local
maximum, contradicting the maximum modulus principle for its exponential.

The proof needs only a first difference quotient. The spaces need not be finite
dimensional or complete. The logarithmic version needs nonvanishing only at zero.
-/

open Filter Topology InnerProductSpace
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.HolomorphicContact

/-- A holomorphic function cannot have a strictly maximal real part at zero. -/
private theorem no_strict_max_re {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), (g w).re < (g 0).re) : False := by
  have hmax : IsLocalMax (norm ∘ (Complex.exp ∘ g)) 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp h] with w hw
    by_cases hw0 : w = 0
    · subst w
      exact le_rfl
    simp only [Function.comp_apply, Complex.norm_exp, Real.exp_le_exp]
    exact (hw hw0).le
  have heq := Complex.norm_eventually_eq_of_isLocalMax
    (hg.cexp.eventually_analyticAt.mono fun _ ha => ha.differentiableAt) hmax
  obtain ⟨w, hlt, hw⟩ := (h.and (heq.filter_mono nhdsWithin_le_nhds)).exists
  simp only [Function.comp_apply, Complex.norm_exp] at hw
  exact (Real.exp_lt_exp.mpr hlt).ne hw

/-- A centered quadratic upper bound controls the norm of the derivative.
Only the scalar correction needs holomorphy near zero. -/
theorem norm_sq_le_of_centered_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {v : E} {g : ℂ → ℂ} {c : ℝ}
    (hF : HasDerivAt F v 0) (hg : AnalyticAt ℂ g 0)
    (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      (g w).re + ‖F w - F 0‖ ^ 2 ≤ (g 0).re + c * ‖w‖ ^ 2) :
    ‖v‖ ^ 2 ≤ c := by
  by_contra! hbad
  apply no_strict_max_re hg
  filter_upwards [h, (hF.tendsto_slope_zero.norm.pow 2).eventually_const_lt hbad,
    self_mem_nhdsWithin] with w hw hq hw0
  have hpos : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw0) _
  simp only [zero_add, norm_smul, norm_inv, inv_mul_eq_div, div_pow] at hq
  exact lt_of_add_lt_add_right
    (hw.trans_lt (add_lt_add_right ((lt_div_iff₀ hpos).mp hq) _))

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {F : ℂ → H} {x y : V} {s : ℝ}

/-- Contact with a quadratic function along a complex line bounds the derivative
of the holomorphic vector term, independently of the holomorphic scalar term. -/
theorem norm_deriv_sq_le_of_isLocalMax_re {h : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 0) (hh : AnalyticAt ℂ h 0)
    (hm : IsLocalMax (fun w => (h w).re + ‖F w‖ ^ 2 - s * ‖x + w • y‖ ^ 2) 0) :
    ‖deriv F 0‖ ^ 2 ≤ s * ‖y‖ ^ 2 := by
  let g := fun w => h w + ((2 : ℝ) : ℂ) * ⟪F 0, F w - F 0⟫_ℂ
    - ((s * 2 : ℝ) : ℂ) * ⟪x, w • y⟫_ℂ
  have hg : AnalyticAt ℂ g 0 := by
    have h₁ : AnalyticAt ℂ (fun w => ⟪F 0, F w - F 0⟫_ℂ) 0 :=
      ((innerSL ℂ (F 0)).analyticAt _).comp (hF.sub analyticAt_const)
    have h₂ : AnalyticAt ℂ (fun w : ℂ => ⟪x, w • y⟫_ℂ) 0 :=
      ((innerSL ℂ x).analyticAt _).comp (analyticAt_id.smul analyticAt_const)
    exact (hh.add (analyticAt_const.mul h₁)).sub (analyticAt_const.mul h₂)
  apply norm_sq_le_of_centered_bound hF.differentiableAt.hasDerivAt hg
  have hmax : ∀ᶠ w in 𝓝 (0 : ℂ), (h w).re + ‖F w‖ ^ 2 - s * ‖x + w • y‖ ^ 2 ≤
      (h 0).re + ‖F 0‖ ^ 2 - s * ‖x‖ ^ 2 := by
    simpa only [IsLocalMax, IsMaxFilter, zero_smul, add_zero] using hm
  filter_upwards [hmax.filter_mono nhdsWithin_le_nhds] with w hw
  have hd := norm_add_sq (𝕜 := ℂ) (F 0) (F w - F 0)
  rw [add_sub_cancel, RCLike.re_to_complex] at hd
  rw [norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, norm_smul, mul_pow] at hw
  simp only [g, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, sub_self,
    zero_smul, inner_zero_right, mul_zero, add_zero, sub_zero]
  linarith only [hd, hw]

/-- A harmonic scalar term can be supplied directly, without choosing a conjugate. -/
theorem norm_deriv_sq_le_of_isLocalMax_harmonic {u : ℂ → ℝ}
    (hF : AnalyticAt ℂ F 0) (hu : HarmonicAt u 0)
    (hm : IsLocalMax (fun w : ℂ => u w + ‖F w‖ ^ 2 - s * ‖x + w • y‖ ^ 2) 0) :
    ‖deriv F 0‖ ^ 2 ≤ s * ‖y‖ ^ 2 := by
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt u) 0 hu
  obtain ⟨h, hh, he⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (f := u) (z := 0) (R := r) (fun _ hw => hru hw)
  apply norm_deriv_sq_le_of_isLocalMax_re (x := x) hF (hh 0 (Metric.mem_ball_self hr))
  apply hm.congr
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw
  exact congrArg (fun t => t + ‖F w‖ ^ 2 - s * ‖x + w • y‖ ^ 2) (he hw).symm

/-- The scalar term may be a multiple of the log squared modulus of a determinant.
No choice of branch of the complex logarithm is needed. -/
theorem norm_deriv_sq_le_of_isLocalMax_log_norm_sq {d : ℂ → ℂ} {z : ℝ}
    (hF : AnalyticAt ℂ F 0) (hd : AnalyticAt ℂ d 0) (hd0 : d 0 ≠ 0)
    (hm : IsLocalMax (fun w : ℂ =>
      z * Real.log (‖d w‖ ^ 2) + ‖F w‖ ^ 2 - s * ‖x + w • y‖ ^ 2) 0) :
    ‖deriv F 0‖ ^ 2 ≤ s * ‖y‖ ^ 2 := by
  have hu : HarmonicAt (fun w => z * Real.log (‖d w‖ ^ 2)) 0 := by
    simpa only [Real.log_pow, Nat.cast_ofNat, Pi.smul_def, smul_eq_mul, mul_assoc] using
      (hd.harmonicAt_log_norm hd0).const_smul (c := z * 2)
  exact norm_deriv_sq_le_of_isLocalMax_harmonic hF hu hm

/-- A touching logarithmic lower bound suffices, even if the potential `P` itself
is not differentiable. The linear coefficient survives an arbitrary holomorphic
quadratic correction, as occurs in a Schur complement with vanishing off-diagonal
blocks at the center. -/
theorem norm_sq_le_of_log_contact {P : ℂ → ℝ} {d : ℂ → ℂ} {R : ℂ → H}
    {a b : H} {k z : ℝ} (hd : AnalyticAt ℂ d 0) (hd0 : d 0 ≠ 0)
    (hR : AnalyticAt ℂ R 0)
    (hminor : ∀ᶠ w in 𝓝 (0 : ℂ),
      z * Real.log (‖d w‖ ^ 2) + ‖a + w • b - w ^ 2 • R w‖ ^ 2 + k ≤ P w)
    (htouch : P 0 = z * Real.log (‖d 0‖ ^ 2) + ‖a‖ ^ 2 + k)
    (hm : IsLocalMax (fun w : ℂ => P w - s * ‖x + w • y‖ ^ 2) 0) :
    ‖b‖ ^ 2 ≤ s * ‖y‖ ^ 2 := by
  let F := fun w : ℂ => a + w • b - w ^ 2 • R w
  have hF : AnalyticAt ℂ F 0 :=
    (analyticAt_const.add (analyticAt_id.smul analyticAt_const)).sub
      ((analyticAt_id.pow 2).smul hR)
  have hderiv : HasDerivAt F b 0 := by
    have hi := hasDerivAt_id' (0 : ℂ)
    simpa [F] using ((hi.smul_const b).const_add a).fun_sub
      ((hi.fun_pow 2).fun_smul hR.differentiableAt.hasDerivAt)
  rw [← hderiv.deriv]
  apply norm_deriv_sq_le_of_isLocalMax_log_norm_sq (x := x) (z := z) hF hd hd0
  filter_upwards [hminor, hm] with w hw hmax
  simp only [htouch, F, zero_smul, add_zero, sub_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true] at hmax ⊢
  linarith only [hw, hmax]

end GoldbachCircleToolkit.HolomorphicContact
