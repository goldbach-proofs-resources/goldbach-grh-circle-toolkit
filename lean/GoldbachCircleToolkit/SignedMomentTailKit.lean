/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity

/-! Signed lower tails and split complex upper tails on finite measures. -/
namespace GoldbachCircleToolkit.SignedMomentTail

open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {r : X → ℝ} {T D B : ℝ}

/-- A positive excess over the threshold forces mass even for a signed integrand. -/
theorem tail_bound (hr : Integrable r μ) (h2 : Integrable (fun x => r x ^ 2) μ)
    (hs : MeasurableSet {x | T < r x}) (ht : 0 ≤ T)
    (hd : D ≤ ∫ x, r x ∂μ) (hb : (∫ x, r x ^ 2 ∂μ) ≤ B)
    (hgap : T * μ.real Set.univ ≤ D) :
    (D - T * μ.real Set.univ) ^ 2 ≤ B * μ.real {x | T < r x} := by
  let s := {x | T < r x}
  have quad (a : ℝ) : 0 ≤ μ.real s * (a * a) + (-2 * (D - T * μ.real Set.univ)) * a + B := by
    have h : (∫ x, (2 * |a|) * (r x - T) ∂μ) ≤
        ∫ x, r x ^ 2 + s.indicator (fun _ => a ^ 2) x ∂μ := by
      refine integral_mono ((hr.sub (integrable_const T)).const_mul _)
        (h2.add ((integrable_const _).indicator hs)) ?_
      intro x
      dsimp only
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        nlinarith only [sq_nonneg (r x - |a|), sq_abs a, mul_nonneg (abs_nonneg a) ht]
      · rw [Set.indicator_of_notMem hx]
        have hx' : r x ≤ T := le_of_not_gt hx
        exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (abs_nonneg a)) (sub_nonpos.mpr hx')).trans
          (by simpa only [add_zero] using sq_nonneg (r x))
    rw [integral_const_mul, integral_sub hr (integrable_const T), integral_const,
      integral_add h2 ((integrable_const _).indicator hs), integral_indicator_const _ hs,
      smul_eq_mul, smul_eq_mul] at h
    linarith only [h, hb, mul_le_mul_of_nonneg_left hd (abs_nonneg a),
      mul_le_mul_of_nonneg_right (le_abs_self a) (sub_nonneg.mpr hgap)]
  have h := discrim_le_zero quad
  unfold discrim at h
  change _ ≤ B * μ.real s
  linarith only [h]

open scoped ComplexConjugate

omit [MeasurableSpace X] in
/-- A relative real correlation at positive signal amplitude forces a large response. -/
theorem phase_subset (s R : X → ℂ) {ε V : ℝ} (he : 0 ≤ ε) (hv : 0 < V) :
    {x | V ≤ ‖s x‖ ∧ ε * ‖s x‖ ^ 2 ≤ |(s x * conj (R x)).re|} ⊆
      {x | ε * V ≤ ‖R x‖} := by
  rintro x ⟨hs, hp⟩
  have h := hp.trans (Complex.abs_re_le_norm _)
  rw [norm_mul, Complex.norm_conj, sq, ← mul_assoc, mul_comm _ ‖R x‖] at h
  exact (mul_le_mul_of_nonneg_left hs he).trans (le_of_mul_le_mul_right h (hv.trans_le hs))

variable {R U L : X → ℂ} {A : ℝ}

/-- For a split response, the tangent inequality for the square gives constants two and one. -/
theorem upper (hR : ∀ x, R x = U x + L x) (ht : 0 < T)
    (hs : MeasurableSet {x | T ≤ ‖R x‖})
    (hu : Integrable (fun x => ‖U x‖) μ) (hl : Integrable (fun x => ‖L x‖ ^ 2) μ)
    (ha : (∫ x, ‖U x‖ ∂μ) ≤ A) (hb : (∫ x, ‖L x‖ ^ 2 ∂μ) ≤ B) :
    μ.real {x | T ≤ ‖R x‖} ≤ 2 / T * A + 1 / T ^ 2 * B := by
  let E := {x | T ≤ ‖R x‖}
  have h : (∫ x, E.indicator (fun _ => (1 : ℝ)) x ∂μ) ≤
      ∫ x, 2 / T * ‖U x‖ + 1 / T ^ 2 * ‖L x‖ ^ 2 ∂μ := by
    refine integral_mono ((integrable_const _).indicator hs)
      ((hu.const_mul _).add (hl.const_mul _)) ?_
    intro x
    dsimp only
    have pu : 0 ≤ 2 / T * ‖U x‖ := by positivity
    have pl : 0 ≤ 1 / T ^ 2 * ‖L x‖ ^ 2 := by positivity
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      have hx' : T ≤ ‖R x‖ := hx
      rw [hR] at hx'
      have hsum := hx'.trans (norm_add_le _ _)
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hsum ht.le, sq_nonneg (T - ‖L x‖)]
    · rw [Set.indicator_of_notMem hx]
      exact add_nonneg pu pl
  rw [integral_indicator_const _ hs, smul_eq_mul, mul_one,
    integral_add (hu.const_mul _) (hl.const_mul _), integral_const_mul, integral_const_mul] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
    (mul_le_mul_of_nonneg_left hb (by positivity)))

/-- Bound the joint amplitude and projection event with separate first and second moments. -/
theorem phase_upper (s : X → ℂ) {ε V : ℝ} (he : 0 < ε) (hv : 0 < V)
    (hR : ∀ x, R x = U x + L x) (hs : MeasurableSet {x | ε * V ≤ ‖R x‖})
    (hu : Integrable (fun x => ‖U x‖) μ) (hl : Integrable (fun x => ‖L x‖ ^ 2) μ)
    (ha : (∫ x, ‖U x‖ ∂μ) ≤ A) (hb : (∫ x, ‖L x‖ ^ 2 ∂μ) ≤ B) :
    μ.real {x | V ≤ ‖s x‖ ∧ ε * ‖s x‖ ^ 2 ≤ |(s x * conj (R x)).re|} ≤
      2 / (ε * V) * A + 1 / (ε * V) ^ 2 * B :=
  (measureReal_mono (phase_subset s R he.le hv)).trans (upper hR (mul_pos he hv) hs hu hl ha hb)

end GoldbachCircleToolkit.SignedMomentTail
