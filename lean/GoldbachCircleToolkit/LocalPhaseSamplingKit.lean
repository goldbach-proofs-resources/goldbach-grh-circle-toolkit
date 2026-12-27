/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Local Fourier comparisons with a common phase rotation. The frequencies
are angular frequencies; for cycles insert the factor 2π in ω. -/
namespace GoldbachCircleToolkit.LocalPhaseSampling
open Finset

variable {ι : Type*} (s : Finset ι) (c : ι → ℂ)

/-- Compare two sampled vectors after applying any common scalar. -/
theorem compare_sq (u v : ι → ℂ) (ζ : ℂ) (a : ι → ℝ)
    (h : ∀ k ∈ s, ‖v k - ζ * u k‖ ≤ a k) :
    ‖(∑ k ∈ s, c k * v k) - ζ * (∑ k ∈ s, c k * u k)‖ ^ 2 ≤
      (∑ k ∈ s, ‖c k‖ ^ 2) * (∑ k ∈ s, a k ^ 2) := by
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq s (fun k => ‖c k‖) a)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
  rw [mul_left_comm ζ, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (h k hk) (norm_nonneg _)

/-- Complex exponential of an angle measured in radians. -/
noncomputable def phase (t : ℝ) : ℂ := Complex.exp (Complex.I * t)


/-- Chord length is bounded by the angular displacement. -/
theorem phase_shift (t t₀ : ℝ) : ‖phase (t + t₀) - phase t₀‖ ≤ |t| := by
  rw [show phase (t + t₀) = phase t * phase t₀ by
        simp only [phase, Complex.ofReal_add, mul_add, Complex.exp_add],
      ← sub_one_mul, norm_mul,
    show ‖phase t₀‖ = 1 from Complex.norm_exp_I_mul_ofReal _, mul_one, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The local error can be any representative giving the stated phase,
including one obtained after removing a whole number of turns. -/
theorem local_sq (u v δ : ι → ℝ) (z : ℝ)
    (h : ∀ k ∈ s, phase (v k) = phase (δ k + (z + u k))) :
    ‖(∑ k ∈ s, c k * phase (v k)) - phase z * (∑ k ∈ s, c k * phase (u k))‖ ^ 2 ≤
      (∑ k ∈ s, ‖c k‖ ^ 2) * (∑ k ∈ s, δ k ^ 2) := by
  have ha (k : ι) (hk : k ∈ s) : ‖phase (v k) - phase z * phase (u k)‖ ≤ |δ k| := by
    rw [h k hk, show phase z * phase (u k) = phase (z + u k) by
      simp only [phase, Complex.ofReal_add, mul_add, Complex.exp_add]]
    exact phase_shift _ _
  simpa only [sq_abs] using compare_sq s c (fun k => phase (u k)) (fun k => phase (v k))
    (phase z) (fun k => |δ k|) ha

/-- Compare the two endpoints of a step on the common index set, rotating
the old value by the central angular frequency times the step. -/
theorem step_difference (ω : ι → ℝ) (ω₀ x h : ℝ) :
    ‖(∑ k ∈ s, c k * phase (ω k * (x + h))) -
      phase (ω₀ * h) * (∑ k ∈ s, c k * phase (ω k * x))‖ ^ 2 ≤
      (∑ k ∈ s, ‖c k‖ ^ 2) * (∑ k ∈ s, ((ω k - ω₀) * h) ^ 2) := by
  refine local_sq s c (fun k => ω k * x) (fun k => ω k * (x + h))
    (fun k => (ω k - ω₀) * h) (ω₀ * h) ?_
  intro k _
  exact congrArg phase (by ring)

/-- A peak at the displaced point persists at the sample if the squared
error budget is at most the square of the allowed amplitude loss. -/
theorem sample_lower (ω : ι → ℝ) (ω₀ x h : ℝ) {L ε : ℝ} (hε : 0 ≤ ε)
    (hbudget : (∑ k ∈ s, ‖c k‖ ^ 2) * (∑ k ∈ s, ((ω k - ω₀) * h) ^ 2) ≤ ε ^ 2)
    (hpeak : L ≤ ‖∑ k ∈ s, c k * phase (ω k * (x + h))‖) :
    L - ε ≤ ‖∑ k ∈ s, c k * phase (ω k * x)‖ := by
  have he := (step_difference s c ω ω₀ x h).trans hbudget
  have hle := (sq_le_sq₀ (norm_nonneg _) hε).mp he
  have hd := (norm_sub_norm_le _ _).trans hle
  rw [norm_mul, show ‖phase (ω₀ * h)‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul] at hd
  linarith only [hd, hpeak]

/-- Count displaced peaks using a supplied energy bound at the samples.
The displacement and the central angular frequency may vary independently. -/
theorem peak_count {J : Type*} (r : Finset J) (ω : ι → ℝ) (center x h : J → ℝ)
    {L ε E : ℝ} (hε : 0 ≤ ε) (hL : ε ≤ L)
    (hbudget : ∀ j ∈ r, (∑ k ∈ s, ‖c k‖ ^ 2) *
      (∑ k ∈ s, ((ω k - center j) * h j) ^ 2) ≤ ε ^ 2)
    (hE : ∑ j ∈ r, ‖∑ k ∈ s, c k * phase (ω k * x j)‖ ^ 2 ≤ E) :
    ((r.filter fun j => L ≤ ‖∑ k ∈ s, c k * phase (ω k * (x j + h j))‖).card : ℝ) *
      (L - ε) ^ 2 ≤ E := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (filter_subset (fun j => L ≤ ‖∑ k ∈ s, c k * phase (ω k * (x j + h j))‖) r)
    (fun _ _ _ => sq_nonneg _)).trans hE)
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hmem, hp⟩ := mem_filter.mp hj
  exact pow_le_pow_left₀ (sub_nonneg.mpr hL)
    (sample_lower s c ω (center j) (x j) (h j) hε (hbudget j hmem) hp) 2

end GoldbachCircleToolkit.LocalPhaseSampling
