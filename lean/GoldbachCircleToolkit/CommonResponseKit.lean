/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Option
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Use a common complex center to turn fitting gains into mixture energy, separation and stability bounds. Polynomial approximation and evaluation spaces control the number of parameters.
-/
namespace GoldbachCircleToolkit.CommonResponse

/-! Adaptive real centers for complex samples with an exact variance remainder. -/
namespace AdaptivePhase
open Finset

variable {I : Type*} (S : Finset I) (μ : I → ℝ) (z : I → ℂ)

noncomputable def mean : ℝ := ∑ i ∈ S, μ i * (z i).re
noncomputable def avgDist (b : ℝ) : ℝ := ∑ i ∈ S, μ i * ‖z i - (b : ℂ)‖
noncomputable def deficit : ℝ := ∑ i ∈ S, μ i * (1 - ‖z i‖ ^ 2)
noncomputable def variance (b : ℝ) : ℝ :=
  ∑ i ∈ S, μ i * (‖z i - (b : ℂ)‖ - avgDist S μ z b) ^ 2

variable (hn : ∑ i ∈ S, μ i = 1) (hw : ∀ i ∈ S, 0 ≤ μ i) (hz : ∀ i ∈ S, ‖z i‖ ≤ 1)

include hn in
/-- Decompose the squared mean distance with both the radial deficit and the distance variance retained. -/
theorem identity (b : ℝ) :
    avgDist S μ z b ^ 2 + deficit S μ z + variance S μ z b =
      1 - mean S μ z ^ 2 + (b - mean S μ z) ^ 2 := by
  let D := avgDist S μ z b
  have he : deficit S μ z + variance S μ z b =
      (1 + b ^ 2 + D ^ 2) * (∑ i ∈ S, μ i) -
      2 * b * mean S μ z - 2 * D * avgDist S μ z b := by
    unfold deficit variance mean avgDist
    rw [← sum_add_distrib, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    change μ i * (1 - ‖z i‖ ^ 2) + μ i * (‖z i - (b : ℂ)‖ - D) ^ 2 = _
    have hd : ‖z i - (b : ℂ)‖ ^ 2 = ‖z i‖ ^ 2 - 2 * b * (z i).re + b ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [sub_sq, hd]
    ring
  rw [add_assoc, he, hn]
  unfold D
  ring

include hn in
theorem centered :
    avgDist S μ z (mean S μ z) ^ 2 + deficit S μ z + variance S μ z (mean S μ z) =
      1 - mean S μ z ^ 2 := by
  simpa using identity S μ z hn (mean S μ z)

include hw hz in
theorem deficit_nonneg : 0 ≤ deficit S μ z := by
  refine sum_nonneg fun i hi => mul_nonneg (hw i hi) (sub_nonneg.mpr ?_)
  simpa using pow_le_pow_left₀ (norm_nonneg _) (hz i hi) 2

include hw in
theorem variance_nonneg (b : ℝ) : 0 ≤ variance S μ z b :=
  sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)

include hn hw hz

theorem dist_sq_le (b : ℝ) :
    avgDist S μ z b ^ 2 ≤ 1 - mean S μ z ^ 2 + (b - mean S μ z) ^ 2 := by
  rw [← identity S μ z hn b]
  exact le_trans (le_add_of_nonneg_right (deficit_nonneg S μ z hw hz))
    (le_add_of_nonneg_right (variance_nonneg S μ z hw b))

theorem dist_le (b : ℝ) :
    avgDist S μ z b ≤ Real.sqrt (1 - mean S μ z ^ 2 + (b - mean S μ z) ^ 2) :=
  Real.le_sqrt_of_sq_le (dist_sq_le S μ z hn hw hz b)

/-- A near-optimal real center turns an excess response into a mean lower bound. -/
theorem inverse {b δ ε : ℝ} (h : 1 + δ ≤ mean S μ z + avgDist S μ z b)
    (he : |b - mean S μ z| ≤ ε) : δ - ε ≤ mean S μ z := by
  have hp := (abs_nonneg _).trans he
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  have hd : avgDist S μ z b ≤ 1 + ε := by
    apply le_of_sq_le_sq _ (add_nonneg zero_le_one hp)
    linarith only [dist_sq_le S μ z hn hw hz b, hs, hp, sq_nonneg (mean S μ z)]
  linarith only [h, hd]

end AdaptivePhase

/-! A disk inequality with a center depending only on the test, not the response. -/
namespace CommonCenter
open Finset
open scoped ComplexConjugate

noncomputable def radius (T : ℂ) : ℝ := Real.sqrt (1 + ‖T‖ ^ 2)

noncomputable def center (T : ℂ) : ℂ := conj T / (radius T : ℂ)

theorem radius_pos (T : ℂ) : 0 < radius T :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))

theorem radius_sq (T : ℂ) : radius T ^ 2 = 1 + ‖T‖ ^ 2 :=
  Real.sq_sqrt (add_nonneg zero_le_one (sq_nonneg _))

private theorem algebra (a f t r : ℝ) (ha : 0 < a) (ht : a ^ 2 = 1 + t) :
    (a - r) ^ 2 - (f + t / a ^ 2 - 2 * (r / a)) = 1 - f + (r - t / a) ^ 2 := by
  rw [show t = a ^ 2 - 1 by linarith]
  field_simp
  ring

/-- The identity does not require a bound on the response F. -/
theorem identity (F T : ℂ) :
    (radius T - (F * T).re) ^ 2 - ‖F - center T‖ ^ 2 =
      1 - ‖F‖ ^ 2 + ((F * T).re - ‖T‖ ^ 2 / radius T) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq (F - center T), Complex.normSq_sub,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  unfold center
  rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (radius_pos T), div_pow, map_div₀, starRingEnd_self_apply,
    Complex.conj_ofReal, ← mul_div_assoc, Complex.div_ofReal_re]
  exact algebra _ _ _ _ (radius_pos T) (radius_sq T)

/-- The normalized conjugate test gives a common center throughout the unit disk. -/
theorem disk (F T : ℂ) (hF : ‖F‖ ≤ 1) :
    (F * T).re + ‖F - center T‖ ≤ radius T := by
  have hT : ‖T‖ ≤ radius T :=
    le_of_sq_le_sq (by rw [radius_sq]; exact le_add_of_nonneg_left zero_le_one)
      (radius_pos T).le
  have hr : (F * T).re ≤ radius T := by
    refine ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hF).trans hT
  have hsq : 0 ≤ (radius T - (F * T).re) ^ 2 - ‖F - center T‖ ^ 2 := by
    rw [identity]
    exact add_nonneg (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg F) hF 2)) (sq_nonneg _)
  exact le_sub_iff_add_le'.mp (le_of_sq_le_sq (sub_nonneg.mp hsq) (sub_nonneg.mpr hr))

/-- Under probability weights, the averaged disk bound needs only the test energy. -/
theorem weighted {I : Type*} (s : Finset I) (w : I → ℝ) (F T : I → ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hF : ∀ i ∈ s, ‖F i‖ ≤ 1) :
    (∑ i ∈ s, w i * ((F i * T i).re + ‖F i - center (T i)‖)) ≤
      Real.sqrt (1 + ∑ i ∈ s, w i * ‖T i‖ ^ 2) := by
  refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (disk (F i) (T i) (hF i hi)) (hw i hi)).trans ?_
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * radius (T i) ^ 2 :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul s hw
        (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) (fun i _ => by apply le_of_eq; ring)
    _ = _ := by simp only [radius_sq, mul_add, mul_one, sum_add_distrib, hw1, one_mul]

end CommonCenter

/-! Real Gram expansion of a complex convex or signed blend. -/
namespace WeakGram
open Finset
open scoped ComplexConjugate

variable {Ω I : Type*}

noncomputable def mean (S : Finset Ω) (μ : Ω → ℝ) (γ : I → Ω → ℂ) (i j : I) : ℝ :=
  ∑ p ∈ S, μ p * (γ i p * conj (γ j p)).re

variable [Fintype I]

noncomputable def blend (w : I → ℝ) (γ : I → Ω → ℂ) (p : Ω) : ℂ :=
  ∑ i, (w i : ℂ) * γ i p

/-- Expand the energy of a real linear combination of complex columns into a real Gram form. -/
theorem expand (S : Finset Ω) (μ : Ω → ℝ) (w : I → ℝ) (γ : I → Ω → ℂ) :
    (∑ p ∈ S, μ p * ‖blend w γ p‖ ^ 2) =
      ∑ i, ∑ j, w i * w j * mean S μ γ i j := by
  have h (p : Ω) : ‖blend w γ p‖ ^ 2 =
      ∑ i, ∑ j, w i * w j * (γ i p * conj (γ j p)).re := by
    have hsq (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsq, blend, map_sum, sum_mul, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [h, mean, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl

end WeakGram

/-! A weak excess at the common center forces test energy and positive correlation. -/
namespace WeakWitness
open Finset CommonCenter

variable {Ω : Type*} (S : Finset Ω) (μ : Ω → ℝ) (F T : Ω → ℂ)
    (hw : ∀ p ∈ S, 0 ≤ μ p) (hn : ∑ p ∈ S, μ p = 1)
    (hF : ∀ p ∈ S, ‖F p‖ ≤ 1) (hT : ∀ p ∈ S, ‖T p‖ ≤ 1)
    {U δ ε : ℝ}
    (hu : U ≤ (∑ p ∈ S, μ p * ‖F p - center (T p)‖) + ε)
    (h : 1 + δ ≤ (∑ p ∈ S, μ p * (F p * T p).re) + U)

include hw hn hF hu h in
/-- An excess beyond the fitting error forces energy at least twice the net gain plus its square. -/
theorem energy (he : ε < δ) :
    2 * (δ - ε) + (δ - ε) ^ 2 ≤ ∑ p ∈ S, μ p * ‖T p‖ ^ 2 := by
  have hm := weighted S μ F T hw hn hF
  simp only [mul_add, sum_add_distrib] at hm
  have hb : 1 + (δ - ε) ≤ Real.sqrt (1 + ∑ p ∈ S, μ p * ‖T p‖ ^ 2) := by
    linarith only [hm, hu, h]
  have hp : 0 ≤ 1 + (δ - ε) := add_nonneg zero_le_one (sub_pos.mpr he).le
  have hs := pow_le_pow_left₀ hp hb 2
  rw [Real.sq_sqrt (add_nonneg zero_le_one
    (sum_nonneg fun p hmem => mul_nonneg (hw p hmem) (sq_nonneg _)))] at hs
  linarith only [hs]

include h in
theorem correlation (h1 : U ≤ 1) :
    δ ≤ ∑ p ∈ S, μ p * (F p * T p).re := by
  linarith only [h, h1]

include hw hn in
theorem real_mass (x : Ω → ℝ) (hx : ∀ p ∈ S, x p ≤ 1)
    (ha : δ ≤ ∑ p ∈ S, μ p * x p) :
    δ / 2 ≤ ∑ p ∈ S with δ / 2 ≤ x p, μ p := by
  rcases le_total δ 0 with hd | hd
  · exact (div_nonpos_of_nonpos_of_nonneg hd zero_le_two).trans
      (sum_nonneg fun p hi => hw p (mem_filter.mp hi).1)
  have hb : (∑ p ∈ S, μ p * x p) ≤ (∑ p ∈ S, μ p) * (δ / 2) +
      ∑ p ∈ S with δ / 2 ≤ x p, μ p := by
    rw [sum_mul, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    split
    · exact (mul_le_of_le_one_right (hw p hp) (hx p hp)).trans
        (le_add_of_nonneg_left (mul_nonneg (hw p hp) (div_nonneg hd zero_le_two)))
    · rename_i ht
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge ht) (hw p hp)
  rw [hn, one_mul] at hb
  linarith only [ha, hb]

include hw hn hF hT in
theorem correlation_mass (ha : δ ≤ ∑ p ∈ S, μ p * (F p * T p).re) :
    δ / 2 ≤ ∑ p ∈ S with δ / 2 ≤ (F p * T p).re, μ p := by
  refine real_mass S μ hw hn (fun p => (F p * T p).re) (fun p hp => ?_) ha
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hF p hp)).trans (hT p hp)

include hw hn hF hT hu h in
/-- Recover energy, real correlation and mass of positive witnesses simultaneously. -/
theorem witness (he : ε < δ) (h1 : U ≤ 1) :
    2 * (δ - ε) + (δ - ε) ^ 2 ≤ (∑ p ∈ S, μ p * ‖T p‖ ^ 2) ∧
    δ ≤ (∑ p ∈ S, μ p * (F p * T p).re) ∧
    δ / 2 ≤ ∑ p ∈ S with δ / 2 ≤ (F p * T p).re, μ p := by
  have ha := correlation S μ F T h h1
  exact ⟨energy S μ F T hw hn hF hu h he, ha, correlation_mass S μ F T hw hn hF hT ha⟩

end WeakWitness

/-! Quantitative stability at the upper common-center bound. -/
namespace CenterStability
open Finset CommonCenter

/-- The two nonnegative losses measure the modulus and the real projection. -/
noncomputable def loss (F T : ℂ) : ℝ :=
  1 - ‖F‖ ^ 2 + ((F * T).re - ‖T‖ ^ 2 / radius T) ^ 2

theorem pointwise (F T : ℂ) (hF : ‖F‖ ≤ 1) (hT : ‖T‖ ≤ 1) :
    1 - ‖F‖ ^ 2 + ((F * T).re - ‖T‖ ^ 2 / radius T) ^ 2 ≤
      5 * (radius T - (F * T).re - ‖F - center T‖) := by
  have ha : radius T ≤ 3 / 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [radius_sq]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg T) hT 2]
  have hr : -(F * T).re ≤ 1 := by
    refine ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hF).trans hT
  have hd := disk F T hF
  have hsum : radius T - (F * T).re + ‖F - center T‖ ≤ 5 := by linarith
  have hgap : 0 ≤ radius T - (F * T).re - ‖F - center T‖ := by linarith
  rw [← CommonCenter.identity, sq_sub_sq]
  exact mul_le_mul_of_nonneg_right hsum hgap

variable {I : Type*} (s : Finset I) (w : I → ℝ) (F T : I → ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hF : ∀ i ∈ s, ‖F i‖ ≤ 1)
    (hT : ∀ i ∈ s, ‖T i‖ ≤ 1)
include hw hF hT

/-- No normalization is needed when both sides use the same weights. -/
theorem weighted :
    (∑ i ∈ s, w i * loss (F i) (T i)) ≤ 5 *
      ((∑ i ∈ s, w i * radius (T i)) - (∑ i ∈ s, w i * (F i * T i).re) -
        ∑ i ∈ s, w i * ‖F i - center (T i)‖) := by
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sub, ← mul_sub, mul_left_comm (5 : ℝ)]
  exact mul_le_mul_of_nonneg_left (pointwise _ _ (hF i hi) (hT i hi)) (hw i hi)

/-- A fitted contribution d may exceed the common-center distance by ε. -/
theorem near_optimal {d η ε : ℝ}
    (hresponse : (∑ i ∈ s, w i * radius (T i)) - η ≤
      (∑ i ∈ s, w i * (F i * T i).re) + d)
    (hfit : d ≤ (∑ i ∈ s, w i * ‖F i - center (T i)‖) + ε) :
    (∑ i ∈ s, w i * loss (F i) (T i)) ≤ 5 * (η + ε) := by
  refine (weighted s w F T hw hF hT).trans ?_
  linarith

end CenterStability

/-! Weak response mixtures with a diagonal correction to the Gram budget. -/
namespace WeakMixture
open Finset

variable {I : Type*} [Fintype I] (w δ : I → ℝ) (G : I → I → ℝ) {c : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hd : ∀ i, G i i ≤ 1) (ho : ∀ i j, i ≠ j → G i j ≤ c)
    (hc : 0 ≤ c)
    (h : 1 + (∑ i, w i * δ i) ≤ Real.sqrt (1 + ∑ i, ∑ j, w i * w j * G i j))

include hw hn hd ho in
/-- Keep the diagonal correction when bounding a convex combination by the off-diagonal cap. -/
theorem gram_le :
    ∑ i, ∑ j, w i * w j * G i j ≤ c + (1 - c) * ∑ i, w i ^ 2 := by
  classical
  calc
    _ ≤ ∑ i, ∑ j, (w i * w j * c + if i = j then (1 - c) * w i ^ 2 else 0) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases he : i = j
      · subst j
        rw [ite_eq_left rfl]
        exact (mul_le_of_le_one_right (mul_nonneg (hw i) (hw i)) (hd i)).trans_eq (by ring)
      rw [ite_eq_right he, add_zero]
      exact mul_le_mul_of_nonneg_left (ho i j he) (mul_nonneg (hw i) (hw j))
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_mul, ← mul_sum, hn,
        mul_one, one_mul]

include hw hn hd ho hc h in
theorem threshold {t : ℝ} (ht : -1 ≤ t) (htd : t ≤ ∑ i, w i * δ i) :
    2 * t + t ^ 2 ≤ c + (1 - c) * ∑ i, w i ^ 2 := by
  have hq : ∑ i, w i ^ 2 ≤ 1 := by
    refine le_trans (sum_le_sum fun i _ => ?_) hn.le
    rw [pow_two]
    exact mul_le_of_le_one_right (hw i) ((single_le_sum (fun j _ => hw j) (mem_univ i)).trans_eq hn)
  have hnq : 0 ≤ 1 + (c + (1 - c) * ∑ i, w i ^ 2) := by
    linarith only [mul_nonneg hc (sub_nonneg.mpr hq),
      sum_nonneg (s := univ) (fun i _ => sq_nonneg (w i))]
  have hm := (add_le_add le_rfl htd).trans (h.trans
    (Real.sqrt_le_sqrt (add_le_add le_rfl (gram_le w G hw hn hd ho))))
  have hs := pow_le_pow_left₀ (show 0 ≤ 1 + t by linarith) hm 2
  rw [Real.sq_sqrt hnq] at hs
  linarith only [hs]

include hw hn hd ho hc h in
theorem mixture :
    (∑ i, w i * (2 * δ i - w i)) + max 0 (∑ i, w i * δ i) ^ 2 ≤ c := by
  have he : (∑ i, w i * (2 * δ i - w i)) = 2 * (∑ i, w i * δ i) - ∑ i, w i ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  rcases le_total 0 (∑ i, w i * δ i) with hp | hp
  · rw [max_eq_right hp]
    have ht := threshold w δ G hw hn hd ho hc h (by linarith : -1 ≤ ∑ i, w i * δ i) le_rfl
    linarith only [ht, mul_nonneg hc (sum_nonneg (s := univ) (fun i _ => sq_nonneg (w i)))]
  rw [max_eq_left hp]
  linarith only [hp, hc, sum_nonneg (s := univ) (fun i _ => sq_nonneg (w i))]

include hd ho hc in
/-- Translate a common gain on the uniform mixture into a cardinality inequality without division. -/
theorem uniform [Nonempty I] {t : ℝ} (ht : -1 ≤ t) (htd : ∀ i, t ≤ δ i)
    (hm : ∀ p : I → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      1 + (∑ i, p i * δ i) ≤ Real.sqrt (1 + ∑ i, ∑ j, p i * p j * G i j)) :
    (Fintype.card I : ℝ) * (2 * t + t ^ 2 - c) ≤ 1 - c := by
  let n := (Fintype.card I : ℝ)
  have hp : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let p := fun _ : I => 1 / n
  have hp0 : ∀ i, 0 ≤ p i := fun _ => div_nonneg zero_le_one hp.le
  have hpn : ∑ i, p i = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hp.ne'
  have hpt : t ≤ ∑ i, p i * δ i := by
    calc
      _ = ∑ i, p i * t := by rw [← sum_mul, hpn, one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (htd i) (hp0 i)
  have hq : ∑ i, p i ^ 2 = 1 / n := by
    simp only [pow_two]
    change (∑ i, p i * (1 / n)) = _
    rw [← sum_mul, hpn, one_mul]
  have he := threshold p δ G hp0 hpn hd ho hc (hm p hp0 hpn) ht hpt
  rw [hq, ← mul_div_assoc, mul_one, ← sub_le_iff_le_add', le_div_iff₀ hp, mul_comm] at he
  exact he

include hd ho hc in
/-- A probability mixture proportional to the positive excess bounds the full tail. -/
theorem excess_sum
    (hm : ∀ p : I → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      1 + (∑ i, p i * δ i) ≤ Real.sqrt (1 + ∑ i, ∑ j, p i * p j * G i j)) :
    ∑ i, max (2 * δ i - c) 0 ≤ 1 := by
  let a := fun i => max (2 * δ i - c) 0
  let M := ∑ i, a i
  by_contra! hM
  have hp : 0 < M := zero_lt_one.trans hM
  let p := fun i => a i / M
  have hp0 : ∀ i, 0 ≤ p i := fun _ => div_nonneg (le_max_right _ _) hp.le
  have hpn : ∑ i, p i = 1 := by
    simp only [p, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hp.ne'
  have hle := mixture p δ G hp0 hpn hd ho hc (hm p hp0 hpn)
  have hstrict : ∑ i, p i * c < ∑ i, p i * (2 * δ i - p i) := by
    have hex : ∃ i, 0 < p i := by
      by_contra! hn
      have hs := sum_nonpos (s := univ) (fun i _ => hn i)
      linarith only [hs, hpn]
    have ht (i : I) (hi : 0 < p i) : c < 2 * δ i - p i := by
      have ha : 0 < a i := (div_pos_iff_of_pos_right hp).mp hi
      have he : a i = 2 * δ i - c := by
        unfold a at ha ⊢
        exact max_eq_left (le_of_not_gt (fun hh => by
          rw [max_eq_right hh.le] at ha; exact lt_irrefl _ ha))
      have hl : p i < a i := (div_lt_iff₀ hp).mpr (lt_mul_of_one_lt_right ha hM)
      linarith only [hl, he]
    obtain ⟨j, hj⟩ := hex
    refine sum_lt_sum (fun i _ => ?_) ⟨j, mem_univ j, mul_lt_mul_of_pos_left (ht j hj) hj⟩
    rcases (hp0 i).eq_or_lt with h0 | h0
    · simp [← h0]
    exact (mul_lt_mul_of_pos_left (ht i h0) h0).le
  rw [← sum_mul, hpn, one_mul] at hstrict
  exact (not_le.mpr hstrict) ((le_add_of_nonneg_right (sq_nonneg _)).trans hle)

include hd ho hc in
/-- Keeping the diagonal correction saves c in the total positive excess. -/
theorem sharp_excess (hc1 : c ≤ 1)
    (hm : ∀ p : I → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      1 + (∑ i, p i * δ i) ≤ Real.sqrt (1 + ∑ i, ∑ j, p i * p j * G i j)) :
    ∑ i, max (2 * δ i - c) 0 ≤ 1 - c := by
  let a := fun i => max (2 * δ i - c) 0
  let M := ∑ i, a i
  by_cases hp : 0 < M
  · let p := fun i => a i / M
    have hp0 : ∀ i, 0 ≤ p i := fun _ => div_nonneg (le_max_right _ _) hp.le
    have hpn : ∑ i, p i = 1 := by
      simp only [p, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ hp.ne'
    have hq : 0 < ∑ i, p i ^ 2 := by
      have hex : ∃ i, 0 < p i := by
        by_contra! hn
        have hs := sum_nonpos (s := univ) (fun i _ => hn i)
        linarith only [hs, hpn]
      obtain ⟨j, hj⟩ := hex
      exact (pow_pos hj 2).trans_le (single_le_sum (fun i _ => sq_nonneg (p i)) (mem_univ j))
    have he : 2 * (∑ i, p i * δ i) = c + M * ∑ i, p i ^ 2 := by
      have hpc : c = ∑ i, p i * c := by rw [← sum_mul, hpn, one_mul]
      conv_rhs => lhs; rw [hpc]
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases le_total (2 * δ i - c) 0 with hi | hi
      · have hz : p i = 0 := by simp [p, a, max_eq_right hi]
        simp [hz]
      have hi' : M * p i = 2 * δ i - c := by
        rw [show p i = a i / M from rfl, mul_div_cancel₀ _ hp.ne']
        exact max_eq_left hi
      rw [pow_two, ← mul_assoc M, hi']
      ring
    have hlow : -1 ≤ ∑ i, p i * δ i := by
      linarith only [he, hc, mul_pos hp hq]
    have ht := threshold p δ G hp0 hpn hd ho hc (hm p hp0 hpn) hlow le_rfl
    apply le_of_mul_le_mul_right _ hq
    change M * _ ≤ _
    linarith only [he, ht, sq_nonneg (∑ i, p i * δ i)]
  · exact (le_of_not_gt hp).trans (sub_nonneg.mpr hc1)

end WeakMixture

/-! Polynomial Newton iteration for the reciprocal square root on [0,1/2]. -/
namespace Newton
open Polynomial

noncomputable def P : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => C (1 / 2 : ℝ) * (P n * (C 3 - (1 - X) * P n ^ 2))

/-- The degree of the reciprocal-square-root iteration grows at most geometrically. -/
theorem degree_bound (n : ℕ) : 2 * (P n).natDegree + 1 ≤ 3 ^ n := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    have hl : (1 - X : ℝ[X]).natDegree ≤ 1 :=
      natDegree_sub_le .. |>.trans (by simp)
    have hq : ((1 - X) * P n ^ 2).natDegree ≤ 1 + (P n).natDegree * 2 := by
      refine (natDegree_mul_le).trans (Nat.add_le_add hl ?_)
      rw [natDegree_pow, Nat.mul_comm]
    have hb : (C 3 - (1 - X) * P n ^ 2).natDegree ≤ 1 + (P n).natDegree * 2 :=
      (natDegree_sub_le ..).trans (max_le (by simp) hq)
    have hp : (P (n + 1)).natDegree ≤ (P n).natDegree + (1 + (P n).natDegree * 2) := by
      rw [P]
      exact (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (Nat.add_le_add_left hb _))
    rw [pow_succ]
    omega

theorem eval_step (n : ℕ) (x : ℝ) :
    (P (n + 1)).eval x = (P n).eval x * (3 - (1 - x) * (P n).eval x ^ 2) / 2 := by
  rw [P]
  simp only [eval_mul, eval_C, eval_sub, eval_one, eval_X, eval_pow]
  ring

noncomputable def residual (n : ℕ) (x : ℝ) : ℝ := 1 - (1 - x) * (P n).eval x ^ 2

theorem residual_step (n : ℕ) (x : ℝ) :
    residual (n + 1) x = residual n x ^ 2 * (3 + residual n x) / 4 := by
  unfold residual
  rw [eval_step]
  ring

theorem invariant (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    0 ≤ (P n).eval x ∧ 0 ≤ residual n x ∧ residual n x ≤ (1 / 2 : ℝ) ^ (2 ^ n) := by
  induction n with
  | zero => simpa [P, residual] using And.intro hx hx'
  | succ n ih =>
    obtain ⟨hp, he, hu⟩ := ih
    have hb : residual n x ≤ 1 :=
      hu.trans (pow_le_one₀ (by norm_num) (by norm_num))
    refine ⟨?_, ?_, ?_⟩
    · rw [eval_step]
      apply div_nonneg (mul_nonneg hp _) zero_le_two
      unfold residual at he
      linarith only [he]
    · rw [residual_step]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [he])) (by norm_num)
    · rw [residual_step, pow_succ (2 : ℕ) n, pow_mul]
      refine le_trans ?_ (pow_le_pow_left₀ he hu 2)
      linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (residual n x))]

/-- Bound the one-sided approximation error on the closed half interval. -/
theorem error (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    0 ≤ 1 / Real.sqrt (1 - x) - (P n).eval x ∧
    1 / Real.sqrt (1 - x) - (P n).eval x ≤ 2 * (1 / 2 : ℝ) ^ (2 ^ n) := by
  obtain ⟨hp, he, hu⟩ := invariant n x hx hx'
  let a := Real.sqrt (1 - x)
  have ha2 : a ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have ha : 1 / 2 ≤ a := le_of_sq_le_sq (by linarith only [ha2, hx']) (Real.sqrt_nonneg _)
  have hap : 0 < a := by linarith only [ha]
  have hprod : (P n).eval x * a ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, ha2]
    unfold residual at he
    linarith only [he]
  have hd : 0 ≤ 1 / a - (P n).eval x := sub_nonneg.mpr ((le_div_iff₀ hap).mpr hprod)
  refine ⟨hd, ?_⟩
  have hid : (1 / a - (P n).eval x) * a * (1 + (P n).eval x * a) = residual n x := by
    rw [sub_mul, div_mul_cancel₀ _ hap.ne']
    unfold residual
    rw [← ha2]
    ring
  have h1 : (1 / a - (P n).eval x) * a ≤ residual n x := by
    rw [← hid]
    exact le_mul_of_one_le_right (mul_nonneg hd hap.le)
      (le_add_of_nonneg_right (mul_nonneg hp hap.le))
  change 1 / a - _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left ha hd, h1, hu]

end Newton

/-! Degree budgets for products with multiplicity, and a single evaluation
space for every polynomial in a given degree range. -/
namespace PolynomialSpace
open Finset MvPolynomial

variable {M : ℕ} {R : Type*} [CommSemiring R]

/-- Only the factors actually occurring in the list need satisfy the budget.
Neither primality nor distinctness is required. -/
theorem product_bound (B : ℕ → MvPolynomial (Fin M) R) (D : ℕ → ℕ) (l : List ℕ)
    (hB : ∀ p ∈ l, (B p).totalDegree ≤ D p)
    (hD : ∀ p ∈ l, (M + 1) ^ (4 * D p) ≤ p) :
    (M + 1) ^ (4 * (l.map B).prod.totalDegree) ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hB p (by simp)
    have hd := hD p (by simp)
    have hl := ih (fun q h => hB q (List.mem_cons_of_mem _ h))
      (fun q h => hD q (List.mem_cons_of_mem _ h))
    rw [List.map_cons, List.prod_cons, List.prod_cons]
    have ht := (totalDegree_mul (B p) (l.map B).prod).trans (Nat.add_le_add_right hp _)
    refine (Nat.pow_le_pow_right (Nat.succ_pos M) (Nat.mul_le_mul_left 4 ht)).trans ?_
    rw [Nat.mul_add, pow_add]
    exact Nat.mul_le_mul hd hl

/-- At each step append one variable, or pad with a blank. -/
private def insertVar (p : Option (Fin M) × Multiset (Fin M)) : Multiset (Fin M) :=
  match p.1 with
  | none => p.2
  | some i => i ::ₘ p.2

private def pool (M : ℕ) : ℕ → Finset (Multiset (Fin M))
  | 0 => {0}
  | d + 1 => (univ ×ˢ pool M d).image insertVar

private theorem pool_card (M D : ℕ) : (pool M D).card ≤ (M + 1) ^ D := by
  induction D with
  | zero => simp [pool]
  | succ d ih =>
    rw [pool, pow_succ']
    refine card_image_le.trans ?_
    rw [card_product, card_univ, Fintype.card_option, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ih

private theorem mem_pool (D : ℕ) (s : Multiset (Fin M)) (hs : s.card ≤ D) :
    s ∈ pool M D := by
  induction D generalizing s with
  | zero =>
    have h := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    simp [pool, h]
  | succ d ih =>
    rw [pool, mem_image]
    induction s using Multiset.induction_on with
    | empty => exact ⟨(none, 0), mem_product.mpr ⟨mem_univ _, ih 0 (by simp)⟩, rfl⟩
    | @cons i s _ =>
      exact ⟨(some i, s), mem_product.mpr ⟨mem_univ _, ih s (by simpa using hs)⟩, rfl⟩

/-- A common list of exponent vectors works for the entire family. -/
theorem monomial_cover (M D : ℕ) :
    ∃ A : Finset (Fin M →₀ ℕ), A.card ≤ (M + 1) ^ D ∧
      ∀ f : MvPolynomial (Fin M) R, f.totalDegree ≤ D → f.support ⊆ A := by
  refine ⟨(pool M D).image Multiset.toFinsupp, card_image_le.trans (pool_card M D), ?_⟩
  intro f hf b hb
  rw [totalDegree_eq] at hf
  have hh := (le_sup (f := fun e : Fin M →₀ ℕ => e.toMultiset.card) hb).trans hf
  exact mem_image.mpr ⟨b.toMultiset, mem_pool D _ hh, Finsupp.toMultiset_toFinsupp b⟩

/-- The sampling set can be arbitrary. The same subspace contains every
evaluation column, regardless of the number of sampled polynomials. -/
theorem evaluation_space {K X : Type*} [Field K] (a : X → Fin M → K) (D : ℕ) :
    ∃ V : Submodule K (X → K), Module.Finite K V ∧ Module.finrank K V ≤ (M + 1) ^ D ∧
      ∀ f : MvPolynomial (Fin M) K, f.totalDegree ≤ D → (fun x => eval (a x) f) ∈ V := by
  classical
  obtain ⟨A, hA, hcov⟩ := monomial_cover (R := K) M D
  let col (b : Fin M →₀ ℕ) (x : X) := b.prod fun j e => a x j ^ e
  let C := A.image col
  refine ⟨Submodule.span K (C : Set (X → K)), by infer_instance, ?_, ?_⟩
  · exact (finrank_span_le_card (R := K) (C : Set (X → K))).trans
      (by simpa using (show C.card ≤ (M + 1) ^ D from card_image_le.trans hA))
  intro f hf
  have he : (fun x => eval (a x) f) = ∑ b ∈ f.support, f.coeff b • col b := by
    funext x
    conv_lhs => rw [f.as_sum]
    simp only [map_sum, eval_monomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col]
  rw [he]
  refine Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span (show col b ∈ C from mem_image_of_mem col (hcov f hf hb))

/-- Evaluation columns of all listed products live in one finite
space whose fourth power of the dimension fits the common size budget.
The size assumption 1 ≤ L covers the empty family. -/
theorem product_space {K X : Type*} [Field K] (a : X → Fin M → K)
    (B : ℕ → MvPolynomial (Fin M) K) (D : ℕ → ℕ) (s : Finset (List ℕ))
    (L : ℕ) (hL : 1 ≤ L) (hs : ∀ l ∈ s, l.prod ≤ L)
    (hB : ∀ l ∈ s, ∀ p ∈ l, (B p).totalDegree ≤ D p)
    (hD : ∀ l ∈ s, ∀ p ∈ l, (M + 1) ^ (4 * D p) ≤ p) :
    ∃ V : Submodule K (X → K), Module.Finite K V ∧ (Module.finrank K V) ^ 4 ≤ L ∧
      ∀ l ∈ s, (fun x => eval (a x) (l.map B).prod) ∈ V := by
  let d (l : List ℕ) := (l.map B).prod.totalDegree
  obtain ⟨V, hV, hdim, hmem⟩ := evaluation_space a (s.sup d)
  refine ⟨V, hV, ?_, fun l hl => hmem _ (le_sup (f := d) hl)⟩
  refine (Nat.pow_le_pow_left hdim 4).trans ?_
  rw [← pow_mul, Nat.mul_comm]
  rcases s.eq_empty_or_nonempty with he | hne
  · simpa [he] using hL
  obtain ⟨l, hl, hmax⟩ := s.exists_mem_eq_sup hne d
  rw [hmax]
  exact (product_bound B D l (hB l hl) (hD l hl)).trans (hs l hl)

/-- Rows now index polynomials. Their coefficient vectors generate a
single subspace containing every column obtained by varying a. -/
theorem column_space {K X : Type*} [Field K] (f : X → MvPolynomial (Fin M) K)
    (D : ℕ) (hf : ∀ x, (f x).totalDegree ≤ D) :
    ∃ V : Submodule K (X → K), Module.Finite K V ∧ Module.finrank K V ≤ (M + 1) ^ D ∧
      ∀ a : Fin M → K, (fun x => eval a (f x)) ∈ V := by
  classical
  obtain ⟨A, hA, hcov⟩ := monomial_cover (R := K) M D
  let col (b : Fin M →₀ ℕ) (x : X) := (f x).coeff b
  let C := A.image col
  refine ⟨Submodule.span K (C : Set (X → K)), by infer_instance, ?_, ?_⟩
  · exact (finrank_span_le_card (R := K) (C : Set (X → K))).trans
      (by simpa using (show C.card ≤ (M + 1) ^ D from card_image_le.trans hA))
  intro a
  have he : (fun x => eval a (f x)) = ∑ b ∈ A, (b.prod fun j e => a j ^ e) • col b := by
    funext x
    conv_lhs => rw [(f x).as_sum]
    simp only [map_sum, eval_monomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col]
    refine Eq.trans (sum_subset (hcov (f x) (hf x)) ?_) ?_
    · intro b _ hb
      rw [MvPolynomial.notMem_support_iff.mp hb, zero_mul]
    · exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  refine Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span (show col b ∈ C from mem_image_of_mem col hb)

/-- Each row is a list product. All parameters share one column space. -/
theorem product_column_space {K X : Type*} [Field K] [Fintype X] (l : X → List ℕ)
    (B : ℕ → MvPolynomial (Fin M) K) (D : ℕ → ℕ)
    (L : ℕ) (hL : 1 ≤ L) (hs : ∀ x, (l x).prod ≤ L)
    (hB : ∀ x, ∀ p ∈ l x, (B p).totalDegree ≤ D p)
    (hD : ∀ x, ∀ p ∈ l x, (M + 1) ^ (4 * D p) ≤ p) :
    ∃ V : Submodule K (X → K), Module.Finite K V ∧ (Module.finrank K V) ^ 4 ≤ L ∧
      ∀ a : Fin M → K, (fun x => eval a ((l x).map B).prod) ∈ V := by
  let f (x : X) := ((l x).map B).prod
  let d (x : X) := (f x).totalDegree
  obtain ⟨V, hV, hdim, hmem⟩ := column_space f (univ.sup d)
    (fun x => le_sup (f := d) (mem_univ x))
  refine ⟨V, hV, ?_, hmem⟩
  refine (Nat.pow_le_pow_left hdim 4).trans ?_
  rw [← pow_mul, Nat.mul_comm]
  rcases (univ : Finset X).eq_empty_or_nonempty with he | hne
  · rw [he, sup_empty, Nat.bot_eq_zero, Nat.mul_zero, pow_zero]
    exact hL
  obtain ⟨x, _, hmax⟩ := univ.exists_mem_eq_sup hne d
  rw [hmax]
  exact (product_bound B D (l x) (hB x) (hD x)).trans (hs x)

end PolynomialSpace

/-! Dimension budget for varying costs with inverse square root decay. -/
namespace DimensionCost
open Finset

theorem step (j : ℕ) :
    1 / Real.sqrt ((j : ℝ) + 1) ≤
      2 * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt j) := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hp : 0 < (j : ℝ) + 1 := by linarith
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hp)).mpr
  linarith only [Real.sq_sqrt hj, Real.sq_sqrt hp.le,
    sq_nonneg (Real.sqrt ((j : ℝ) + 1) - Real.sqrt j)]

theorem sum_le (X : ℝ) (D : ℕ) (cost : ℕ → ℝ) (hX : 0 ≤ X)
    (hc : ∀ n : ℕ, 1 ≤ n → n ≤ D → cost n ≤ Real.sqrt (X / n)) :
    (∑ j ∈ range D, cost (j + 1)) ≤ 2 * Real.sqrt X * Real.sqrt D := by
  calc
    _ ≤ ∑ j ∈ range D, 2 * Real.sqrt X *
        (Real.sqrt ((j + 1 : ℕ) : ℝ) - Real.sqrt j) := by
      refine sum_le_sum fun j hj => (hc (j + 1) (Nat.succ_pos _) (mem_range.mp hj)).trans ?_
      rw [Real.sqrt_div hX, Nat.cast_add, Nat.cast_one]
      have h := mul_le_mul_of_nonneg_left (step j) (Real.sqrt_nonneg X)
      rw [← mul_div_assoc, mul_one] at h
      exact h.trans_eq (by ring)
    _ = _ := by
      rw [← mul_sum, sum_range_sub (fun j : ℕ => Real.sqrt j), Nat.cast_zero,
        Real.sqrt_zero, sub_zero]

end DimensionCost

end GoldbachCircleToolkit.CommonResponse
