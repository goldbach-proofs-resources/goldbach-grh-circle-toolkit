/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Sharp tilted disk inequalities and two-moment tests for relative phases with noisy or partially observed data.
Start with Tilt.disk. JointPhaseGap.joint_phase_gap and MissingPhase.missing_phase_gap handle exact and incomplete data. -/
namespace GoldbachCircleToolkit.TiltedPhase

/-! Optimal real center of a tilted distance functional on the complex disk. -/
namespace Tilt
open Finset

/-- Bound the tilted distance on the unit disk at the optimal real center. -/
theorem disk (m : ℝ) (hm : 0 ≤ m) (hm2 : 2 * m ^ 2 = 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : z.re + ‖z - (m : ℂ)‖ ≤ 2 * m := by
  have h1 : 1 ≤ 2 * m :=
    le_of_sq_le_sq (by linarith only [hm2]) (by linarith only [hm])
  have hr : z.re ≤ 2 * m := (Complex.re_le_norm z).trans (hz.trans h1)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hs
  rw [add_comm, ← le_sub_iff_add_le]
  apply le_of_sq_le_sq _ (sub_nonneg.mpr hr)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  linarith only [hs, hm2, sq_nonneg (z.re - m)]

theorem disk_error (m : ℝ) (hm : 0 ≤ m) (hm2 : 2 * m ^ 2 = 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (x ε : ℝ) (hx : x ≤ z.re + ε) :
    x + ‖z - (m : ℂ)‖ ≤ 2 * m + ε := by
  linarith only [disk m hm hm2 z hz, hx]

theorem sharp (m : ℝ) (hm : 0 ≤ m) (hm2 : 2 * m ^ 2 = 1) :
    ‖(m : ℂ) + m * Complex.I‖ = 1 ∧ ‖(m : ℂ) - m * Complex.I‖ = 1 ∧
      ((m : ℂ) + m * Complex.I).re + ‖((m : ℂ) + m * Complex.I) - m‖ = 2 * m := by
  have hu : ∀ z : ℂ, z.re = m → (z.im = m ∨ z.im = -m) → ‖z‖ = 1 := by
    intro z hr hi
    have hs : ‖z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hr]
      rcases hi with h | h <;> rw [h] <;> linarith only [hm2]
    nlinarith only [hs, norm_nonneg z]
  refine ⟨hu _ (by simp) (Or.inl (by simp)), hu _ (by simp) (Or.inr (by simp)), ?_⟩
  rw [add_sub_cancel_left, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hm]
  simp
  ring

/-- No complex center lowers the maximum on these two points. -/
theorem optimal (m : ℝ) (b : ℂ) :
    2 * m ≤ ((m : ℂ) + m * Complex.I).re + ‖((m : ℂ) + m * Complex.I) - b‖ ∨
    2 * m ≤ ((m : ℂ) - m * Complex.I).re + ‖((m : ℂ) - m * Complex.I) - b‖ := by
  rcases le_total b.im 0 with h | h
  · left
    have ht := (le_abs_self _).trans (Complex.abs_im_le_norm (((m : ℂ) + m * Complex.I) - b))
    simp at ht ⊢
    linarith
  · right
    have ht := (neg_le_abs _).trans (Complex.abs_im_le_norm (((m : ℂ) - m * Complex.I) - b))
    simp at ht ⊢
    linarith

/-- Exponentiate and multiply the weighted pointwise estimates. -/
theorem weighted_exp {I : Type*} (S : Finset I) (m : ℝ) (hm : 0 ≤ m)
    (hm2 : 2 * m ^ 2 = 1) (w : I → ℝ) (z : I → ℂ) (x ε : I → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hz : ∀ i ∈ S, ‖z i‖ ≤ 1)
    (hx : ∀ i ∈ S, x i ≤ (z i).re + ε i) :
    Real.exp (∑ i ∈ S, w i * (x i - 1)) *
      Real.exp (∑ i ∈ S, w i * (‖z i - (m : ℂ)‖ - 1)) ≤
    Real.exp ((2 * m - 2) * (∑ i ∈ S, w i) + ∑ i ∈ S, w i * ε i) := by
  rw [← Real.exp_add, Real.exp_le_exp, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mul_comm (2 * m - 2), ← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  linarith only [disk_error m hm hm2 (z i) (hz i hi) (x i) (ε i) (hx i hi)]

end Tilt

/-! Sharp tilted distance for real data on the unit interval centered at zero. -/
namespace RealTilt
open Finset

/-- Bound the tilted distance on the real interval. -/
theorem interval (f c : ℝ) (hf : |f| ≤ 1) (hc : |c| ≤ 1) :
    f * c + |f - c| ≤ 1 := by
  obtain ⟨hf₁, hf₂⟩ := abs_le.mp hf
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  rcases le_total c f with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [mul_nonneg (sub_nonneg.mpr hf₂) (neg_le_iff_add_nonneg.mp hc₁)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [mul_nonneg (sub_nonneg.mpr hc₂) (neg_le_iff_add_nonneg.mp hf₁)]

/-- No competing center improves the extremal value on both test points. -/
theorem optimal (c : ℝ) (b : ℂ) :
    ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ 1 ≤ t * c + ‖(t : ℂ) - b‖ := by
  rcases le_total b.re c with h | h
  · refine ⟨1, Or.inl rfl, ?_⟩
    have he := Complex.re_le_norm (1 - b)
    simp at he ⊢
    linarith
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have he := (neg_le_abs _).trans (Complex.abs_re_le_norm (-1 - b))
    simp at he ⊢
    linarith

/-- Exponentiate and multiply the weighted pointwise estimates. -/
theorem weighted_exp {I : Type*} (S : Finset I) (w f c x ε : I → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hf : ∀ i ∈ S, |f i| ≤ 1) (hc : ∀ i ∈ S, |c i| ≤ 1)
    (hx : ∀ i ∈ S, x i ≤ f i * c i + ε i) :
    Real.exp (∑ i ∈ S, w i * (x i - 1)) *
      Real.exp (∑ i ∈ S, w i * (|f i - c i| - 1)) ≤
    Real.exp ((-1) * (∑ i ∈ S, w i) + ∑ i ∈ S, w i * ε i) := by
  rw [← Real.exp_add, Real.exp_le_exp, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mul_comm (-1 : ℝ), ← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  linarith only [interval (f i) (c i) (hf i hi) (hc i hi), hx i hi]

end RealTilt

/-! A two-moment test for proximity to the three phases 1, i and -i. -/
namespace PhaseTest
open Finset

def h (z : ℂ) : ℝ := 2 * z.re - (z ^ 2).re

theorem h_one : h 1 = 1 := by norm_num [h]

theorem h_I : h Complex.I = 1 := by norm_num [h, Complex.I_sq]

theorem h_neg_I : h (-Complex.I) = 1 := by norm_num [h, Complex.I_sq]

/-- The two-moment polynomial has Lipschitz constant four on the disk. -/
theorem lipschitz {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |h x - h y| ≤ 4 * ‖x - y‖ := by
  have hid : h x - h y = ((2 - (x + y)) * (x - y)).re := by
    rw [show (2 - (x + y)) * (x - y) = (x + x - x ^ 2) - (y + y - y ^ 2) by ring]
    simp only [h, Complex.sub_re, Complex.add_re]
    ring
  rw [hid]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc
    _ ≤ ‖(2 : ℂ)‖ + ‖x + y‖ := norm_sub_le _ _
    _ ≤ ‖(2 : ℂ)‖ + (1 + 1) := add_le_add_right ((norm_add_le _ _).trans (add_le_add hx hy)) _
    _ = _ := by norm_num

/-- An intermediate approximation b can be used before cancelling the
common unit phase a. Neither t nor s needs to have unit norm. -/
theorem phase_transfer {a : ℂ} (ha : ‖a‖ = 1) (t s b : ℂ) :
    ‖t - s‖ ≤ ‖t * a - b‖ + ‖b - s * a‖ := by
  simpa only [sub_add_sub_cancel, ← sub_mul, norm_mul, ha, mul_one] using
    norm_add_le (t * a - b) (b - s * a)

/-- The target phase may vary independently at each index. No
normalisation of the weights or strict positivity of E is needed. -/
theorem weighted_inverse {P : Type*} [Fintype P] {w : P → ℝ} {x y : P → ℂ} {E : ℝ}
    (hw : ∀ p, 0 ≤ w p) (hx : ∀ p, ‖x p‖ ≤ 1)
    (hy : ∀ p, y p = 1 ∨ y p = Complex.I ∨ y p = -Complex.I)
    (hE : ∑ p, w p * ‖x p - y p‖ ^ 2 ≤ E) :
    (∑ p, w p) - 4 * Real.sqrt (∑ p, w p) * Real.sqrt E ≤
      2 * (∑ p, w p * (x p).re) - ∑ p, w p * (x p ^ 2).re := by
  have hp (p : P) : 1 - h (x p) ≤ 4 * ‖x p - y p‖ := by
    have ht : h (y p) = 1 ∧ ‖y p‖ ≤ 1 := by
      rcases hy p with he | he | he <;> simp [he, h_one, h_I, h_neg_I]
    rw [← ht.1]
    simpa only [neg_sub] using (neg_le_abs (h (x p) - h (y p))).trans
      (lipschitz (hx p) ht.2)
  have hw0 : 0 ≤ ∑ p, w p := sum_nonneg fun p _ => hw p
  have hc : (∑ p, w p * ‖x p - y p‖) ^ 2 ≤ (∑ p, w p) * E := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hE hw0)
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun p _ => hw p)
      (fun p _ => mul_nonneg (hw p) (sq_nonneg _)) (fun p _ => by apply le_of_eq; ring)
  have hs := Real.sqrt_le_sqrt hc
  rw [Real.sqrt_sq (sum_nonneg fun p _ => mul_nonneg (hw p) (norm_nonneg _)),
    Real.sqrt_mul hw0] at hs
  apply sub_le_comm.mp
  calc
    _ = ∑ p, w p * (1 - h (x p)) := by
      simp only [h, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ p, 4 * (w p * ‖x p - y p‖) := by
      refine sum_le_sum fun p _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hp p) (hw p)
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left hs (by norm_num)

end PhaseTest

/-! Stability of the tilted disk bound at its two equality points. -/
namespace TiltGap
open Finset

theorem identity (m : ℝ) (hm2 : 2 * m ^ 2 = 1) (z : ℂ) :
    (z.re - m) ^ 2 + (1 - ‖z‖ ^ 2) =
      (2 * m - z.re - ‖z - (m : ℂ)‖) * (2 * m - z.re + ‖z - (m : ℂ)‖) := by
  conv_rhs => rw [mul_comm]
  rw [← sq_sub_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im]
  linarith only [hm2]

theorem gap (m : ℝ) (hm : 0 ≤ m) (hm2 : 2 * m ^ 2 = 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (z.re - m) ^ 2 + (1 - ‖z‖ ^ 2) ≤ 5 * (2 * m - z.re - ‖z - (m : ℂ)‖) := by
  have hm1 : m ≤ 1 := le_of_sq_le_sq (by linarith only [hm2]) zero_le_one
  have hr := (neg_le_abs z.re).trans ((Complex.abs_re_le_norm z).trans hz)
  have ht := Tilt.disk m hm hm2 z hz
  rw [identity m hm2 z, mul_comm (5 : ℝ)]
  apply mul_le_mul_of_nonneg_left
  · have hn := norm_sub_le z (m : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm] at hn
    linarith
  · linarith

noncomputable def sign (z : ℂ) : ℝ := if 0 ≤ z.im then 1 else -1

theorem sign_cases (z : ℂ) : sign z = 1 ∨ sign z = -1 := by
  unfold sign
  split <;> simp

/-- Choose the vertex on the same side of the real axis as z. -/
theorem near (m : ℝ) (hm : 0 ≤ m) (hm2 : 2 * m ^ 2 = 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖z - ((m : ℂ) + (sign z : ℂ) * m * Complex.I)‖ ^ 2 ≤
      44 * (2 * m - z.re - ‖z - (m : ℂ)‖) := by
  let r := ‖z - (m : ℂ)‖
  let a := z.re - m
  let t := 2 * m - z.re - r
  have ht : 0 ≤ t := by unfold t r; linarith only [Tilt.disk m hm hm2 z hz]
  have ht3 : t ≤ 3 := by
    have hm1 : m ≤ 1 := le_of_sq_le_sq (by linarith only [hm2]) zero_le_one
    have hr := (neg_le_abs z.re).trans ((Complex.abs_re_le_norm z).trans hz)
    unfold t r
    linarith only [hm1, hr, norm_nonneg (z - (m : ℂ))]
  have ha : a ^ 2 ≤ 5 * t := by
    exact le_trans (le_add_of_nonneg_right (sub_nonneg.mpr
      (by simpa using pow_le_pow_left₀ (norm_nonneg _) hz 2))) (gap m hm hm2 z hz)
  have hr2 : r ^ 2 = a ^ 2 + |z.im| ^ 2 := by
    unfold r a
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, sq_abs, sq, sq]
  have hb : |z.im| ≤ r := by
    simpa [r] using Complex.abs_im_le_norm (z - (m : ℂ))
  have hd : (r - |z.im|) ^ 2 ≤ a ^ 2 := by
    linarith only [hr2, mul_nonneg (abs_nonneg z.im) (sub_nonneg.mpr hb)]
  have htri : (|z.im| - m) ^ 2 ≤ 3 * ((r - |z.im|) ^ 2 + a ^ 2 + t ^ 2) := by
    have he : |z.im| - m = -((r - |z.im|) + a + t) := by unfold a t; ring
    rw [he, neg_sq]
    linarith only [sq_nonneg ((r - |z.im|) - a), sq_nonneg (a - t),
      sq_nonneg (t - (r - |z.im|))]
  have he : ‖z - ((m : ℂ) + (sign z : ℂ) * m * Complex.I)‖ ^ 2 =
      a ^ 2 + (|z.im| - m) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    by_cases h : 0 ≤ z.im
    · simp [sign, h, abs_of_nonneg h, a, sq]
    · simp [sign, h, abs_of_neg (lt_of_not_ge h), a]
      ring
  rw [he]
  change _ ≤ 44 * t
  linarith only [ha, hd, htri, mul_le_mul_of_nonneg_left ht3 ht]

/-- The weighted sum of deficits controls squared distances to the selected vertices. -/
theorem weighted_near {I : Type*} (S : Finset I) (m : ℝ) (hm : 0 ≤ m)
    (hm2 : 2 * m ^ 2 = 1) (w : I → ℝ) (z : I → ℂ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hz : ∀ i ∈ S, ‖z i‖ ≤ 1) :
    (∑ i ∈ S, w i * ‖z i - ((m : ℂ) + (sign (z i) : ℂ) * m * Complex.I)‖ ^ 2) ≤
      44 * ∑ i ∈ S, w i * (2 * m - (z i).re - ‖z i - (m : ℂ)‖) := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm (44 : ℝ)]
  exact mul_le_mul_of_nonneg_left (near m hm hm2 (z i) (hz i hi)) (hw i hi)

end TiltGap

/-! Joint near-equality of two tilted disk inequalities forces a phase test. -/
namespace JointPhaseGap
open Finset TiltGap

noncomputable def vertex (m : ℝ) (z : ℂ) : ℂ :=
  (m : ℂ) + (sign z : ℂ) * m * Complex.I

theorem vertex_unit (m : ℝ) (hm2 : 2 * m ^ 2 = 1) (z : ℂ) :
    ‖vertex m z‖ = 1 := by
  have hs : ‖vertex m z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rcases sign_cases z with h | h <;> simp [vertex, h] <;> linarith only [hm2]
  exact le_antisymm (le_of_sq_le_sq (by simpa using hs.le) zero_le_one)
    (le_of_sq_le_sq (by simpa using hs.ge) (norm_nonneg _))

theorem vertex_ratio (m : ℝ) (u v : ℂ) :
    ∃ y : ℂ, (y = 1 ∨ y = Complex.I ∨ y = -Complex.I) ∧
      y * vertex m v = vertex m u := by
  rcases sign_cases u with hu | hu <;> rcases sign_cases v with hv | hv
  · exact ⟨1, Or.inl rfl, by simp [vertex, hu, hv]⟩
  · refine ⟨Complex.I, Or.inr (Or.inl rfl), ?_⟩
    apply Complex.ext <;> simp [vertex, hu, hv]
  · refine ⟨-Complex.I, Or.inr (Or.inr rfl), ?_⟩
    apply Complex.ext <;> simp [vertex, hu, hv]
  · exact ⟨1, Or.inl rfl, by simp [vertex, hu, hv]⟩

/-- An exact rotation between two disk points is close to one of three phases at small deficit. -/
theorem joint_near (m : ℝ) (hm : 0 ≤ m) (hm2 : 2 * m ^ 2 = 1)
    (W u v : ℂ) (hW : ‖W‖ = 1) (hv : ‖v‖ ≤ 1) (hu : u = W * v) :
    ∃ y : ℂ, (y = 1 ∨ y = Complex.I ∨ y = -Complex.I) ∧
      ‖W - y‖ ^ 2 ≤ 88 * ((2 * m - u.re - ‖u - (m : ℂ)‖) +
        (2 * m - v.re - ‖v - (m : ℂ)‖)) := by
  obtain ⟨y, hy, he⟩ := vertex_ratio m u v
  refine ⟨y, hy, ?_⟩
  have hu1 : ‖u‖ ≤ 1 := by simpa [hu, norm_mul, hW] using hv
  have ht := PhaseTest.phase_transfer (vertex_unit m hm2 v) W y u
  rw [he, show W * vertex m v - u = W * (vertex m v - v) by rw [mul_sub, ← hu],
    norm_mul, hW, one_mul, norm_sub_rev (vertex m v)] at ht
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
  unfold vertex
  have hs := sq_nonneg (‖v - vertex m v‖ - ‖u - vertex m u‖)
  unfold vertex at hs
  linarith only [near m hm hm2 u hu1, near m hm hm2 v hv, hs]

/-- Test exact relative rotations by the first two real moments with nonnegative weights. -/
theorem joint_phase_gap {P : Type*} [Fintype P] (m : ℝ) (hm : 0 ≤ m)
    (hm2 : 2 * m ^ 2 = 1) (w : P → ℝ) (W z₁ z₂ : P → ℂ)
    (hw : ∀ p, 0 ≤ w p) (hW : ∀ p, ‖W p‖ = 1) (hz₂ : ∀ p, ‖z₂ p‖ ≤ 1)
    (hz₁ : ∀ p, z₁ p = W p * z₂ p) :
    (∑ p, w p) - 4 * Real.sqrt (∑ p, w p) * Real.sqrt (88 *
      ((∑ p, w p * (2 * m - (z₁ p).re - ‖z₁ p - (m : ℂ)‖)) +
       (∑ p, w p * (2 * m - (z₂ p).re - ‖z₂ p - (m : ℂ)‖)))) ≤
      2 * (∑ p, w p * (W p).re) - ∑ p, w p * (W p ^ 2).re := by
  choose y hy he using fun p => joint_near m hm hm2 (W p) (z₁ p) (z₂ p)
    (hW p) (hz₂ p) (hz₁ p)
  refine PhaseTest.weighted_inverse hw (fun p => (hW p).le) hy ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [← mul_add, mul_left_comm (88 : ℝ)]
  exact mul_le_mul_of_nonneg_left (he p) (hw p)

end JointPhaseGap

/-! The two disk variables may disagree after rotation, in weighted mean square. -/
namespace NoisyPhaseGap
open Finset TiltGap JointPhaseGap

/-- Allow a squared error for disagreement after rotation. -/
theorem noisy_near (m : ℝ) (hm : 0 ≤ m) (hm2 : 2 * m ^ 2 = 1)
    (W u v : ℂ) (hW : ‖W‖ = 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ∃ y : ℂ, (y = 1 ∨ y = Complex.I ∨ y = -Complex.I) ∧
      ‖W - y‖ ^ 2 ≤ 132 * ((2 * m - u.re - ‖u - (m : ℂ)‖) +
        (2 * m - v.re - ‖v - (m : ℂ)‖)) + 3 * ‖u - W * v‖ ^ 2 := by
  obtain ⟨y, hy, he⟩ := vertex_ratio m u v
  refine ⟨y, hy, ?_⟩
  have ht := PhaseTest.phase_transfer (vertex_unit m hm2 v) W y u
  rw [he] at ht
  have htri := norm_add_le (W * vertex m v - W * v) (W * v - u)
  rw [sub_add_sub_cancel, ← mul_sub, norm_mul, hW, one_mul,
    norm_sub_rev (vertex m v), norm_sub_rev (W * v)] at htri
  have h := ht.trans (add_le_add_left htri _)
  have h3 (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    linarith only [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  refine ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans (h3 _ _ _)).trans ?_
  unfold vertex
  linarith only [near m hm hm2 u hu, near m hm hm2 v hv]

variable {P : Type*} [Fintype P]

/-- Separate the two disk deficits from the weighted squared rotation error. -/
theorem noisy_phase_gap (m : ℝ) (hm : 0 ≤ m) (hm2 : 2 * m ^ 2 = 1)
    (w : P → ℝ) (W z₁ z₂ : P → ℂ) (hw : ∀ p, 0 ≤ w p)
    (hW : ∀ p, ‖W p‖ = 1) (hz₁ : ∀ p, ‖z₁ p‖ ≤ 1) (hz₂ : ∀ p, ‖z₂ p‖ ≤ 1) :
    (∑ p, w p) - 4 * Real.sqrt (∑ p, w p) * Real.sqrt (132 *
      ((∑ p, w p * (2 * m - (z₁ p).re - ‖z₁ p - (m : ℂ)‖)) +
       (∑ p, w p * (2 * m - (z₂ p).re - ‖z₂ p - (m : ℂ)‖))) +
       3 * ∑ p, w p * ‖z₁ p - W p * z₂ p‖ ^ 2) ≤
      2 * (∑ p, w p * (W p).re) - ∑ p, w p * (W p ^ 2).re := by
  choose y hy he using fun p => noisy_near m hm hm2 (W p) (z₁ p) (z₂ p)
    (hW p) (hz₁ p) (hz₂ p)
  refine PhaseTest.weighted_inverse hw (fun p => (hW p).le) hy ?_
  rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← mul_add, mul_left_comm (132 : ℝ), mul_left_comm (3 : ℝ), ← mul_add]
  exact mul_le_mul_of_nonneg_left (he p) (hw p)

/-- If the moment test is at most T, a positive shortfall below S
forces combined disk loss even after paying for the rotation error. -/
theorem loss_lower_bound {S T D E : ℝ} (hS : 0 < S) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h : S - 4 * Real.sqrt S * Real.sqrt (132 * D + 3 * E) ≤ T) :
    (max 0 (S - T) ^ 2 / (16 * S) - 3 * E) / 132 ≤ D := by
  have hn : 0 ≤ 132 * D + 3 * E := add_nonneg (mul_nonneg (by norm_num) hD) (mul_nonneg (by norm_num) hE)
  have ha : max 0 (S - T) ≤ 4 * Real.sqrt S * Real.sqrt (132 * D + 3 * E) :=
    max_le (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      (sub_le_comm.mp h)
  have hb := pow_le_pow_left₀ (le_max_left _ _) ha 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hS.le, Real.sq_sqrt hn] at hb
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 132), sub_le_iff_le_add,
    div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hS)]
  linarith only [hb]

end NoisyPhaseGap

/-! Two predictions fitted to the same data give a test on their relative phase. -/
namespace ObservedPhase
open Finset
open scoped ComplexConjugate

variable {P X : Type*} [Fintype X]

noncomputable def weight (a : P → X → ℝ) (U : P → X → ℂ) (p : P) : ℝ :=
  ∑ x, a p x * ‖U p x‖ ^ 2

noncomputable def loss [Fintype P] (a : P → X → ℝ) (U V : P → X → ℂ) (f : P → ℂ) : ℝ :=
  ∑ p, ∑ x, a p x * ‖V p x - U p x * f p‖ ^ 2

noncomputable def deficit [Fintype P] (m : ℝ) (w : P → ℝ) (z : P → ℂ) : ℝ :=
  ∑ p, w p * (2 * m - (z p).re - ‖z p - (m : ℂ)‖)

theorem sample_error (u v f g c d : ℂ) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
    ‖u‖ ^ 2 * ‖f * c - (c * conj d) * (g * d)‖ ^ 2 ≤
      2 * (‖v - u * f‖ ^ 2 + ‖v - u * g‖ ^ 2) := by
  have hrot : (c * conj d) * (g * d) = g * c := by
    rw [show (c * conj d) * (g * d) = g * c * (d * conj d) by ring]
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hd]
  rw [hrot, ← sub_mul, norm_mul, hc, mul_one, ← mul_pow, ← norm_mul,
    show u * (f - g) = (v - u * g) - (v - u * f) by ring]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  linarith only [sq_nonneg (‖v - u * g‖ - ‖v - u * f‖)]

variable [Fintype P]

/-- The predictions need not lie in the unit disk for the error comparison. -/
theorem observed_error (a : P → X → ℝ) (U V : P → X → ℂ) (f g c d : P → ℂ)
    (ha : ∀ p x, 0 ≤ a p x) (hc : ∀ p, ‖c p‖ = 1) (hd : ∀ p, ‖d p‖ = 1) :
    (∑ p, weight a U p * ‖f p * c p - (c p * conj (d p)) * (g p * d p)‖ ^ 2) ≤
      2 * (loss a U V f + loss a U V g) := by
  unfold loss weight
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [sum_mul, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_assoc, ← mul_add, mul_left_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (sample_error (U p x) (V p x) (f p) (g p) (c p) (d p) (hc p) (hd p)) (ha p x)

/-- Estimate the phase test using the errors of two fits to the same observations. -/
theorem observed_phase_gap (m : ℝ) (hm : 0 ≤ m) (hm2 : 2 * m ^ 2 = 1)
    (a : P → X → ℝ) (U V : P → X → ℂ) (f g c d : P → ℂ)
    (ha : ∀ p x, 0 ≤ a p x) (hc : ∀ p, ‖c p‖ = 1) (hd : ∀ p, ‖d p‖ = 1)
    (hf : ∀ p, ‖f p‖ ≤ 1) (hg : ∀ p, ‖g p‖ ≤ 1) :
    (∑ p, weight a U p) - 4 * Real.sqrt (∑ p, weight a U p) *
      Real.sqrt (132 * (deficit m (weight a U) (fun p => f p * c p) +
        deficit m (weight a U) (fun p => g p * d p)) +
        6 * (loss a U V f + loss a U V g)) ≤
      2 * (∑ p, weight a U p * (c p * conj (d p)).re) -
        ∑ p, weight a U p * ((c p * conj (d p)) ^ 2).re := by
  have hw (p : P) : 0 ≤ weight a U p :=
    sum_nonneg fun x _ => mul_nonneg (ha p x) (sq_nonneg _)
  have hj := NoisyPhaseGap.noisy_phase_gap m hm hm2 (weight a U)
    (fun p => c p * conj (d p)) (fun p => f p * c p) (fun p => g p * d p) hw
    (fun p => by simp [hc, hd])
    (fun p => by simpa only [norm_mul, hc, mul_one] using hf p)
    (fun p => by simpa only [norm_mul, hd, mul_one] using hg p)
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) _) hj
  unfold deficit
  refine add_le_add_right ?_ _
  linarith only [observed_error a U V f g c d ha hc hd]

end ObservedPhase

/-! Replacing the observed weights by common upper weights costs at most
four times the missing mass in the two-moment test. -/
namespace MissingPhase
open Finset ObservedPhase PhaseTest
open scoped ComplexConjugate

theorem h_lower {z : ℂ} (hz : ‖z‖ ≤ 1) : -3 ≤ h z := by
  have ha := (neg_le_abs z.re).trans ((Complex.abs_re_le_norm z).trans hz)
  have hb := (le_abs_self (z ^ 2).re).trans (Complex.abs_re_le_norm (z ^ 2))
  rw [norm_pow] at hb
  unfold h
  linarith only [ha, hb, pow_le_pow_left₀ (norm_nonneg _) hz 2]

variable {P : Type*} [Fintype P]

/-- Compare the moment tests under ordered weights on the same unit disk data. -/
theorem missing_mass (b w : P → ℝ) (W : P → ℂ) (hb : ∀ p, w p ≤ b p)
    (hW : ∀ p, ‖W p‖ ≤ 1) :
    (∑ p, b p) - (∑ p, b p * h (W p)) - 4 * ((∑ p, b p) - ∑ p, w p) ≤
      (∑ p, w p) - ∑ p, w p * h (W p) := by
  simp only [← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun p _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (h_lower (hW p)) (sub_nonneg.mpr (hb p))]

/-- Pay four times the mass missing relative to a common upper envelope. -/
theorem missing_phase_gap {X : Type*} [Fintype X]
    (m : ℝ) (hm : 0 ≤ m) (hm2 : 2 * m ^ 2 = 1)
    (a : P → X → ℝ) (U V : P → X → ℂ) (f g c d : P → ℂ) (b : P → ℝ)
    (ha : ∀ p x, 0 ≤ a p x) (hc : ∀ p, ‖c p‖ = 1) (hd : ∀ p, ‖d p‖ = 1)
    (hf : ∀ p, ‖f p‖ ≤ 1) (hg : ∀ p, ‖g p‖ ≤ 1) (hb : ∀ p, weight a U p ≤ b p) :
    (∑ p, b p) - (∑ p, b p * h (c p * conj (d p))) -
      4 * ((∑ p, b p) - ∑ p, weight a U p) ≤
      4 * Real.sqrt (∑ p, weight a U p) *
        Real.sqrt (132 * (deficit m (weight a U) (fun p => f p * c p) +
          deficit m (weight a U) (fun p => g p * d p)) +
          6 * (loss a U V f + loss a U V g)) := by
  refine (missing_mass b (weight a U) (fun p => c p * conj (d p)) hb
    (fun p => by simp [hc, hd])).trans ?_
  apply sub_le_comm.mp
  refine (observed_phase_gap m hm hm2 a U V f g c d ha hc hd hf hg).trans_eq ?_
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by unfold h; ring

end MissingPhase

end GoldbachCircleToolkit.TiltedPhase
