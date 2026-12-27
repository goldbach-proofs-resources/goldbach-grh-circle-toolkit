/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Transfer finite conditional second moments to selected complex matrix tests and bound Gram perturbations.
Use Cylinder.cylinder_bound for pair-dependent observations or AdaptiveTransfer.quadratic
for a direction chosen after the matrix has been observed.
-/

namespace GoldbachCircleToolkit.ConditionalMatrixTest

/-! Second moments on selected ordered pairs with no factor for the label count. -/
namespace ExchangeGram
open Finset

variable {I A : Type*}

theorem pair_bound (t : Finset A) (μ x y q : A → ℝ) {g : ℝ}
    (hμ : ∀ a ∈ t, 0 ≤ μ a) (hq : ∑ a ∈ t, μ a * q a ^ 2 ≤ g) :
    (∑ a ∈ t, μ a * x a * y a * q a) ^ 2 ≤
      g * ∑ a ∈ t, μ a * (x a ^ 2 * y a ^ 2) := by
  have hn (a : A) (ha : a ∈ t) : 0 ≤ μ a * (x a ^ 2 * y a ^ 2) :=
    mul_nonneg (hμ a ha) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (sum_nonneg hn))
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul t (fun a ha => mul_nonneg (hμ a ha)
    (sq_nonneg _)) hn (fun a _ => by apply le_of_eq; ring)

/-- The pair set need not be symmetric. Moment bounds on its complement
are unnecessary. Both x and Q can be signed. The nonnegative budget g
also covers the empty set of selected pairs. -/
theorem exchange_gram (s : Finset I) (t : Finset A) (bad : Finset (I × I))
    (μ : A → ℝ) (x : I → A → ℝ) (Q : I → I → A → ℝ) {g : ℝ}
    (hbad : bad ⊆ s ×ˢ s) (hμ : ∀ a ∈ t, 0 ≤ μ a) (hg : 0 ≤ g)
    (hQ : ∀ p ∈ bad, ∑ a ∈ t, μ a * Q p.1 p.2 a ^ 2 ≤ g) :
    (∑ p ∈ bad, (∑ a ∈ t, μ a * x p.1 a * x p.2 a * Q p.1 p.2 a) ^ 2) ≤
      g * ∑ a ∈ t, μ a * (∑ i ∈ s, x i a ^ 2) ^ 2 := by
  calc
    _ ≤ ∑ p ∈ bad, g * ∑ a ∈ t, μ a * (x p.1 a ^ 2 * x p.2 a ^ 2) :=
      sum_le_sum fun p hp => pair_bound t μ (x p.1) (x p.2) (Q p.1 p.2) hμ (hQ p hp)
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun a ha => ?_) hg
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hμ a ha)
      refine (sum_le_sum_of_subset_of_nonneg hbad (fun p _ _ =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq ?_
      rw [sum_product, sq (∑ i ∈ s, x i a ^ 2), sum_mul]
      exact sum_congr rfl fun i _ => (mul_sum s (fun j => x j a ^ 2) (x i a ^ 2)).symm

end ExchangeGram

/-! Conditional estimates may use a different set of observed coordinates
for each ordered pair. Only the weighted transfers need to agree. -/
namespace Cylinder
open Finset

variable {I X : Type*}

/-- Single pair. The two conditional norms may depend on both labels.
The product comparison only needs to hold after testing by the two weights. -/
theorem pair_of_transfer (t : Finset X) (μ u w v r c a b : X → ℝ)
    (hμ : ∀ x ∈ t, 0 ≤ μ x)
    (hc : ∑ x ∈ t, μ x * u x * w x * c x ≤
      ∑ x ∈ t, μ x * u x * w x * a x * b x)
    (hb : ∑ x ∈ t, μ x * (u x ^ 2 * b x ^ 2) ≤
      ∑ x ∈ t, μ x * (u x ^ 2 * r x))
    (ha : ∑ x ∈ t, μ x * (w x ^ 2 * a x ^ 2) ≤
      ∑ x ∈ t, μ x * (w x ^ 2 * v x)) :
    ∑ x ∈ t, μ x * u x * w x * c x ≤
      (∑ x ∈ t, μ x * (u x ^ 2 * r x + w x ^ 2 * v x)) / 2 := by
  refine hc.trans ?_
  simp only [mul_add, sum_add_distrib]
  apply le_div_iff₀ (by norm_num : (0 : ℝ) < 2) |>.mpr
  refine le_trans ?_ (add_le_add hb ha)
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  linarith only [mul_nonneg (hμ x hx) (sq_nonneg (u x * b x - w x * a x))]

/-- No positivity assumptions on the labels or the pair kernel are needed
once the pair estimates are supplied. -/
theorem cylinder_bound (s : Finset I) (t : Finset X) (μ : X → ℝ)
    (z v : I → X → ℝ) (c : I → I → X → ℝ)
    (hμ : ∀ x ∈ t, 0 ≤ μ x)
    (hz : ∀ x ∈ t, ∑ i ∈ s, z i x ^ 2 ≤ 1)
    (hv : ∀ i ∈ s, ∀ x ∈ t, 0 ≤ v i x)
    (hp : ∀ i ∈ s, ∀ j ∈ s, ∑ x ∈ t, μ x * z i x * z j x * c i j x ≤
      (∑ x ∈ t, μ x * (z i x ^ 2 * v j x + z j x ^ 2 * v i x)) / 2) :
    ∑ i ∈ s, ∑ j ∈ s, ∑ x ∈ t, μ x * z i x * z j x * c i j x ≤
      ∑ x ∈ t, μ x * ∑ i ∈ s, v i x := by
  refine le_trans (sum_le_sum fun i hi => sum_le_sum fun j hj => hp i hi j hj) ?_
  let F (i j : I) := ∑ x ∈ t, μ x * (z i x ^ 2 * v j x)
  have hF : ∑ i ∈ s, ∑ j ∈ s, F i j ≤ ∑ x ∈ t, μ x * ∑ i ∈ s, v i x := by
    unfold F
    simp_rw [show ∀ i : I, (∑ j ∈ s, ∑ x ∈ t, μ x * (z i x ^ 2 * v j x)) =
      ∑ x ∈ t, ∑ j ∈ s, μ x * (z i x ^ 2 * v j x) from fun _ => sum_comm]
    rw [sum_comm]
    refine sum_le_sum fun x hx => ?_
    simp_rw [← mul_sum, ← sum_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
      (sum_nonneg fun i hi => hv i hi x hx) (hz x hx)) (hμ x hx)
  simp only [mul_add, sum_add_distrib, div_eq_mul_inv, ← sum_mul]
  change ((∑ i ∈ s, ∑ j ∈ s, F i j) + (∑ i ∈ s, ∑ j ∈ s, F j i)) * (2 : ℝ)⁻¹ ≤ _
  rw [sum_comm (s := s) (t := s) (f := fun i j => F j i)]
  linarith only [hF]

end Cylinder

/-! Subprobability averaging and quadratic tests of a masked complex matrix. -/
namespace AdaptiveTransfer
open Finset
open scoped ComplexConjugate

variable {D I : Type*}

theorem mean_error (s : Finset D) (μ γ : D → ℝ) {δ : ℝ}
    (hμ : ∀ d ∈ s, 0 ≤ μ d) (hm : ∑ d ∈ s, μ d ≤ 1)
    (hδ : 0 ≤ δ) (hv : ∑ d ∈ s, μ d * γ d ^ 2 ≤ δ ^ 2) :
    ∑ d ∈ s, μ d * γ d ≤ δ := by
  apply le_of_sq_le_sq _ hδ
  have hn (d : D) (hd : d ∈ s) : 0 ≤ μ d * γ d ^ 2 :=
    mul_nonneg (hμ d hd) (sq_nonneg _)
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul s hμ hn
    (r := fun d => μ d * γ d) (fun d _ => by apply le_of_eq; ring)).trans ?_
  exact (mul_le_of_le_one_left (sum_nonneg hn) hm).trans hv

/-- Aggregate conditional estimates against a subprobability measure with a quadratic error budget. -/
theorem average (s : Finset D) (μ E R γ : D → ℝ) {c G δ : ℝ}
    (hμ : ∀ d ∈ s, 0 ≤ μ d) (hm : ∑ d ∈ s, μ d ≤ 1)
    (hδ : 0 ≤ δ) (hv : ∑ d ∈ s, μ d * γ d ^ 2 ≤ δ ^ 2)
    (hG : 0 ≤ G) (hr : ∀ d ∈ s, R d ≤ c * E d + G * γ d) :
    (∑ d ∈ s, μ d * R d) ≤ c * (∑ d ∈ s, μ d * E d) + G * δ := by
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mean_error s μ γ hμ hm hδ hv) hG))
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun d hd => (mul_le_mul_of_nonneg_left (hr d hd) (hμ d hd)).trans_eq ?_
  ring

/-- Bound the squared response of a unit-ball direction by the squared Frobenius norm. -/
theorem quadratic (t : Finset I) (z : I → ℂ) (M : I → I → ℂ)
    (hz : ∑ i ∈ t, ‖z i‖ ^ 2 ≤ 1) :
    ‖∑ i ∈ t, ∑ j ∈ t, conj (z i) * M i j * z j‖ ^ 2 ≤
      ∑ i ∈ t, ∑ j ∈ t, ‖M i j‖ ^ 2 := by
  have hn (i : I) (_ : i ∈ t) : 0 ≤ ∑ j ∈ t, ‖M i j‖ ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine le_trans ?_ (mul_le_of_le_one_left (sum_nonneg hn) hz)
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul t (fun _ _ => sq_nonneg _) hn ?_
  intro i hi
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have he : (∑ j ∈ t, ‖conj (z i) * M i j * z j‖) =
      ‖z i‖ * ∑ j ∈ t, ‖z j‖ * ‖M i j‖ := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
    ring
  rw [he, mul_pow]
  exact mul_le_mul_of_nonneg_left ((sum_mul_sq_le_sq_mul_sq t (fun j => ‖z j‖)
    (fun j => ‖M i j‖)).trans (mul_le_of_le_one_left (hn i hi) hz)) (sq_nonneg _)

end AdaptiveTransfer

/-! Conditional second moments with a label-dependent test on each output.
The variance argument never divides by the marginal mass. -/
namespace SelectedPhase
open Finset

variable {U M I : Type*}

theorem jensen (s : Finset U) (w x : U → ℝ) (v y : ℝ)
    (hw : ∀ u ∈ s, 0 ≤ w u) (hv : v = ∑ u ∈ s, w u)
    (hy : v * y = ∑ u ∈ s, w u * x u) :
    v * y ^ 2 ≤ ∑ u ∈ s, w u * x u ^ 2 := by
  apply sub_nonneg.mp
  have he : (∑ u ∈ s, w u * x u ^ 2) - v * y ^ 2 =
      ∑ u ∈ s, w u * (x u - y) ^ 2 := by
    calc
      _ = (∑ u ∈ s, w u * x u ^ 2) - v * y * (2 * y) + v * y ^ 2 := by ring
      _ = _ := by
        rw [hy, hv, sum_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun u _ => by ring
  rw [he]
  exact sum_nonneg fun u hu => mul_nonneg (hw u hu) (sq_nonneg _)

/-- Apply a different test to each label after conditional averaging, including zero columns. -/
theorem selected (s : Finset U) (t : Finset M) (a : Finset I)
    (μ : U → M → ℝ) (ν : M → ℝ) (θ : U → ℝ)
    (q : I → M → ℝ) (X : I → U → ℝ) (Y : I → M → ℝ) {B : ℝ}
    (hμ : ∀ u ∈ s, ∀ m ∈ t, 0 ≤ μ u m)
    (hν : ∀ m ∈ t, ν m = ∑ u ∈ s, μ u m)
    (hθ : ∀ u ∈ s, 0 ≤ θ u)
    (hq : ∀ u ∈ s, ∀ i ∈ a, ∑ m ∈ t, μ u m * q i m ^ 2 ≤ θ u)
    (hX : ∀ u ∈ s, ∑ i ∈ a, X i u ^ 2 ≤ B)
    (hY : ∀ i ∈ a, ∀ m ∈ t, ν m * Y i m = ∑ u ∈ s, μ u m * X i u) :
    (∑ m ∈ t, ν m * ∑ i ∈ a, q i m ^ 2 * Y i m ^ 2) ≤ B * ∑ u ∈ s, θ u := by
  calc
    _ ≤ ∑ m ∈ t, ∑ i ∈ a, ∑ u ∈ s, X i u ^ 2 * (μ u m * q i m ^ 2) := by
      refine sum_le_sum fun m hm => ?_
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hj := jensen s (fun u => μ u m) (X i) (ν m) (Y i m)
        (fun u hu => hμ u hu m hm) (hν m hm) (hY i hi m hm)
      rw [mul_left_comm]
      refine (mul_le_mul_of_nonneg_left hj (sq_nonneg (q i m))).trans_eq ?_
      rw [mul_sum]
      exact sum_congr rfl fun u _ => by ring
    _ = ∑ u ∈ s, ∑ i ∈ a, X i u ^ 2 * ∑ m ∈ t, μ u m * q i m ^ 2 := by
      rw [sum_comm, sum_comm (s := s) (t := a)]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun u _ => (mul_sum _ _ _).symm
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun u hu => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hX u hu) (hθ u hu))
      rw [sum_mul]
      exact sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hq u hu i hi) (sq_nonneg _)

end SelectedPhase

/-! Stability of finite weighted complex Gram matrices in squared Frobenius norm. -/
namespace GramPerturb
open Finset
open scoped ComplexConjugate

variable {A I : Type*} (S : Finset A) (T : Finset I) (μ : A → ℝ)

noncomputable def C (z : A → I → ℂ) (i j : I) : ℂ :=
  ∑ a ∈ S, (μ a : ℂ) * z a i * conj (z a j)

noncomputable def column (z : A → I → ℂ) (i : I) : ℝ :=
  ∑ a ∈ S, μ a * ‖z a i‖ ^ 2

theorem sum_column (z : A → I → ℂ) :
    (∑ i ∈ T, column S μ z i) = ∑ a ∈ S, μ a * ∑ i ∈ T, ‖z a i‖ ^ 2 := by
  simp only [column, mul_sum]
  rw [sum_comm]

variable (hμ : ∀ a ∈ S, 0 ≤ μ a)
include hμ

theorem cross (f g : A → ℂ) :
    ‖∑ a ∈ S, (μ a : ℂ) * f a * conj (g a)‖ ^ 2 ≤
      (∑ a ∈ S, μ a * ‖f a‖ ^ 2) * ∑ a ∈ S, μ a * ‖g a‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (fun a ha => mul_nonneg (hμ a ha) (sq_nonneg _))
    (fun a ha => mul_nonneg (hμ a ha) (sq_nonneg _)) ?_
  intro a ha
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hμ a ha)]
  exact le_of_eq (by ring)

theorem entry (z x : A → I → ℂ) (i j : I) :
    ‖C S μ z i j - C S μ x i j‖ ^ 2 ≤
      2 * (column S μ (z - x) i * column S μ z j +
        column S μ x i * column S μ (z - x) j) := by
  let u := ∑ a ∈ S, (μ a : ℂ) * (z - x) a i * conj (z a j)
  let v := ∑ a ∈ S, (μ a : ℂ) * x a i * conj ((z - x) a j)
  have hid : C S μ z i j - C S μ x i j = u + v := by
    unfold C u v
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [Pi.sub_apply, map_sub]
    ring
  have hu : ‖u‖ ^ 2 ≤ column S μ (z - x) i * column S μ z j :=
    cross S μ hμ (fun a => (z - x) a i) (fun a => z a j)
  have hv : ‖v‖ ^ 2 ≤ column S μ x i * column S μ (z - x) j :=
    cross S μ hμ (fun a => x a i) (fun a => (z - x) a j)
  rw [hid]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans ?_
  linarith only [hu, hv, sq_nonneg (‖u‖ - ‖v‖)]

/-- Bound the full squared Gram error by twice the perturbation energy times the combined energy. -/
theorem stability (z x : A → I → ℂ) :
    (∑ i ∈ T, ∑ j ∈ T, ‖C S μ z i j - C S μ x i j‖ ^ 2) ≤
      2 * (∑ a ∈ S, μ a * ∑ i ∈ T, ‖z a i - x a i‖ ^ 2) *
        (∑ a ∈ S, μ a * ∑ i ∈ T, (‖z a i‖ ^ 2 + ‖x a i‖ ^ 2)) := by
  refine (sum_le_sum (s := T) fun i _ => sum_le_sum (s := T) fun j _ =>
    entry S μ hμ z x i j).trans_eq ?_
  simp only [← mul_sum, sum_add_distrib, ← sum_mul]
  have he := sum_column S T μ (z - x)
  simp only [Pi.sub_apply] at he
  rw [he, sum_column, sum_column]
  simp only [mul_add, sum_add_distrib]
  ring

end GramPerturb

/-! Signed weighted second moments and the reciprocal lcm kernel. -/
namespace DivisorSecond
open Finset
open scoped ComplexConjugate

variable {E K W : Type*}

/-- Finite weighted Gram identity with possibly complex rows. -/
theorem factor (s : Finset E) (t : Finset K) (a : E → ℂ)
    (P : E → E → ℂ) (φ : K → ℝ) (R : K → E → ℂ)
    (h : ∀ e ∈ s, ∀ f ∈ s, P e f =
      ∑ k ∈ t, (φ k : ℂ) * R k e * conj (R k f)) :
    (∑ e ∈ s, ∑ f ∈ s, P e f * a e * conj (a f)) =
      ((∑ k ∈ t, φ k * ‖∑ e ∈ s, R k e * a e‖ ^ 2 : ℝ) : ℂ) := by
  refine Eq.trans (sum_congr rfl fun e he => sum_congr rfl fun f hf =>
    congrArg (fun p => p * a e * conj (a f)) (h e he f hf)) ?_
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, map_sum, map_mul, sum_mul, mul_sum]
  conv_lhs =>
    enter [2, e]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl

theorem real_factor (s : Finset E) (t : Finset K) (a : E → ℂ)
    (P : E → E → ℝ) (φ : K → ℝ) (R : K → E → ℝ)
    (h : ∀ e ∈ s, ∀ f ∈ s, P e f = ∑ k ∈ t, φ k * R k e * R k f) :
    (∑ e ∈ s, ∑ f ∈ s, (P e f : ℂ) * a e * conj (a f)) =
      ((∑ k ∈ t, φ k * ‖∑ e ∈ s, (R k e : ℂ) * a e‖ ^ 2 : ℝ) : ℂ) := by
  apply factor s t a (fun e f => (P e f : ℂ)) φ (fun k e => (R k e : ℂ))
  intro e he f hf
  simp only [h e he f hf, Complex.ofReal_sum, Complex.ofReal_mul, Complex.conj_ofReal]

/-- Two row families with matching weighted column kernels on the support. -/
theorem transfer (s : Finset E) (u : Finset W) (t : Finset K) (a : E → ℂ)
    (μ : W → ℝ) (c : W → E → ℂ) (φ : K → ℝ) (R : K → E → ℂ)
    (h : ∀ e ∈ s, ∀ f ∈ s, (∑ w ∈ u, (μ w : ℂ) * c w e * conj (c w f)) =
      ∑ k ∈ t, (φ k : ℂ) * R k e * conj (R k f)) :
    (∑ w ∈ u, μ w * ‖∑ e ∈ s, c w e * a e‖ ^ 2) =
      ∑ k ∈ t, φ k * ‖∑ e ∈ s, R k e * a e‖ ^ 2 := by
  apply Complex.ofReal_injective
  exact (factor s u a _ μ c (fun _ _ _ _ => rfl)).symm.trans (factor s t a _ φ R h)

/-- A divisor cover of positive support suffices. -/
theorem lcm_kernel (m n : ℕ) (D : Finset ℕ) (hm : 0 < m) (hn : 0 < n)
    (hD : m.divisors ⊆ D) :
    (Nat.lcm m n : ℝ)⁻¹ = ∑ k ∈ D, (Nat.totient k : ℝ) *
      (if k ∣ m then (m : ℝ)⁻¹ else 0) * (if k ∣ n then (n : ℝ)⁻¹ else 0) := by
  have hg := Nat.gcd_pos_of_pos_left n hm
  have hd : D.filter (fun k => k ∣ m ∧ k ∣ n) = (Nat.gcd m n).divisors := by
    ext k
    rw [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨h.2, hg.ne'⟩, fun h =>
      ⟨hD (Nat.mem_divisors.mpr ⟨h.1.1, hm.ne'⟩), h.1⟩⟩
  calc
    _ = (Nat.gcd m n : ℝ) * (m : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
      have hl := Nat.lcm_pos hm hn
      have hc : (Nat.gcd m n : ℝ) * Nat.lcm m n = (m : ℝ) * n := by
        exact_mod_cast Nat.gcd_mul_lcm m n
      field_simp
      exact hc.symm.trans (mul_comm _ _)
    _ = (∑ k ∈ D with k ∣ m ∧ k ∣ n, (Nat.totient k : ℝ)) *
        (m : ℝ)⁻¹ * (n : ℝ)⁻¹ := by rw [hd, ← Nat.cast_sum, Nat.sum_totient]
    _ = _ := by
      rw [sum_mul, sum_mul, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      by_cases hkm : k ∣ m <;> by_cases hkn : k ∣ n <;> simp [hkm, hkn]


/-- Reciprocal lcm form, preserving the phases inside each divisor sum. -/
theorem lcm_factor (s : Finset E) (D : Finset ℕ) (a : E → ℂ) (d : E → ℕ)
    (hd : ∀ e ∈ s, 0 < d e) (hD : ∀ e ∈ s, (d e).divisors ⊆ D) :
    (∑ e ∈ s, ∑ f ∈ s, (Nat.lcm (d e) (d f) : ℂ)⁻¹ * a e * conj (a f)) =
      ((∑ k ∈ D, (Nat.totient k : ℝ) *
        ‖∑ e ∈ s with k ∣ d e, a e / (d e : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have h := real_factor s D a (fun e f => (Nat.lcm (d e) (d f) : ℝ)⁻¹)
    (fun k => (Nat.totient k : ℝ)) (fun k e => if k ∣ d e then (d e : ℝ)⁻¹ else 0)
    (fun e he f hf => lcm_kernel _ _ D (hd e he) (hd f hf) (hD e he))
  simpa only [Complex.ofReal_inv, Complex.ofReal_natCast, apply_ite Complex.ofReal,
    Complex.ofReal_zero, ite_mul, zero_mul, sum_filter, div_eq_mul_inv,
    mul_comm (a _) (_ : ℂ)⁻¹] using h

end DivisorSecond

/-! Weighted complex tests against a random matrix of bounded squared HS norm. -/
namespace SampleHS
open Finset
open scoped ComplexConjugate

variable {I Ω : Type*}

theorem weighted (T : Finset I) (w : I → ℝ) (a b : I → ℂ) (hw : ∀ i ∈ T, 0 ≤ w i) :
    ‖∑ i ∈ T, (w i : ℂ) * (a i * b i)‖ ^ 2 ≤
      (∑ i ∈ T, w i * ‖a i‖ ^ 2) * ∑ i ∈ T, w i * ‖b i‖ ^ 2 := by
  simpa only [mul_assoc, starRingEnd_self_apply, Complex.norm_conj] using
    GramPerturb.cross T w hw a (fun i => conj (b i))

variable [Fintype Ω] {p : Ω → ℝ} {d : ℝ}

theorem sample (T : Finset I) (A c : Ω → I → ℂ)
    (hp : ∀ ω, 0 ≤ p ω) (hm : ∑ ω, p ω = 1)
    (hA : ∀ ω, (∑ i ∈ T, ‖A ω i‖ ^ 2) ≤ d) :
    ‖∑ ω, (p ω : ℂ) * ∑ i ∈ T, A ω i * c ω i‖ ^ 2 ≤
      d * ∑ ω, p ω * ∑ i ∈ T, ‖c ω i‖ ^ 2 := by
  have h := weighted (univ ×ˢ T) (fun q => p q.1) (fun q => A q.1 q.2)
    (fun q => c q.1 q.2) (fun q _ => hp q.1)
  simp only [sum_product, ← mul_sum] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun ω _ =>
    mul_nonneg (hp ω) (sum_nonneg fun i _ => sq_nonneg _)))
  calc
    _ ≤ ∑ ω, p ω * d := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hA ω) (hp ω)
    _ = d := by rw [← sum_mul, hm, one_mul]

variable {S : Finset I} {P : Ω → I → I → ℂ}

/-- Restrict an averaged matrix test to ordered pairs of distinct indices. -/
theorem off_diag (c : Ω → I → I → ℂ) (hp : ∀ ω, 0 ≤ p ω) (hm : ∑ ω, p ω = 1)
    (hP : ∀ ω, (∑ i ∈ S, ∑ j ∈ S, ‖P ω i j‖ ^ 2) ≤ d) :
    ‖∑ ω, (p ω : ℂ) * ∑ q ∈ S.offDiag, P ω q.1 q.2 * c ω q.1 q.2‖ ^ 2 ≤
      d * ∑ ω, p ω * ∑ q ∈ S.offDiag, ‖c ω q.1 q.2‖ ^ 2 := by
  refine sample S.offDiag (fun ω q => P ω q.1 q.2) (fun ω q => c ω q.1 q.2) hp hm ?_
  intro ω
  have hs : S.offDiag ⊆ S ×ˢ S := fun q hq =>
    mem_product.mpr ⟨(mem_offDiag.mp hq).1, (mem_offDiag.mp hq).2.1⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => sq_nonneg _)).trans ?_
  rw [sum_product]
  exact hP ω

/-- Normalize a sampled off-diagonal test by the number of labels. -/
theorem normalized (hp : ∀ ω, 0 ≤ p ω) (hm : ∑ ω, p ω = 1)
    (hP : ∀ ω, (∑ i ∈ S, ∑ j ∈ S, ‖P ω i j‖ ^ 2) ≤ d)
    (c : Ω → I → I → ℂ)
    (hc : (∑ ω, p ω * ∑ q ∈ S.offDiag, ‖c ω q.1 q.2‖ ^ 2) ≤ (S.card : ℝ) ^ 2) :
    ‖(∑ ω, (p ω : ℂ) * ∑ q ∈ S.offDiag, P ω q.1 q.2 * c ω q.1 q.2) /
      (S.card : ℂ)‖ ^ 2 ≤ d := by
  have hd : 0 ≤ d := by
    have h : 0 ≤ ∑ ω, p ω * d := sum_nonneg fun ω _ =>
      mul_nonneg (hp ω) ((sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans (hP ω))
    rwa [← sum_mul, hm, one_mul] at h
  rw [norm_div, Complex.norm_natCast, div_pow]
  rcases eq_or_lt_of_le (sq_nonneg (S.card : ℝ)) with h | h
  · rw [← h, div_zero]
    exact hd
  exact (div_le_iff₀ h).mpr ((off_diag c hp hm hP).trans (mul_le_mul_of_nonneg_left hc hd))

end SampleHS

/-! Two-sided bounds for finite complex matrices from vector energy bounds. -/
namespace TwoSided
open Finset
open scoped ComplexConjugate

variable {I J I' J' : Type*}

/-- The conjugated matrix obeys the same vector bound. -/
theorem conjugate {s : Finset I} {t : Finset J} {B : I → J → ℂ} {C : ℝ}
    (h : ∀ c : J → ℂ, (∑ i ∈ s, ‖∑ j ∈ t, B i j * c j‖ ^ 2) ≤
      C * ∑ j ∈ t, ‖c j‖ ^ 2) (v : J → ℂ) :
    (∑ i ∈ s, ‖∑ j ∈ t, v j * conj (B i j)‖ ^ 2) ≤ C * ∑ j ∈ t, ‖v j‖ ^ 2 := by
  have he (i : I) : (∑ j ∈ t, v j * conj (B i j)) =
      conj (∑ j ∈ t, B i j * conj (v j)) := by
    simp only [map_sum, map_mul, starRingEnd_self_apply, mul_comm]
  simp only [he, Complex.norm_conj]
  simpa only [Complex.norm_conj] using h (fun j => conj (v j))

/-- The input and output index sets may all differ. A nonempty left input
forces its energy constant to be nonnegative by testing the constant vector. -/
theorem mixed {s : Finset I} {t : Finset J} {s' : Finset I'} {t' : Finset J'}
    {B : I → J → ℂ} {D : I' → J' → ℂ} {C F : ℝ}
    (hB : ∀ c : J → ℂ, (∑ i ∈ s, ‖∑ j ∈ t, B i j * c j‖ ^ 2) ≤
      C * ∑ j ∈ t, ‖c j‖ ^ 2)
    (hD : ∀ c : J' → ℂ, (∑ i ∈ s', ‖∑ j ∈ t', D i j * c j‖ ^ 2) ≤
      F * ∑ j ∈ t', ‖c j‖ ^ 2) (K : J → J' → ℂ) :
    (∑ i ∈ s, ∑ i' ∈ s', ‖∑ j ∈ t, ∑ j' ∈ t',
      B i j * K j j' * conj (D i' j')‖ ^ 2) ≤
        C * F * ∑ j ∈ t, ∑ j' ∈ t', ‖K j j'‖ ^ 2 := by
  rcases t.eq_empty_or_nonempty with ht | ht
  · simp [ht]
  have hC : 0 ≤ C := by
    have h0 := (sum_nonneg (fun i _ => sq_nonneg _)).trans (hB (fun _ => 1))
    exact nonneg_of_mul_nonneg_left h0 (sum_pos (fun _ _ => by simp) ht)
  let v := fun i' j => ∑ j' ∈ t', K j j' * conj (D i' j')
  calc
    _ = ∑ i' ∈ s', ∑ i ∈ s, ‖∑ j ∈ t, B i j * v i' j‖ ^ 2 := by
      rw [sum_comm]
      simp only [v, mul_sum, mul_assoc]
    _ ≤ ∑ i' ∈ s', C * ∑ j ∈ t, ‖v i' j‖ ^ 2 := sum_le_sum fun i' _ => hB (v i')
    _ = C * ∑ j ∈ t, ∑ i' ∈ s', ‖v i' j‖ ^ 2 := by rw [← mul_sum, sum_comm]
    _ ≤ C * ∑ j ∈ t, F * ∑ j' ∈ t', ‖K j j'‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => conjugate hD (K j)) hC
    _ = _ := by rw [← mul_sum, mul_assoc]

theorem sandwich {s : Finset I} {t : Finset J} {B : I → J → ℂ} {C : ℝ}
    (h : ∀ c : J → ℂ, (∑ i ∈ s, ‖∑ j ∈ t, B i j * c j‖ ^ 2) ≤
      C * ∑ j ∈ t, ‖c j‖ ^ 2) (K : J → J → ℂ) :
    (∑ i ∈ s, ∑ i' ∈ s, ‖∑ j ∈ t, ∑ j' ∈ t,
      B i j * K j j' * conj (B i' j')‖ ^ 2) ≤
        C ^ 2 * ∑ j ∈ t, ∑ j' ∈ t, ‖K j j'‖ ^ 2 := by
  rw [sq C]
  exact mixed h h K

end TwoSided

/-! Weighted moments for a complex family tested on the same mask. -/
namespace MaskedBudget
open Finset

variable {I Ω : Type*} (s : Finset I) (t : Finset Ω)
    (u : I → ℝ) (p : Ω → ℝ) (f : I → Ω → ℂ)

noncomputable def U (ω : Ω) : ℝ := ∑ i ∈ s, u i * ‖f i ω‖ ^ 2

variable {B δ : ℝ} (hu : ∀ i ∈ s, 0 ≤ u i)
    (hf : ∀ i ∈ s, ∑ ω ∈ t, p ω * ‖f i ω‖ ^ 2 ≤ δ)

include hu hf

theorem first_exact :
    (∑ ω ∈ t, p ω * U s u f ω) ≤ (∑ i ∈ s, u i) * δ := by
  unfold U
  simp only [mul_sum]
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun i hi => le_trans ?_ (mul_le_mul_of_nonneg_left (hf i hi) (hu i hi))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun ω _ => mul_left_comm _ _ _)

theorem first (hB : ∑ i ∈ s, u i ≤ B) (hδ : 0 ≤ δ) :
    (∑ ω ∈ t, p ω * U s u f ω) ≤ B * δ :=
  (first_exact s t u p f hu hf).trans (mul_le_mul_of_nonneg_right hB hδ)

/-- Estimate the second moment with the same mask for all labels. -/
theorem second (hB : ∑ i ∈ s, u i ≤ B) (hδ : 0 ≤ δ) (hp : ∀ ω ∈ t, 0 ≤ p ω)
    (hunit : ∀ i ∈ s, ∀ ω ∈ t, ‖f i ω‖ ≤ 1) :
    (∑ ω ∈ t, p ω * U s u f ω ^ 2) ≤ B ^ 2 * δ := by
  have hB0 := (sum_nonneg hu).trans hB
  rw [sq B, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (first s t u p f hu hf hB hδ) hB0)
  rw [mul_sum]
  refine sum_le_sum fun ω hω => ?_
  have h0 : 0 ≤ U s u f ω :=
    sum_nonneg fun i hi => mul_nonneg (hu i hi) (sq_nonneg _)
  have h1 : U s u f ω ≤ B := by
    refine le_trans (sum_le_sum fun i hi => mul_le_of_le_one_right (hu i hi) ?_) hB
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hunit i hi ω hω) 2
  rw [sq, mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h0) (hp ω hω)

end MaskedBudget

/-! Averaging axis-dependent costs over uncovered mismatch coordinates. -/
namespace MismatchCover
open Finset

variable {K A D : Type*} [DecidableEq K]

/-- Use this witness when one uncovered coordinate suffices. For several
missing coordinates, `pair_sum` charges their individual costs directly. -/
theorem missing_axis {B I J : Finset K} (h : I.card + J.card < B.card) :
    (B \ (I ∪ J)).Nonempty := by
  obtain ⟨b, hb, hn⟩ := not_subset.mp (show ¬ B ⊆ I ∪ J from fun hs =>
    (Nat.not_le_of_lt h) ((card_le_card hs).trans (card_union_le I J)))
  exact ⟨b, mem_sdiff.mpr ⟨hb, hn⟩⟩

/-- If each pair misses at least `r` axes, its scaled norm is bounded by the
total cost of the missed axes. Each axis may have its own error bound. -/
theorem pair_sum (B : Finset K) (s : Finset A) (t : Finset D)
    (I : A → Finset K) (J : D → Finset K) (z : A → D → ℂ) (c : K → ℝ)
    {r : ℕ} (hr : 0 < r) {U V : ℝ} (hc : ∀ b ∈ B, 0 ≤ c b)
    (hd : ∀ i ∈ s, ∀ j ∈ t, r + (I i).card + (J j).card ≤ B.card)
    (hz : ∀ i ∈ s, ∀ j ∈ t, ∀ b ∈ B \ (I i ∪ J j),
      ‖z i j‖ ≤ c b * 2 ^ ((I i).card + (J j).card))
    (hU : ∑ i ∈ s, (2 : ℝ) ^ (I i).card ≤ U)
    (hV : ∑ j ∈ t, (2 : ℝ) ^ (J j).card ≤ V) :
    ‖∑ i ∈ s, ∑ j ∈ t, z i j‖ ≤ ((∑ b ∈ B, c b) / r) * U * V := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hC := div_nonneg (sum_nonneg hc) hr'.le
  have hV0 : 0 ≤ V := (sum_nonneg fun _ _ => pow_nonneg zero_le_two _).trans hV
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU hC) hV0)
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun i hi => ?_
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hV
    (mul_nonneg hC (pow_nonneg zero_le_two _)))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  let M := B \ (I i ∪ J j)
  have hm : r ≤ M.card := by
    have h := hd i hi j hj
    have hu := card_union_le (I i) (J j)
    have hs := le_card_sdiff (I i ∪ J j) B
    unfold M
    omega
  rw [mul_assoc, ← pow_add, div_mul_eq_mul_div, le_div_iff₀ hr', mul_comm]
  calc
    _ ≤ (M.card : ℝ) * ‖z i j‖ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (norm_nonneg _)
    _ = ∑ _b ∈ M, ‖z i j‖ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ M, c b * 2 ^ ((I i).card + (J j).card) :=
      sum_le_sum (hz i hi j hj)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun b hb _ => hc b hb))
        (pow_nonneg zero_le_two _)

end MismatchCover

/-! Rank-one Hermitian differences split into a mass defect and squared minors. -/
namespace ProjectiveMinor
open Finset
open scoped ComplexConjugate

variable {I : Type*}

/-- The cross terms agree even before summing over the ordered pairs. -/
theorem pair (a b c d : ℂ) :
    ‖a * conj b - c * conj d‖ ^ 2 =
      (‖a‖ ^ 2 - ‖c‖ ^ 2) * (‖b‖ ^ 2 - ‖d‖ ^ 2) + ‖a * d - b * c‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Product weights may be signed. -/
theorem weighted (s : Finset I) (w : I → ℝ) (x y : I → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖x i * conj (x j) - y i * conj (y j)‖ ^ 2) =
      ((∑ i ∈ s, w i * ‖x i‖ ^ 2) - (∑ i ∈ s, w i * ‖y i‖ ^ 2)) ^ 2 +
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖x i * y j - x j * y i‖ ^ 2 := by
  rw [← sum_sub_distrib, sq, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [pair]
  ring

theorem identity (s : Finset I) (x y : I → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, ‖x i * conj (x j) - y i * conj (y j)‖ ^ 2) =
      ((∑ i ∈ s, ‖x i‖ ^ 2) - (∑ i ∈ s, ‖y i‖ ^ 2)) ^ 2 +
      ∑ i ∈ s, ∑ j ∈ s, ‖x i * y j - x j * y i‖ ^ 2 := by
  simpa only [one_mul] using weighted s (fun _ => 1) x y

end ProjectiveMinor

/-! Energy stability under a small hidden component and a contractive observation. -/
namespace HiddenAxes

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] {δ : ℝ}

theorem vector (P : E → F) (hadd : ∀ u v, P (u + v) = P u + P v)
    (hP : ∀ u, ‖P u‖ ≤ ‖u‖) {x y z : E} (he : x = y + z)
    (hz : ‖z‖ ^ 2 ≤ δ) :
    ‖P x‖ ^ 2 ≤ 2 * ‖P y‖ ^ 2 + 2 * δ := by
  rw [he, hadd]
  have h := (norm_add_le (P y) (P z)).trans (add_le_add le_rfl (hP z))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  linarith only [sq_nonneg (‖P y‖ - ‖z‖), hz]

/-- The mixed error is B(z,x) + B(y,z), so no symmetry of B is required. -/
theorem bilinear (P : F → G) (hadd : ∀ u v, P (u + v) = P u + P v)
    (hP : ∀ u, ‖P u‖ ≤ ‖u‖) (B : E → E → F)
    (hleft : ∀ u v t, B (u + v) t = B u t + B v t)
    (hright : ∀ u v t, B u (v + t) = B u v + B u t)
    (hB : ∀ u v, ‖B u v‖ ≤ ‖u‖ * ‖v‖)
    {x y z : E} (he : x = y + z) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hz : ‖z‖ ^ 2 ≤ δ) :
    ‖P (B x x)‖ ^ 2 ≤ 2 * ‖P (B y y)‖ ^ 2 + 8 * δ := by
  have hb : B x x = B y y + (B y z + B z x) := by
    calc
      _ = B y x + B z x := by rw [← hleft, ← he]
      _ = _ := by rw [← add_assoc, ← hright, ← he]
  have ht : ‖B y z + B z x‖ ≤ ‖z‖ + ‖z‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (hB y z).trans (mul_le_of_le_one_left (norm_nonneg _) hy)
    · exact (hB z x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  have hs : ‖B y z + B z x‖ ^ 2 ≤ 4 * δ := by
    refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
    linarith only [hz]
  linarith only [vector P hadd hP hb hs]

end HiddenAxes

end GoldbachCircleToolkit.ConditionalMatrixTest
