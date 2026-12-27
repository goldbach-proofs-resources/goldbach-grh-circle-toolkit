/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Locate negative real parts from a large weighted product and bound the cost of meeting many signed tests under pointwise caps. Includes cutoff corrections and stability relative to a prescribed reference. -/
namespace GoldbachCircleToolkit.ExceptionalBias

/-! A normalized additive block changes a closed cutoff only in a left-open shell. -/
namespace GateShell
open Finset

variable {I J : Type*} (s : Finset I) (u : Finset J)
    (c : I → ℂ) (w : J → ℂ) (x : I → ℝ) (y : J → ℝ) (t : ℝ)
    (hw : ∑ j ∈ u, w j = 1) (hy : ∀ j ∈ u, 0 ≤ y j)

include hw hy

/-- Identify exactly the pairs lost when a nonnegative increment is added. -/
theorem difference :
    (∑ i ∈ s, ∑ j ∈ u, if x i + y j ≤ t then c i * w j else 0) -
      (∑ i ∈ s, if x i ≤ t then c i else 0) =
      -(∑ i ∈ s, ∑ j ∈ u, if x i ≤ t ∧ t < x i + y j then c i * w j else 0) := by
  rw [← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : (if x i ≤ t then c i else 0) =
      ∑ j ∈ u, if x i ≤ t then c i * w j else 0 := by
    by_cases h : x i ≤ t
    · simp only [h, ↓reduceIte, ← mul_sum, hw, mul_one]
    · simp [h]
  rw [he, ← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  rcases le_or_gt (x i + y j) t with h | h
  · have hxt := (le_add_of_nonneg_right (hy j hj)).trans h
    simp [h, hxt, not_lt.mpr h]
  · by_cases hx : x i ≤ t <;> simp [hx, h, not_le.mpr h]

/-- Confine the error of the shifted cutoff to a left-open shell of width L. -/
theorem bound {L : ℝ} (hL : ∀ j ∈ u, y j ≤ L) :
    ‖(∑ i ∈ s, ∑ j ∈ u, if x i + y j ≤ t then c i * w j else 0) -
      (∑ i ∈ s, if x i ≤ t then c i else 0)‖ ≤
      (∑ j ∈ u, ‖w j‖) * ∑ i ∈ s, if t - L < x i ∧ x i ≤ t then ‖c i‖ else 0 := by
  rw [difference s u c w x y t hw hy, norm_neg, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  by_cases h : x i ≤ t ∧ t < x i + y j
  · have hs : t - L < x i ∧ x i ≤ t :=
      ⟨sub_lt_iff_lt_add.mpr (h.2.trans_le (add_le_add_right (hL j hj) _)), h.1⟩
    rw [ite_eq_left h, ite_eq_left hs, norm_mul, mul_comm]
  · rw [ite_eq_right h, norm_zero]
    exact mul_nonneg (norm_nonneg _) (by split <;> simp)

end GateShell

/-! Charge an additive cutoff crossing to the new increment and to
the individual components of the old location. -/
namespace LogCharge
open Finset

variable {I J : Type*} (s : Finset I) (x y w : I → ℝ) (t : ℝ)
    (hy : ∀ i ∈ s, 0 ≤ y i) (hw : ∀ i ∈ s, 0 ≤ w i)

include hy hw

theorem charge :
    t * (∑ i ∈ s with x i ≤ t ∧ t < x i + y i, w i) ≤
      (∑ i ∈ s, w i * y i) +
      ∑ i ∈ s with t - y i < x i ∧ x i ≤ t, w i * x i := by
  have he : s.filter (fun i => t - y i < x i ∧ x i ≤ t) =
      s.filter (fun i => x i ≤ t ∧ t < x i + y i) := by
    ext i
    simp only [mem_filter, sub_lt_iff_lt_add, and_comm]
  rw [he, mul_sum]
  refine le_trans ?_ (add_le_add (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun i => x i ≤ t ∧ t < x i + y i) s)
    (fun i hi _ => mul_nonneg (hw i hi) (hy i hi))) le_rfl)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨his, _, hc⟩ := mem_filter.mp hi
  rw [mul_comm t, ← mul_add, add_comm (y i)]
  exact mul_le_mul_of_nonneg_left hc.le (hw i his)

/-- Charge the original position at a crossing to its individual additive components. -/
theorem components (u : Finset J) (z : I → J → ℝ)
    (hx : ∀ i ∈ s, x i = ∑ j ∈ u, z i j) :
    t * (∑ i ∈ s with x i ≤ t ∧ t < x i + y i, w i) ≤
      (∑ i ∈ s, w i * y i) +
      ∑ j ∈ u, ∑ i ∈ s with t - y i < x i ∧ x i ≤ t, w i * z i j := by
  refine (charge s x y w t hy hw).trans_eq (congrArg (_ + ·) ?_)
  rw [sum_comm (s := u)]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_sum, hx i (mem_filter.mp hi).1]

end LogCharge

/-! A finite exponential shell budget from a linear bound on squared amplitudes. -/
namespace ShellSum
open Finset

/-- Multiplying by j+1 avoids dividing by the growth coefficient. -/
private theorem exponent {d A B a : ℝ} (hd : 0 < d) (j : ℕ)
    (ha : a ^ 2 ≤ B * (j + 1 : ℝ)) :
    A * a - d * j ≤ A ^ 2 * B / (2 * d) + d / 2 + j * (-d / 2) := by
  have h : 2 * d * A * a ≤ A ^ 2 * B + d ^ 2 * (j + 1 : ℝ) := by
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < j + 1 by positivity)
    linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg A),
      sq_nonneg (A * a - d * (j + 1 : ℝ))]
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ (by positivity : 0 < 2 * d)]
  linarith only [h]

/-- Bound a finite exponential sum uniformly in the number of shells. -/
theorem shell_sum {d B : ℝ} (hd : 0 < d) (A : ℝ) (a : ℕ → ℝ) (N : ℕ)
    (ha : ∀ j < N, a j ^ 2 ≤ B * (j + 1 : ℝ)) :
    (∑ j ∈ range N, Real.exp (A * a j - d * j)) ≤
      Real.exp (A ^ 2 * B / (2 * d) + d / 2) / (1 - Real.exp (-d / 2)) := by
  let C := Real.exp (A ^ 2 * B / (2 * d) + d / 2)
  let r := Real.exp (-d / 2)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hd])
  calc
    _ ≤ C * ∑ j ∈ range N, r ^ j := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      unfold C r
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (exponent hd j (ha j (mem_range.mp hj)))
    _ ≤ C / (1 - r) := by
      rw [le_div_iff₀ (sub_pos.mpr hr), mul_assoc, geom_sum_mul_neg]
      exact mul_le_of_le_one_right (Real.exp_pos _).le
        (sub_le_self _ (pow_nonneg (Real.exp_pos _).le _))

end ShellSum

/-! A Bernoulli product detects a weighted bias in the real parts. -/
namespace SuffixBias
open Finset

variable {I : Type*}

private theorem weighted_factor (z : ℂ) {a p : ℝ} (hz : ‖z‖ ≤ a) (hp : 0 ≤ p) :
    1 + p * (‖1 - z‖ ^ 2 - 1) ≤ Real.exp (-2 * (p * z.re) + p * a ^ 2) := by
  have h : ‖1 - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  rw [h]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz 2) hp]

/-- Control the full product by the weighted real parts and a quadratic error. -/
theorem product (s : Finset I) (p a : I → ℝ) (z : I → ℂ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ a i) :
    (∏ i ∈ s, (1 + p i * (‖1 - z i‖ ^ 2 - 1))) ≤
      Real.exp (-2 * (∑ i ∈ s, p i * (z i).re) + ∑ i ∈ s, p i * a i ^ 2) := by
  rw [mul_sum, ← sum_add_distrib, Real.exp_sum]
  refine prod_le_prod₀ (fun i hi => ?_) (fun i hi => weighted_factor (z i) (hz i hi) (hp i hi))
  linarith only [hp1 i hi, mul_nonneg (hp i hi) (sq_nonneg ‖1 - z i‖)]

/-- A lower bound on the product forces an upper bound on the mean real part. -/
theorem bias (s : Finset I) (p a : I → ℝ) (z : I → ℂ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ a i) {L : ℝ}
    (hlarge : Real.exp L ≤ ∏ i ∈ s, (1 + p i * (‖1 - z i‖ ^ 2 - 1))) :
    (∑ i ∈ s, p i * (z i).re) ≤ ((∑ i ∈ s, p i * a i ^ 2) - L) / 2 := by
  linarith only [Real.exp_le_exp.mp (hlarge.trans (product s p a z hp hp1 hz))]

end SuffixBias

/-! Extracting negative contributions from a signed cumulative bias. -/
namespace BiasTail
open Finset

variable {I : Type*} {s : Finset I} {b t : I → ℝ} {η A : ℝ}

/-- Locate a subset of negative values with an explicit lower bound on its mass. -/
theorem negative_mass (hb : ∀ i ∈ s, 0 ≤ b i) (ht : ∀ i ∈ s, -1 ≤ t i)
    (hη : 0 < η) (hA : 0 < A) (ha : ∑ i ∈ s, b i = A)
    (hl : ∑ i ∈ s, b i * t i ≤ -η) :
    η / 2 ≤ ∑ i ∈ s with t i ≤ -η / (2 * A), b i := by
  let r := -η / (2 * A)
  have hr : r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (by positivity)
  have lower : (∑ i ∈ s, b i) * r - (∑ i ∈ s with t i ≤ r, b i) ≤
      ∑ i ∈ s, b i * t i := by
    rw [sum_mul, sum_filter, ← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    split
    · rw [← mul_sub_one]
      exact mul_le_mul_of_nonneg_left (by linarith only [hr, ht i hi]) (hb i hi)
    · rename_i h
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (hb i hi)
  rw [ha, show A * r = -η / 2 by unfold r; field_simp] at lower
  change η / 2 ≤ ∑ i ∈ s with t i ≤ r, b i
  linarith only [lower, hl]

/-- A drop between nested prefixes locates negative mass in the intervening block. -/
theorem prefix_drop [DecidableEq I] {u : Finset I} (hu : u ⊆ s)
    (hb : ∀ i ∈ s \ u, 0 ≤ b i) (ht : ∀ i ∈ s \ u, -1 ≤ t i)
    (hη : 0 < η) (hA : 0 < A) (ha : ∑ i ∈ s \ u, b i = A)
    (hl : (∑ i ∈ s, b i * t i) ≤ (∑ i ∈ u, b i * t i) - η) :
    η / 2 ≤ ∑ i ∈ s \ u with t i ≤ -η / (2 * A), b i := by
  refine negative_mass hb ht hη hA ha ?_
  rw [← sum_sdiff hu] at hl
  linarith only [hl]

end BiasTail

/-! Discounted mass controls the low-degree part of a signed complex sum. -/
namespace FirstTouch
open Finset

variable {I : Type*} {s : Finset I} {w : I → ℝ} {n : I → ℕ} {t η ε : ℝ}

theorem low_mass (n : I → ℕ) (k : ℕ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t ^ k * (∑ i ∈ s with n i ≤ k, w i) ≤ ∑ i ∈ s, w i * t ^ n i := by
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ s with n i ≤ k, w i * t ^ n i := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨h, hn⟩ := mem_filter.mp hi
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht ht' hn) (hw i h)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ =>
      mul_nonneg (hw i hi) (pow_nonneg ht _)

/-- Subtract the low-degree contribution using a discounted absolute sum. -/
theorem high_real {f : I → ℂ} {k : ℕ} (ht : 0 < t) (ht' : t ≤ 1)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ w i) (hη : η ≤ (∑ i ∈ s, f i).re)
    (hb : (∑ i ∈ s, w i * t ^ n i) ≤ t ^ k * ε) :
    η - ε ≤ ∑ i ∈ s with k < n i, (f i).re := by
  have hw : ∀ i ∈ s, 0 ≤ w i := fun i hi => (norm_nonneg _).trans (hf i hi)
  have hlow : (∑ i ∈ s with n i ≤ k, (f i).re) ≤ ε := by
    refine (sum_le_sum fun i hi =>
      (Complex.re_le_norm (f i)).trans (hf i (mem_filter.mp hi).1)).trans ?_
    exact le_of_mul_le_mul_left ((low_mass n k hw ht.le ht').trans hb) (pow_pos ht _)
  have hsplit := sum_filter_add_sum_filter_not s (fun i => n i ≤ k) (fun i => (f i).re)
  simp only [not_le] at hsplit
  rw [Complex.re_sum, ← hsplit] at hη
  exact sub_le_iff_le_add'.mpr (hη.trans (add_le_add hlow le_rfl))

end FirstTouch

/-! Pool signed tests before Cauchy, retaining their pairwise overlap costs. -/
namespace PooledBias
open Finset
variable {I J : Type*} [Fintype I] [DecidableEq I]

theorem collect (D : Finset J) (S : J → Finset I) (b : J → ℝ) (f : I → ℝ) :
    (∑ j ∈ D, b j * ∑ i ∈ S j, f i) =
      ∑ i, f i * ∑ j ∈ D with i ∈ S j, b j := by
  simp only [sum_filter, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem overlap (D : Finset J) (S : J → Finset I) (b : J → ℝ) (w : I → ℝ) :
    (∑ i, w i * (∑ j ∈ D with i ∈ S j, b j) ^ 2) =
      ∑ j ∈ D, ∑ k ∈ D, b j * b k * ∑ i ∈ S j ∩ S k, w i := by
  simp only [sq, ← mul_assoc]
  rw [← collect D S b (fun i => w i * ∑ j ∈ D with i ∈ S j, b j)]
  refine sum_congr rfl fun j _ => ?_
  have h := collect D S b (fun i => if i ∈ S j then w i else 0)
  simp only [ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter] at h
  rw [← h, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [inter_comm, mul_assoc]

/-- Combine the signed tests first so their overlaps enter the cost only once. -/
theorem pooled {D : Finset J} {S : J → Finset I} {b η : J → ℝ} {w a t : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, -1 ≤ t i ∧ t i ≤ 1)
    (hb : ∀ j ∈ D, 0 ≤ b j)
    (hη : ∀ j ∈ D, η j ≤ -(∑ i ∈ S j, w i * a i * t i))
    (h0 : 0 ≤ ∑ j ∈ D, b j * η j) :
    (∑ j ∈ D, b j * η j) ^ 2 ≤
      (∑ i, w i * a i ^ 2) * ∑ i, w i * (∑ j ∈ D with i ∈ S j, b j) ^ 2 := by
  let m := fun i => ∑ j ∈ D with i ∈ S j, b j
  have h1 : (∑ j ∈ D, b j * η j) ≤ -(∑ i, w i * a i * t i * m i) := by
    rw [← collect D S b (fun i => w i * a i * t i), ← sum_neg_distrib]
    refine sum_le_sum fun j hj => ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (hη j hj) (hb j hj)
  have hs := pow_le_pow_left₀ h0 h1 2
  rw [neg_sq] at hs
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun i => √(w i) * a i)
    (fun i => √(w i) * (t i * m i))
  have he (i : I) : √(w i) * a i * (√(w i) * (t i * m i)) = w i * a i * t i * m i := by
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw i)]
    simp only [mul_assoc]
  simp only [he, mul_pow, Real.sq_sqrt (hw _)] at hcs
  refine hs.trans (hcs.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_)
    (sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))))
  intro i _
  have hti : t i ^ 2 ≤ 1 := by
    simpa using (sq_le_sq.mpr (show |t i| ≤ |(1 : ℝ)| by rw [abs_one]; exact abs_le.mpr (ht i)))
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hti) (hw i)

end PooledBias

/-! A one-sided first moment and a second moment force many biased labels. -/
namespace DenseBias
open Finset

/-- A positive mean and a second moment bound force many labels above half the target mean. -/
theorem dense_bias {I : Type*} (s : Finset I) (a : I → ℝ) {m V : ℝ}
    (hm : 0 < m) (ha : (s.card : ℝ) * m ≤ ∑ i ∈ s, a i)
    (hv : ∑ i ∈ s, a i ^ 2 ≤ (s.card : ℝ) * V) :
    (s.card : ℝ) * m ^ 2 ≤ 4 * V * (s.filter fun i => m / 2 ≤ a i).card := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  let T := s.filter fun i => m / 2 ≤ a i
  have hsum : (∑ i ∈ s, a i) ≤ (s.card : ℝ) * (m / 2) + ∑ i ∈ T, a i := by
    unfold T
    rw [← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split
    · exact le_add_of_nonneg_left (half_pos hm).le
    · rename_i h
      rw [add_zero]
      exact le_of_not_ge h
  have hmass : (s.card : ℝ) * (m / 2) ≤ ∑ i ∈ T, a i := by
    linarith only [ha, hsum]
  have hcs : (∑ i ∈ T, a i) ^ 2 ≤ (T.card : ℝ) * ∑ i ∈ T, a i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) a
  have hsq : (∑ i ∈ T, a i ^ 2) ≤ (s.card : ℝ) * V :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => sq_nonneg (a i)).trans hv
  have hb := ((pow_le_pow_left₀ (mul_pos hn (half_pos hm)).le hmass 2).trans hcs).trans
    (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
  change (s.card : ℝ) * m ^ 2 ≤ 4 * V * T.card
  apply le_of_mul_le_mul_left _ hn
  linarith only [hb]

end DenseBias

/-! Lower bounds for the positive second moment of signed real samples.
The total weight is explicit and no normalization is assumed. -/
namespace PositiveMoment
open Finset

private theorem pointwise (x r : ℝ) (hr : 0 < r) :
    x ^ 2 ≤ x ^ 4 / r ^ 2 + r * (2 * max x 0 - x) := by
  have he : 2 * max x 0 - x = |x| := by
    rcases le_total 0 x with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  rw [he]
  rcases le_total |x| r with h | h
  · refine le_add_of_nonneg_of_le (div_nonneg (show 0 ≤ x ^ 4 from (sq_nonneg (x ^ 2)).trans_eq (by ring)) (sq_nonneg _)) ?_
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg x)
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hr.le (abs_nonneg _))
    apply (le_div_iff₀ (pow_pos hr 2)).mpr
    have hs := pow_le_pow_left₀ hr.le h 2
    rw [sq_abs] at hs
    exact (mul_le_mul_of_nonneg_left hs (sq_nonneg x)).trans_eq (by ring)

variable {I : Type*} (s : Finset I) (w x : I → ℝ) {M V ε : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hM : M ≤ ∑ i ∈ s, w i * x i ^ 2)
    (hV : ∑ i ∈ s, w i * x i ^ 4 ≤ V)
    (hm : -ε ≤ ∑ i ∈ s, w i * x i)

include hw hM hV hm

theorem truncate (r : ℝ) (hr : 0 < r) :
    M ≤ V / r ^ 2 + r * (2 * (∑ i ∈ s, w i * max (x i) 0) + ε) := by
  refine hM.trans ?_
  calc
    _ ≤ (∑ i ∈ s, w i * x i ^ 4) / r ^ 2 +
        r * (2 * (∑ i ∈ s, w i * max (x i) 0) - ∑ i ∈ s, w i * x i) := by
      rw [div_eq_mul_inv, sum_mul, mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun i hi =>
        (mul_le_mul_of_nonneg_left (pointwise (x i) r hr) (hw i hi)).trans_eq (by ring)
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hV (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (by linarith only [hm]) hr.le)

/-- Use a fourth moment bound and a one-sided mean bound to retain positive energy. -/
theorem lower (r u : ℝ) (hr : 0 < r) (hu : 0 < u) :
    (M - V / r ^ 2 - r * ε - r ^ 2 / u * (∑ i ∈ s, w i)) / u ≤
      ∑ i ∈ s, w i * max (x i) 0 ^ 2 := by
  have hY (z : ℝ) : 2 * r * z ≤ u * z ^ 2 + r ^ 2 / u := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hu]
    linarith only [sq_nonneg (u * z - r)]
  have hsum : 2 * r * (∑ i ∈ s, w i * max (x i) 0) ≤
      u * (∑ i ∈ s, w i * max (x i) 0 ^ 2) + r ^ 2 / u * (∑ i ∈ s, w i) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_left (hY (max (x i) 0)) (hw i hi)]
  apply (div_le_iff₀ hu).mpr
  linarith only [truncate s w x hw hM hV hm r hr, hsum]

end PositiveMoment

/-! One-sided variation of a weighted squared positive part. -/
namespace PositiveSupport
open Finset

variable {I : Type*}

private theorem upper (x y t : ℝ) :
    max (x + t * y) 0 ^ 2 ≤
      max x 0 ^ 2 + 2 * t * max x 0 * y + t ^ 2 * y ^ 2 := by
  have h : max (x + t * y) 0 ≤ |max x 0 + t * y| :=
    max_le ((add_le_add_left (le_max_left x 0) _).trans (le_abs_self _)) (abs_nonneg _)
  refine (pow_le_pow_left₀ (le_max_right _ _) h 2).trans_eq ?_
  rw [sq_abs]
  ring

private theorem first_order {d e : ℝ} (he : 0 ≤ e)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ 2 * t * d + t ^ 2 * e) : 0 ≤ d := by
  by_contra! hd
  have hp : 0 < 1 + e := add_pos_of_pos_of_nonneg zero_lt_one he
  let t := min 1 (-d / (1 + e))
  have ht : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hd) hp)
  have ht' : t * (1 + e) ≤ -d := (le_div_iff₀ hp).mp (min_le_right _ _)
  have hn : 0 < -(2 * d + t * e) := by linarith only [ht', ht, hd]
  linarith only [h t ht (min_le_left _ _), mul_pos ht hn]

/-- Test a one-sided minimizer along a single perturbation direction. -/
theorem variation (s : Finset I) (w x y : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hmin : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (∑ i ∈ s, w i * max (x i) 0 ^ 2) ≤
        ∑ i ∈ s, w i * max (x i + t * y i) 0 ^ 2) :
    0 ≤ ∑ i ∈ s, w i * max (x i) 0 * y i := by
  apply first_order (e := ∑ i ∈ s, w i * y i ^ 2)
    (sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  intro t ht ht1
  have h := (hmin t ht ht1).trans (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (upper (x i) (y i) t) (hw i hi))
  apply (add_le_add_iff_right (∑ i ∈ s, w i * max (x i) 0 ^ 2)).mp
  rw [zero_add, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine h.trans_eq (sum_congr rfl fun i _ => ?_)
  ring

/-- Move from a minimizing profile toward a given label. The same positive
part supports every label for which this segment test holds. -/
theorem support (s : Finset I) (w x z : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hmin : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (∑ i ∈ s, w i * max (x i) 0 ^ 2) ≤
        ∑ i ∈ s, w i * max (x i + t * (z i - x i)) 0 ^ 2) :
    (∑ i ∈ s, w i * max (x i) 0 ^ 2) ≤ ∑ i ∈ s, w i * max (x i) 0 * z i := by
  have h := variation s w x (fun i => z i - x i) hw hmin
  apply sub_nonneg.mp
  rw [← sum_sub_distrib]
  refine h.trans_eq (sum_congr rfl fun i _ => ?_)
  rcases le_total 0 (x i) with hi | hi
  · rw [max_eq_left hi]
    ring
  · simp [max_eq_right hi]

end PositiveSupport

/-! Exact clipped quadratic duality, with distance from the optimizer retained. -/
namespace ClippedBias
open Finset

noncomputable def clip (a t : ℝ) : ℝ := min a (max t 0)
/-- Difference of squared positive parts at the two clipping thresholds. -/
noncomputable def clippedPotential (a t : ℝ) : ℝ := max t 0 ^ 2 - max (t - a) 0 ^ 2

theorem identity (a t : ℝ) (ha : 0 ≤ a) :
    2 * t * clip a t - clip a t ^ 2 = clippedPotential a t := by
  unfold clip clippedPotential
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht, min_eq_right ha, max_eq_right (sub_nonpos.mpr (ht.trans ha))]
    ring
  rw [max_eq_left ht]
  rcases le_total t a with h | h
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    ring

theorem gap (a t u : ℝ) (hu : 0 ≤ u) (hua : u ≤ a) :
    (u - clip a t) ^ 2 ≤ u ^ 2 - (2 * t * u - clippedPotential a t) := by
  have ha := hu.trans hua
  have hp : 0 ≤ (clip a t - t) * (u - clip a t) := by
    unfold clip
    rcases le_total t 0 with ht | ht
    · rw [max_eq_right ht, min_eq_right ha, sub_zero]
      exact mul_nonneg (sub_nonneg.mpr ht) hu
    rw [max_eq_left ht]
    rcases le_total t a with h | h
    · rw [min_eq_right h, sub_self, zero_mul]
    · rw [min_eq_left h]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr hua)
  rw [← identity a t ha]
  linarith only [hp]

/-- The gap in the quadratic bound controls the squared distance from the clipped profile. -/
theorem weighted_gap {I : Type*} (s : Finset I) (w a t u : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∀ i ∈ s, 0 ≤ u i) (hua : ∀ i ∈ s, u i ≤ a i) :
    (∑ i ∈ s, w i * (u i - clip (a i) (t i)) ^ 2) ≤
      (∑ i ∈ s, w i * u i ^ 2) -
        ∑ i ∈ s, w i * (2 * t i * u i - clippedPotential (a i) (t i)) := by
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (gap _ _ _ (hu i hi) (hua i hi)) (hw i hi)

/-- A nonnegative combination of the row constraints gives a dual lower
bound, while retaining the squared distance to the clipped profile. -/
theorem joint_gap {I J : Type*} (s : Finset I) (d : Finset J) (w a u : I → ℝ)
    (x : J → I → ℝ) (η b : J → ℝ) (t : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∀ i ∈ s, 0 ≤ u i) (hua : ∀ i ∈ s, u i ≤ a i)
    (ht : ∀ i ∈ s, t i = ∑ j ∈ d, b j * x j i)
    (hb : ∀ j ∈ d, 0 ≤ b j)
    (hreq : ∀ j ∈ d, η j ≤ ∑ i ∈ s, w i * x j i * u i) :
    (∑ i ∈ s, w i * (u i - clip (a i) (t i)) ^ 2) ≤
      (∑ i ∈ s, w i * u i ^ 2) -
        (2 * (∑ j ∈ d, b j * η j) - ∑ i ∈ s, w i * clippedPotential (a i) (t i)) := by
  have he : (∑ j ∈ d, b j * η j) ≤ ∑ i ∈ s, w i * t i * u i := by
    refine (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hreq j hj) (hb j hj)).trans_eq ?_
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [ht i hi, mul_sum, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  refine (weighted_gap s w a t u hw hu hua).trans (sub_le_sub_left ?_ _)
  refine (sub_le_sub (mul_le_mul_of_nonneg_left he zero_le_two) (le_refl (∑ i ∈ s, w i * clippedPotential (a i) (t i)))).trans_eq ?_
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

end ClippedBias

/-! A box-constrained quadratic lower bound under a weighted orthogonal shift. -/
namespace PriceShift
open Finset

noncomputable def clip (lo hi z : ℝ) : ℝ := max lo (min hi z)

noncomputable def phi (v a z : ℝ) : ℝ :=
  z ^ 2 - (z - clip (-v) (a - v) z) ^ 2

private theorem projection {lo hi d : ℝ} (z : ℝ) (hl : lo ≤ d) (hh : d ≤ hi) :
    (z - clip lo hi z) ^ 2 + (d - clip lo hi z) ^ 2 ≤ (d - z) ^ 2 := by
  unfold clip
  rcases le_total z lo with h | h
  · rw [min_eq_right (h.trans (hl.trans hh)), max_eq_left h]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)]
  rcases le_total z hi with g | g
  · rw [min_eq_right g, max_eq_right h]
    simp
  · rw [min_eq_left g, max_eq_right (hl.trans hh)]
    linarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr g)]

private theorem cell {u a : ℝ} (v t L : ℝ) (h0 : 0 ≤ u) (ha : u ≤ a) :
    2 * (t + L) * (u - v) - phi v a (t + L - v) +
      (u - v - clip (-v) (a - v) (t + L - v)) ^ 2 ≤ u ^ 2 - v ^ 2 := by
  unfold phi
  linarith only [projection (t + L - v) (show -v ≤ u - v by linarith only [h0])
    (sub_le_sub ha (le_refl v))]

variable {I : Type*} (s : Finset I) (w u v a t L : I → ℝ) {η : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ a i)
    (hL : (∑ i ∈ s, w i * L i * (u i - v i)) = 0)
    (ht : η ≤ ∑ i ∈ s, w i * t i * (u i - v i))

include hw hu hL ht

/-- Keep the squared distance term after shifting the score by a direction orthogonal to the residual. -/
theorem remainder :
    2 * η - (∑ i ∈ s, w i * phi (v i) (a i) (t i + L i - v i)) +
      (∑ i ∈ s, w i * (u i - v i - clip (-v i) (a i - v i) (t i + L i - v i)) ^ 2) ≤
      (∑ i ∈ s, w i * u i ^ 2) - ∑ i ∈ s, w i * v i ^ 2 := by
  have he : 2 * η ≤ ∑ i ∈ s, w i * (2 * (t i + L i) * (u i - v i)) := by
    calc
      _ ≤ 2 * ((∑ i ∈ s, w i * t i * (u i - v i)) +
          ∑ i ∈ s, w i * L i * (u i - v i)) := by linarith only [hL, ht]
      _ = _ := by
        rw [← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun i _ => by ring
  refine le_trans (add_le_add (sub_le_sub he le_rfl) le_rfl) ?_
  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sub, ← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (cell _ _ _ (hu i hi).1 (hu i hi).2) (hw i hi)

theorem bound :
    2 * η - (∑ i ∈ s, w i * phi (v i) (a i) (t i + L i - v i)) ≤
      (∑ i ∈ s, w i * u i ^ 2) - ∑ i ∈ s, w i * v i ^ 2 :=
  (le_add_of_nonneg_right (sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))).trans
    (remainder s w u v a t L hw hu hL ht)

end PriceShift

end GoldbachCircleToolkit.ExceptionalBias
