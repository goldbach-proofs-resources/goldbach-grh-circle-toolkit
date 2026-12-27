/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover coefficients and bound large readings for rectangular arrays with orthogonal columns. Separate formal mixed phases from estimates on actual shifts. -/
namespace GoldbachCircleToolkit.ShiftPhase

/-! Parseval and list bounds for a rectangular array with orthogonal columns. -/
section Main
open Finset
open scoped ComplexConjugate
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (K : α → β → ℂ)
  (orth : ∀ k l, ∑ h, conj (K h k) * K h l = if k = l then (Fintype.card α : ℂ) else 0)
include orth

/-- Recover one coefficient with the row-count normalization. -/
theorem recover (c : β → ℂ) (k : β) :
    (∑ h, conj (K h k) * ∑ l, K h l * c l) = (Fintype.card α : ℂ) * c k := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp [← sum_mul, orth, ite_mul]

/-- Sum the squared readings over all shifts. -/
theorem parseval (c : β → ℂ) :
    (∑ h, ‖∑ k, K h k * c k‖ ^ 2) = (Fintype.card α : ℝ) * ∑ k, ‖c k‖ ^ 2 := by
  let T := fun h => ∑ k, K h k * c k
  have expand (h : α) : (↑(‖T h‖ ^ 2) : ℂ) = ∑ k, (conj (K h k) * T h) * conj (c k) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    conv_lhs =>
      rhs
      unfold T
      rw [map_sum]
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [map_mul]; ac_rfl
  change (∑ h, ‖T h‖ ^ 2) = _
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, expand]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_mul, show (∑ h, conj (K h k) * T h) = _ from recover K orth c k,
    mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

variable (a b : β → ℂ) {D M : ℝ}

/-- Bound the energy of coefficientwise products using a uniform squared envelope. -/
theorem energy (hD : 0 ≤ D) (hb : ∀ k, ‖b k‖ ^ 2 ≤ D) (ha : ∑ k, ‖a k‖ ^ 2 ≤ M) :
    (∑ h, ‖∑ k, K h k * (a k * b k)‖ ^ 2) ≤ (Fintype.card α : ℝ) * D * M := by
  rw [parseval K orth (fun k => a k * b k), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha hD)
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [norm_mul, mul_pow, mul_comm D]
  exact mul_le_mul_of_nonneg_left (hb k) (sq_nonneg _)

/-- Bound the number of shifts exceeding a common threshold. -/
theorem list_bound (hD : 0 ≤ D) (hb : ∀ k, ‖b k‖ ^ 2 ≤ D) (ha : ∑ k, ‖a k‖ ^ 2 ≤ M)
    (S : Finset α) (τ : ℝ) (hs : ∀ h ∈ S, τ ^ 2 ≤ ‖∑ k, K h k * (a k * b k)‖ ^ 2) :
    (S.card : ℝ) * τ ^ 2 ≤ (Fintype.card α : ℝ) * D * M := by
  refine le_trans ?_ (energy K orth a b hD hb ha)
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum hs).trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => sq_nonneg _))

end Main

/-! A formal bivariate phase, with outer variable w and inner variable v. -/
namespace Mixed
open Polynomial Finset
variable {R : Type*} [CommRing R] (S : Finset ℕ) (k : ℕ) (c : ℕ → R) (η : R)

noncomputable def phase : Polynomial (Polynomial R) :=
  (∑ l ∈ S, (monomial k (monomial l (c l)) - monomial l (monomial k (c l)))) +
    monomial k (monomial k η)

theorem row (hk : k ∉ S) :
    (phase S k c η).coeff k = (∑ l ∈ S, monomial l (c l)) + monomial k η := by
  rw [phase, coeff_add, finsetSum_coeff, coeff_monomial_same]
  refine congrArg (· + monomial k η) (sum_congr rfl fun l hl => ?_)
  have h : k ≠ l := fun e => hk (e.symm ▸ hl)
  rw [coeff_sub, coeff_monomial_same, coeff_monomial_of_ne _ h, sub_zero]

/-- Read a mixed coefficient away from the distinguished exponent. -/
theorem off_diag (hk : k ∉ S) {l : ℕ} (hl : l ∈ S) :
    ((phase S k c η).coeff k).coeff l = c l := by
  have h : k ≠ l := fun e => hk (e.symm ▸ hl)
  rw [row S k c η hk, coeff_add, finsetSum_coeff, coeff_monomial_of_ne _ h.symm, add_zero]
  simp only [coeff_monomial_apply]
  simp [hl]

/-- Read the diagonal coefficient. -/
theorem diag (hk : k ∉ S) :
    ((phase S k c η).coeff k).coeff k = η := by
  rw [row S k c η hk, coeff_add, finsetSum_coeff, coeff_monomial_same]
  simp only [coeff_monomial_apply]
  simp [hk]

/-- Detect a nonzero formal polynomial by a single nonzero entry. -/
theorem nonzero (hk : k ∉ S) (h : η ≠ 0 ∨ ∃ l ∈ S, c l ≠ 0) :
    phase S k c η ≠ 0 := by
  intro hz
  rcases h with he | ⟨l, hl, hcl⟩
  · apply he
    rw [← diag S k c η hk, hz, coeff_zero, coeff_zero]
  · apply hcl
    exact (off_diag S k c η hk hl).symm.trans (by rw [hz, coeff_zero, coeff_zero])

/-- Evaluate the alternating part and the product term separately. -/
theorem evaluate (w v : R) :
    (phase S k c η).eval₂ (evalRingHom v) w =
      (∑ l ∈ S, c l * (w ^ k * v ^ l - v ^ k * w ^ l)) + η * (v * w) ^ k := by
  simp only [phase, eval₂_add, eval₂_finsetSum, eval₂_sub, eval₂_monomial,
    coe_evalRingHom, eval_monomial, mul_pow]
  exact congrArg₂ (· + ·) (sum_congr rfl fun l _ => by ring) (by ring)

end Mixed

/-! Two constant fits related by a unit phase. No division by the sample size is needed. -/
namespace Alias
open Finset
open scoped InnerProductSpace
variable {I : Type*} {s : Finset I} {u : I → ℂ} {r : ℝ}

/-- Retain the mismatch of the two radii in the lower bound.
The estimate itself needs no restriction on r beyond the sum hypothesis. Separate the phase dispersion and the radial mismatch. -/
theorem constant_residual (hu : ∀ i ∈ s, ‖u i‖ = 1)
    (hs : ‖∑ i ∈ s, u i‖ ≤ r * s.card) (a b : ℂ) :
    (s.card : ℝ) * (1 - r ^ 2) * ‖a‖ ^ 2 +
      s.card * (‖b‖ - r * ‖a‖) ^ 2 ≤ ∑ i ∈ s, ‖u i * a - b‖ ^ 2 := by
  have cross : (∑ i ∈ s, ⟪u i * a, b⟫_ℝ) ≤ r * s.card * ‖a‖ * ‖b‖ := by
    rw [← sum_inner, ← sum_mul]
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
      (norm_nonneg _)
  have first : (∑ i ∈ s, ‖u i * a‖ ^ 2) = s.card * ‖a‖ ^ 2 := by
    calc
      _ = ∑ _i ∈ s, ‖a‖ ^ 2 := by
        refine sum_congr rfl fun i hi => ?_
        rw [norm_mul, hu i hi, one_mul]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  simp only [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, first, ← mul_sum,
    sum_const, nsmul_eq_mul]
  linarith only [cross]

theorem constant_gap (hu : ∀ i ∈ s, ‖u i‖ = 1)
    (hs : ‖∑ i ∈ s, u i‖ ≤ r * s.card) (a b : ℂ) :
    (s.card : ℝ) * (1 - r ^ 2) * ‖a‖ ^ 2 ≤ ∑ i ∈ s, ‖u i * a - b‖ ^ 2 :=
  (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).trans
    (constant_residual hu hs a b)

/-- Both fits are evaluated on the very same samples. -/
theorem joint_gap (hu : ∀ i ∈ s, ‖u i‖ = 1)
    (hs : ‖∑ i ∈ s, u i‖ ≤ r * s.card) (x : I → ℂ) (a b : ℂ) :
    (s.card : ℝ) * (1 - r ^ 2) * ‖a‖ ^ 2 ≤
      2 * ∑ i ∈ s, (‖x i - a‖ ^ 2 + ‖u i * x i - b‖ ^ 2) := by
  refine (constant_gap hu hs a b).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h := dist_triangle (u i * a) (u i * x i) b
  simp only [dist_eq_norm] at h
  rw [← mul_sub, norm_mul, hu i hi, one_mul, norm_sub_rev a (x i)] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by
    linarith only [sq_nonneg (‖x i - a‖ - ‖u i * x i - b‖)])

end Alias

/-! Exceptional mass on the target side of a frequency permutation. -/
namespace Spectrum
open Finset
variable {ι : Type*} [Fintype ι] {x w p q : ι → ℝ} {r B δ : ℝ} {E : Finset ι}

/-- Measure exceptional mass on the target side of a permutation. -/
theorem transfer (σ : Equiv.Perm ι) (t : ℕ)
    (hx : ∀ i, 0 ≤ x i) (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1)
    (hr : 0 ≤ r) (hE : ∀ i, r < p i → σ i ∈ E) (hB : ∑ i ∈ E, x i ≤ B) :
    ∑ i, p i ^ t * x (σ i) ≤ B + r ^ t * ∑ i, x i := by
  classical
  let y := fun j => if j ∈ E then x j else 0
  have hy : ∑ i, y (σ i) ≤ B := by
    rw [Equiv.sum_comp σ y]
    unfold y
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    exact hB
  calc
    _ ≤ ∑ i, (y (σ i) + r ^ t * x (σ i)) := by
      refine sum_le_sum fun i _ => ?_
      rcases lt_or_ge r (p i) with h | h
      · have hyt : y (σ i) = x (σ i) := ite_eq_left (hE i h)
        rw [hyt]
        refine le_add_of_le_of_nonneg ?_ (mul_nonneg (pow_nonneg hr _) (hx _))
        exact mul_le_of_le_one_left (hx _) (pow_le_one₀ (hp i) (hu i))
      · have hyt : 0 ≤ y (σ i) := by
          unfold y
          split
          · exact hx _
          · exact le_rfl
        exact le_add_of_nonneg_of_le hyt
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp i) h t) (hx _))
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, Equiv.sum_comp σ x]
      exact add_le_add hy le_rfl

theorem weighted (σ : Equiv.Perm ι) (t : ℕ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i) (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1)
    (hr : 0 ≤ r) (hE : ∀ i, r < p i → σ i ∈ E) (hB : ∑ i ∈ E, w i * x i ≤ B) :
    ∑ i, p i ^ t * (w (σ i) * x (σ i)) ≤ B + r ^ t * ∑ i, w i * x i :=
  transfer σ t (fun i => mul_nonneg (hw i) (hx i)) hp hu hr hE hB

theorem perturb (σ : Equiv.Perm ι) (t : ℕ)
    (hx : ∀ i, 0 ≤ x i) (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1)
    (hr : 0 ≤ r) (hd : ∀ i, p i ≤ q (σ i) + δ)
    (hB : ∑ i ∈ univ.filter (fun j => r - δ < q j), x i ≤ B) :
    ∑ i, p i ^ t * x (σ i) ≤ B + r ^ t * ∑ i, x i := by
  refine transfer σ t hx hp hu hr ?_ hB
  exact fun i hi => mem_filter.mpr ⟨mem_univ _, sub_lt_iff_lt_add.mpr (hi.trans_le (hd i))⟩

/-- Enlarge the target exceptional set to pay for a uniform perturbation. -/
theorem perturb_abs (σ : Equiv.Perm ι) (t : ℕ)
    (hx : ∀ i, 0 ≤ x i) (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1)
    (hr : 0 ≤ r) (hd : ∀ i, |p i - q (σ i)| ≤ δ)
    (hB : ∑ i ∈ univ.filter (fun j => r - δ < q j), x i ≤ B) :
    ∑ i, p i ^ t * x (σ i) ≤ B + r ^ t * ∑ i, x i :=
  perturb σ t hx hp hu hr (fun i => by linarith only [(abs_le.mp (hd i)).2]) hB

end Spectrum

/-! Replicating the odd difference on a zero-sum triple. -/
namespace Triple

theorem branch (a b c : ℂ) (h : a + b + c = 0) (x y : ℝ) (hx : 0 ≤ x)
    (hy : x ≤ 2 * y) (p : ℕ) :
    x ^ p * ‖b - c‖ ^ 2 ≤
      (1 + 4 * 2 ^ p) * (x ^ p * ‖a‖ ^ 2 + y ^ p * ‖b‖ ^ 2) := by
  have hc : a + b = -c := eq_neg_of_add_eq_zero_left h
  have hb : ‖b - c‖ ≤ ‖a‖ + 2 * ‖b‖ := by
    rw [sub_eq_add_neg, ← hc]
    exact (norm_add_le _ _).trans (by linarith only [norm_add_le a b])
  have hxy := pow_le_pow_left₀ hx hy p
  rw [mul_pow] at hxy
  let D := (2 : ℝ) ^ p
  have hd : 0 < D := by unfold D; positivity
  have hs : D * ‖b - c‖ ^ 2 ≤ (1 + 4 * D) * (D * ‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) hd.le).trans ?_
    nlinarith only [sq_nonneg (2 * D * ‖a‖ - ‖b‖)]
  apply le_of_mul_le_mul_left _ hd
  have hw := mul_le_mul_of_nonneg_right hxy (sq_nonneg ‖b‖)
  change x ^ p * ‖b‖ ^ 2 ≤ D * y ^ p * ‖b‖ ^ 2 at hw
  change D * _ ≤ D * ((1 + 4 * D) * _)
  linarith only [mul_le_mul_of_nonneg_left hs (pow_nonneg hx p),
    mul_le_mul_of_nonneg_left hw (show 0 ≤ 1 + 4 * D by positivity)]

/-- Control an odd difference on two zero-sum triples. -/
theorem replicate (ψ z : Fin 3 → ℂ) (hψ : ∑ i, ψ i = 0) (hz : ∑ i, z i = 0)
    (t : ℕ) :
    ‖z 0‖ ^ (2 * t) * ‖ψ 1 - ψ 2‖ ^ 2 ≤
      (1 + 4 * 2 ^ (2 * t)) * ∑ i, ‖z i‖ ^ (2 * t) * ‖ψ i‖ ^ 2 := by
  rw [Fin.sum_univ_three] at hψ hz ⊢
  have h : ‖z 0‖ ≤ ‖z 1‖ + ‖z 2‖ := by
    rw [add_assoc] at hz
    rw [eq_neg_of_add_eq_zero_left hz, norm_neg]
    exact norm_add_le _ _
  rcases le_total ‖z 2‖ ‖z 1‖ with hi | hi
  · refine (branch _ _ _ hψ _ ‖z 1‖ (norm_nonneg (z 0))
      (by linarith only [h, hi]) (2 * t)).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · rw [norm_sub_rev (ψ 1)]
    rw [add_right_comm (ψ 0) (ψ 1)] at hψ
    refine (branch _ _ _ hψ _ ‖z 2‖ (norm_nonneg (z 0))
      (by linarith only [h, hi]) (2 * t)).trans ?_
    rw [add_right_comm (‖z 0‖ ^ (2 * t) * ‖ψ 0‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

end Triple

/-! Finite Abel summation with a free endpoint and a bound by total variation. -/
namespace Variation
open Finset

theorem abel {R : Type*} [Ring R] (b a : ℕ → R) (n : ℕ) :
    (∑ i ∈ range n, b i * a i) =
      (∑ i ∈ range n, b i) * a n +
        ∑ i ∈ range n, (∑ j ∈ range (i + 1), b j) * (a i - a (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ b, sum_range_succ, sum_range_succ b,
      mul_sub, add_mul, add_mul]
    abel

/-- Abel summation with a right multiplier of bounded variation in a normed ring. -/
theorem bound {R : Type*} [NormedRing R] (b a : ℕ → R) (n : ℕ) {C : ℝ}
    (h : ∀ k ≤ n, ‖∑ j ∈ range k, b j‖ ≤ C) :
    ‖∑ i ∈ range n, b i * a i‖ ≤
      C * (‖a n‖ + ∑ i ∈ range n, ‖a i - a (i + 1)‖) := by
  rw [abel, mul_add, mul_sum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h n le_rfl) (norm_nonneg _))
  · refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (h (i + 1) (mem_range.mp hi)) (norm_nonneg _))

theorem real_bound (b a : ℕ → ℝ) (n : ℕ) {C : ℝ}
    (h : ∀ k ≤ n, |∑ j ∈ range k, b j| ≤ C) :
    |∑ i ∈ range n, b i * a i| ≤
      C * (|a n| + ∑ i ∈ range n, |a i - a (i + 1)|) := by
  simpa only [Real.norm_eq_abs] using bound b a n (C := C) h

end Variation

/-! Boundary cost for translating a finite orbit, with arbitrary repetitions of shifts. -/
namespace Orbit
open Finset

theorem boundary (f : ℕ → ℂ) (N h : ℕ) :
    (∑ j ∈ range N, f (j + h)) - (∑ j ∈ range N, f j) =
      (∑ j ∈ range h, f (N + j)) - (∑ j ∈ range h, f j) := by
  simp only [Nat.add_comm _ h]
  rw [sub_eq_sub_iff_add_eq_add, add_comm, ← sum_range_add, Nat.add_comm h N,
    sum_range_add, add_comm]


theorem shift {f : ℕ → ℂ} (hf : ∀ j, ‖f j‖ ≤ 1) (N h : ℕ) :
    ‖(∑ j ∈ range N, f (j + h)) - (∑ j ∈ range N, f j)‖ ≤ 2 * (h : ℝ) := by
  have cost (g : ℕ → ℕ) : ‖∑ j ∈ range h, f (g j)‖ ≤ (h : ℝ) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => hf (g j))).trans ?_)
    simp
  rw [boundary, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (cost (N + ·)) (cost id))

/-- Average a nonempty list of shifts with a boundary cost independent of list length. -/
theorem average {I : Type*} {s : Finset I} {h : I → ℕ} {N D : ℕ} {δ : ℝ}
    {f : ℕ → ℂ} (hf : ∀ j, ‖f j‖ ≤ 1) (hs : s.Nonempty) (hd : ∀ i ∈ s, h i ≤ D)
    (hb : ‖∑ j ∈ range N, ∑ i ∈ s, f (j + h i)‖ ≤ (N : ℝ) * s.card * δ) :
    ‖∑ j ∈ range N, f j‖ ≤ (N : ℝ) * δ + 2 * D := by
  let A := ∑ j ∈ range N, f j
  let B := fun i => ∑ j ∈ range N, f (j + h i)
  have err : ‖∑ i ∈ s, (B i - A)‖ ≤ (s.card : ℝ) * (2 * D) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ s, 2 * (D : ℝ) := by
        exact sum_le_sum fun i hi => (shift hf N (h i)).trans
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hd i hi)) zero_le_two)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [sum_comm] at hb
  rw [sum_sub_distrib] at err
  have hpos : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = ‖∑ _i ∈ s, A‖ := by rw [sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
    _ = ‖(∑ i ∈ s, B i) - ((∑ i ∈ s, B i) - ∑ _i ∈ s, A)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add hb err).trans (by right; ring))

end Orbit

/-! Gate restriction for finite windowed transforms, including a two-piece wrap. -/
namespace Window
open Finset

variable {ι β κ : Type*} {X : Finset ι} {s G : Finset β} {J : Finset κ}
    {A : ι → β → ℂ} {K : β → ℂ} {U V : ι → κ → ℂ} {W B : ℝ}

/-- The product form also works at a zero threshold. -/
theorem gate (hG : G ⊆ s) (hK : ∀ b ∈ G, W ≤ ‖K b‖ ^ 2)
    (hParseval : ∀ x ∈ X, (∑ b ∈ s, ‖K b * A x b‖ ^ 2) = ∑ j ∈ J, ‖U x j‖ ^ 2)
    (hbound : (∑ x ∈ X, ∑ j ∈ J, ‖U x j‖ ^ 2) ≤ B) :
    W * (∑ x ∈ X, ∑ b ∈ G, ‖A x b‖ ^ 2) ≤ B := by
  rw [mul_sum]
  refine le_trans ?_ hbound
  refine sum_le_sum fun x hx => ?_
  rw [← hParseval x hx, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => sq_nonneg _))
  refine sum_le_sum fun b hb => ?_
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (hK b hb) (sq_nonneg _)

/-- Bound the energy after adding ordinary and wrapped contributions. -/
theorem wrap_energy (hbound :
    (∑ x ∈ X, ∑ j ∈ J, ‖U x j‖ ^ 2) + (∑ x ∈ X, ∑ j ∈ J, ‖V x j‖ ^ 2) ≤ B) :
    (∑ x ∈ X, ∑ j ∈ J, ‖U x j + V x j‖ ^ 2) ≤ 2 * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbound zero_le_two)
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun j _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  linarith only [sq_nonneg (‖U x j‖ - ‖V x j‖)]

/-- Allow one wrap in a gated transform, at a factor of two in squared energy. -/
theorem gate_wrap (hG : G ⊆ s) (hK : ∀ b ∈ G, W ≤ ‖K b‖ ^ 2)
    (hParseval : ∀ x ∈ X, (∑ b ∈ s, ‖K b * A x b‖ ^ 2) =
      ∑ j ∈ J, ‖U x j + V x j‖ ^ 2)
    (hbound : (∑ x ∈ X, ∑ j ∈ J, ‖U x j‖ ^ 2) +
      (∑ x ∈ X, ∑ j ∈ J, ‖V x j‖ ^ 2) ≤ B) :
    W * (∑ x ∈ X, ∑ b ∈ G, ‖A x b‖ ^ 2) ≤ 2 * B :=
  gate (U := fun x j => U x j + V x j) hG hK hParseval (wrap_energy hbound)

end Window

end GoldbachCircleToolkit.ShiftPhase
