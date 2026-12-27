/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transport of a signed signal with edge-dependent deletions

A directed flow realizes a signed marginal up to an error. Each directed edge
takes a difference of two complex rows and can suppress a different symmetric
family of column pairs. The surviving real pairings still detect any signal
above the explicit defect and incidence costs.
-/

namespace GoldbachCircleToolkit.TransportRetention

open Finset
open scoped ComplexConjugate

section Defect

variable {I : Type*} (s : Finset I) (t e : I → ℝ) (z : I → ℂ) (p : I → I → ℝ)

private theorem weighted (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ‖∑ i ∈ s, w i • z i‖ ≤
      Real.sqrt (∑ i ∈ s, w i) * Real.sqrt (∑ i ∈ s, w i * ‖z i‖ ^ 2) := by
  rw [← Real.sqrt_mul (sum_nonneg hw)]
  apply Real.le_sqrt_of_sq_le
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s hw
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) ?_
  intro i hi
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
  exact le_of_eq (by ring)

/-- Estimate a weighted sum of edge differences by its mass and energy. -/
theorem transport (hp : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ p i j) :
    ‖∑ i ∈ s, ∑ j ∈ s, p i j • (z i - z j)‖ ≤
      Real.sqrt (∑ i ∈ s, ∑ j ∈ s, p i j) *
      Real.sqrt (∑ i ∈ s, ∑ j ∈ s, p i j * ‖z i - z j‖ ^ 2) := by
  simpa only [sum_product] using weighted (s ×ˢ s) (fun ij => z ij.1 - z ij.2)
    (fun ij => p ij.1 ij.2) (fun _ h => hp _ (mem_product.mp h).1 _ (mem_product.mp h).2)

variable (hdiv : ∀ i ∈ s, (∑ j ∈ s, p i j) - (∑ j ∈ s, p j i) = t i - e i)
include hdiv

/-- The signed marginal and the transported signal differ by the error marginal. -/
theorem defect :
    (∑ i ∈ s, t i • z i) - (∑ i ∈ s, ∑ j ∈ s, p i j • (z i - z j)) =
      ∑ i ∈ s, e i • z i := by
  rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add]
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i ∈ s, ((∑ j ∈ s, p i j) - (∑ j ∈ s, p j i)) • z i := by
      refine sum_congr rfl fun i hi => ?_
      rw [hdiv i hi, sub_smul]
    _ = _ := by
      simp only [sub_smul, sum_smul, smul_sub, sum_sub_distrib]
      rw [sum_comm (f := fun i j => p j i • z i)]

variable {K : ℝ} (hz : ∀ i ∈ s, ‖z i‖ ≤ K)
include hz

/-- An ℓ¹ defect bound, without a positivity assumption on the signed marginal. -/
theorem loss :
    ‖(∑ i ∈ s, t i • z i) - (∑ i ∈ s, ∑ j ∈ s, p i j • (z i - z j))‖ ≤
      K * ∑ i ∈ s, |e i| := by
  rw [defect s t e z p hdiv, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm K]
  exact mul_le_mul_of_nonneg_left (hz i hi) (abs_nonneg _)

/-- Compare the initial signal with edge energy, paying the marginal error once. -/
theorem signal (hp : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ p i j) :
    ‖∑ i ∈ s, t i • z i‖ ≤
      Real.sqrt (∑ i ∈ s, ∑ j ∈ s, p i j) *
      Real.sqrt (∑ i ∈ s, ∑ j ∈ s, p i j * ‖z i - z j‖ ^ 2) +
      K * ∑ i ∈ s, |e i| := by
  refine le_trans ?_ (add_le_add (transport s z p hp) (loss s t e z p hdiv hz))
  exact (norm_add_le _ _).trans' (by rw [add_sub_cancel])

end Defect

section Energy

variable {I E : Type*} [Fintype I] [SeminormedAddCommGroup E] {w : I → I → ℝ}

/-- A directed edge consumes energy at both endpoints. -/
theorem degree (x : I → E) (hw : ∀ i j, 0 ≤ w i j) :
    (∑ i, ∑ j, w i j * ‖x i - x j‖ ^ 2) ≤
      2 * ∑ i, ((∑ j, w i j) + (∑ j, w j i)) * ‖x i‖ ^ 2 := by
  calc
    _ ≤ ∑ i, ∑ j, 2 * (w i j * ‖x i‖ ^ 2 + w i j * ‖x j‖ ^ 2) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [← mul_add, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hw i j)
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
      linarith only [sq_nonneg (‖x i‖ - ‖x j‖)]
    _ = _ := by
      simp only [← mul_sum, add_mul, sum_mul, sum_add_distrib]
      rw [sum_comm (f := fun i j => w i j * ‖x j‖ ^ 2)]

/-- A unit budget for the total incident mass costs a factor of two. -/
theorem joint (x : I → E) (hw : ∀ i j, 0 ≤ w i j)
    (hd : ∀ i, (∑ j, w i j) + (∑ j, w j i) ≤ 1) :
    (∑ i, ∑ j, w i j * ‖x i - x j‖ ^ 2) ≤ 2 * ∑ i, ‖x i‖ ^ 2 := by
  refine (degree x hw).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (hd i)

/-- Separate unit budgets for incoming and outgoing flows cost a factor of four. -/
theorem separate (x : I → E) (hw : ∀ i j, 0 ≤ w i j)
    (hr : ∀ i, (∑ j, w i j) ≤ 1) (hc : ∀ i, (∑ j, w j i) ≤ 1) :
    (∑ i, ∑ j, w i j * ‖x i - x j‖ ^ 2) ≤ 4 * ∑ i, ‖x i‖ ^ 2 := by
  refine (degree x hw).trans ?_
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  linarith only [hr i, hc i]

end Energy

section Incidence

/-- A weighted symmetric mask costs its largest row sum times the column energy. -/
theorem mask_cost {α E : Type*} [Fintype α] [NormedAddCommGroup E]
    (w : α → α → ℝ) (x : α → E) {D : ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    (hd : ∀ i, (∑ j, w i j) ≤ D) :
    (∑ i, ∑ j, w i j * ‖x i‖ * ‖x j‖) ≤ D * ∑ i, ‖x i‖ ^ 2 := by
  let M (i j : α) := w i j * ‖x i‖ ^ 2
  have pair (i j : α) :
      2 * (w i j * ‖x i‖ * ‖x j‖) ≤ M i j + M j i := by
    unfold M
    rw [hs j i]
    linarith only [mul_nonneg (hw i j) (sq_nonneg (‖x i‖ - ‖x j‖))]
  have hr : (∑ i, ∑ j, M i j) ≤ D * ∑ i, ‖x i‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold M
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)
  have ht := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => pair i j
  simp only [← mul_sum, sum_add_distrib] at ht
  rw [sum_comm (f := fun i j => M j i)] at ht
  linarith only [ht, hr]

end Incidence

variable {I V : Type*} [Fintype I] [Fintype V]

/-- Signed real Gram sum after applying the complementary mask.
The diagonal is included unless the mask removes it. -/
noncomputable def kept (w : V → V → ℝ) (x : V → ℂ) : ℝ :=
  ∑ a, ∑ b, (1 - w a b) * (x a * conj (x b)).re

/-- A weighted deletion bound with no separate diagonal term. -/
theorem masked_energy (w : V → V → ℝ) (x : V → ℂ) {D : ℝ}
    (hw : ∀ a b, 0 ≤ w a b) (hs : ∀ a b, w a b = w b a)
    (hd : ∀ a, ∑ b, w a b ≤ D) :
    ‖∑ a, x a‖ ^ 2 ≤ kept w x + D * ∑ a, ‖x a‖ ^ 2 := by
  have h : ‖∑ a, x a‖ ^ 2 = ∑ a, ∑ b, (x a * conj (x b)).re := by
    calc
      _ = ((∑ a, x a) * conj (∑ a, x a)).re := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
      _ = _ := by
        simp only [map_sum, sum_mul, mul_sum, Complex.re_sum]
        rw [sum_comm]
  refine le_trans ?_ (add_le_add le_rfl (mask_cost w x hw hs hd))
  rw [h, kept, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have hz : (x a * conj (x b)).re ≤ ‖x a‖ * ‖x b‖ := by
    simpa only [norm_mul, Complex.norm_conj] using Complex.re_le_norm (x a * conj (x b))
  linarith only [mul_le_mul_of_nonneg_left hz (hw a b)]

/-- Each directed edge may choose its own symmetric mask with row sums at most D.
The total error is charged to the original array, independently of the number of edges. -/
theorem edge_energy (p : I → I → ℝ) (z : I → V → ℂ) (w : I → I → V → V → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hp : ∀ i j, 0 ≤ p i j)
    (hi : ∀ i, (∑ j, p i j) + (∑ j, p j i) ≤ 1)
    (hw : ∀ i j a b, 0 ≤ w i j a b) (hs : ∀ i j a b, w i j a b = w i j b a)
    (hd : ∀ i j a, ∑ b, w i j a b ≤ D) :
    (∑ i, ∑ j, p i j * ‖(∑ a, z i a) - (∑ a, z j a)‖ ^ 2) ≤
      (∑ i, ∑ j, p i j * kept (w i j) (fun a => z i a - z j a)) +
        D * (2 * ∑ a, ∑ i, ‖z i a‖ ^ 2) := by
  have hcost :
      (∑ i, ∑ j, p i j * ∑ a, ‖z i a - z j a‖ ^ 2) ≤ 2 * ∑ a, ∑ i, ‖z i a‖ ^ 2 := by
    have exch (i : I) : (∑ j, p i j * ∑ a, ‖z i a - z j a‖ ^ 2) =
        ∑ a, ∑ j, p i j * ‖z i a - z j a‖ ^ 2 := by
      simp only [mul_sum]
      rw [sum_comm]
    simp only [exch]
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun a _ => joint (fun i => z i a) hp hi
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcost hD))
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm D, ← mul_add, ← sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left (masked_energy _ _ (hw i j) (hs i j) (hd i j)) (hp i j)

/-- Lower certificate for retained signed pairings. The flow need not be normalized
or exact. No division by total mass is needed, even for the zero flow. -/
theorem retained_signal (p : I → I → ℝ) (z : I → V → ℂ) (w : I → I → V → V → ℝ)
    (t e : I → ℝ) {K D L : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hp : ∀ i j, 0 ≤ p i j) (hi : ∀ i, (∑ j, p i j) + (∑ j, p j i) ≤ 1)
    (hw : ∀ i j a b, 0 ≤ w i j a b) (hs : ∀ i j a b, w i j a b = w i j b a)
    (hd : ∀ i j a, ∑ b, w i j a b ≤ D)
    (hdiv : ∀ i, (∑ j, p i j) - (∑ j, p j i) = t i - e i)
    (hz : ∀ i, ‖∑ a, z i a‖ ≤ K)
    (h : L + K * ∑ i, |e i| ≤ ‖∑ i, t i • (∑ a, z i a)‖) :
    L ^ 2 ≤ (∑ i, ∑ j, p i j) *
      ((∑ i, ∑ j, p i j * kept (w i j) (fun a => z i a - z j a)) +
        D * (2 * ∑ a, ∑ i, ‖z i a‖ ^ 2)) := by
  have hx := h.trans (signal univ t e (fun i => ∑ a, z i a) p
    (fun i _ => hdiv i) (fun i _ => hz i) (fun i _ j _ => hp i j))
  have hb := pow_le_pow_left₀ hL (le_of_add_le_add_right hx) 2
  have hm : 0 ≤ ∑ i, ∑ j, p i j := sum_nonneg fun i _ => sum_nonneg fun j _ => hp i j
  rw [mul_pow, Real.sq_sqrt hm, Real.sq_sqrt
    (sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hp i j) (sq_nonneg _))] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (edge_energy p z w hD hp hi hw hs hd) hm)

end GoldbachCircleToolkit.TransportRetention
