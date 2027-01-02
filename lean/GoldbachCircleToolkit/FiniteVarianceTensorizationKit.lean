/- Original formalization by Sesame7, Apache-2.0. -/
import Mathlib

/-!
# Two-block variance tensorization with exact slack

`variance_split` computes the gap in the two-block Efron–Stein inequality
as the mean square of the doubly centered table. `sharp_iff` tests equality
on positive-weight cells only. Rows and columns may have unrelated index types.

The proof uses the elementary square identity and cancellation under product weights.
-/

noncomputable section
namespace GoldbachCircleToolkit.FiniteVariance
open Finset

variable {ι κ : Type*}

/-- Finite probability weights. Values outside the specified set are ignored. -/
structure Weights (ι : Type*) where
  cells : Finset ι
  w : ι → ℝ
  nonneg : ∀ i ∈ cells, 0 ≤ w i
  total : ∑ i ∈ cells, w i = 1

def mean (P : Weights ι) (u : ι → ℝ) : ℝ := ∑ i ∈ P.cells, P.w i * u i

def joint (P : Weights ι) (Q : Weights κ) (f : ι → κ → ℝ) : ℝ :=
  mean P fun i => mean Q (f i)

def interaction (P : Weights ι) (Q : Weights κ) (f : ι → κ → ℝ) (i : ι) (j : κ) : ℝ :=
  f i j - mean Q (f i) - mean P (fun a => f a j) + joint P Q f

def totalVar (P : Weights ι) (Q : Weights κ) (f : ι → κ → ℝ) : ℝ :=
  joint P Q fun i j => (f i j - joint P Q f)^2

/-- Sum of expected within-row and within-column variances. -/
def withinSum (P : Weights ι) (Q : Weights κ) (f : ι → κ → ℝ) : ℝ :=
  joint P Q fun i j => (f i j - mean Q (f i))^2 + (f i j - mean P (fun a => f a j))^2

variable (P : Weights ι) (Q : Weights κ) (f : ι → κ → ℝ)

theorem joint_add (g : ι → κ → ℝ) :
    joint P Q (fun i j => f i j + g i j) = joint P Q f + joint P Q g := by
  simp only [joint, mean, mul_add, sum_add_distrib]

theorem centered_product (u : ι → ℝ) (v : κ → ℝ) :
    joint P Q (fun i j => (u i - mean P u) * v j) = 0 := by
  have h (i : ι) : mean Q (fun j => (u i - mean P u) * v j) =
      (u i - mean P u) * mean Q v := by
    unfold mean; rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  unfold joint
  simp only [h]
  unfold mean
  simp only [← mul_assoc, ← sum_mul, mul_sub, sum_sub_distrib, P.total, one_mul, sub_self, zero_mul]

/-- Exact variance decomposition; product weights cancel the cross term. -/
theorem variance_split : withinSum P Q f = totalVar P Q f +
    joint P Q (fun i j => (interaction P Q f i j)^2) := by
  let u := fun i => mean Q (f i)
  let v := fun j => -2 * (mean P (fun a => f a j) - joint P Q f)
  have h (i : ι) (j : κ) :
      (f i j - mean Q (f i))^2 + (f i j - mean P (fun a => f a j))^2 =
      ((f i j - joint P Q f)^2 + (interaction P Q f i j)^2) + (u i - mean P u) * v j := by
    dsimp only [u, v, interaction, joint]; ring
  unfold withinSum totalVar
  simp only [h, joint_add, centered_product, add_zero]

theorem tensorization : totalVar P Q f ≤ withinSum P Q f := by
  rw [variance_split]
  exact le_add_of_nonneg_right (sum_nonneg fun i hi => mul_nonneg (P.nonneg i hi)
    (sum_nonneg fun j hj => mul_nonneg (Q.nonneg j hj) (sq_nonneg _)))

theorem sharp_iff : withinSum P Q f = totalVar P Q f ↔
    ∀ i ∈ P.cells, ∀ j ∈ Q.cells, 0 < P.w i → 0 < Q.w j →
      f i j = mean Q (f i) + mean P (fun a => f a j) - joint P Q f := by
  rw [variance_split, add_eq_left]
  let e := fun i j => P.w i * (Q.w j * (interaction P Q f i j)^2)
  have hn (i) (hi : i ∈ P.cells) (j) (hj : j ∈ Q.cells) : 0 ≤ e i j :=
    mul_nonneg (P.nonneg i hi) (mul_nonneg (Q.nonneg j hj) (sq_nonneg _))
  change (∑ i ∈ P.cells, P.w i * ∑ j ∈ Q.cells, Q.w j * (interaction P Q f i j)^2) = 0 ↔ _
  simp only [mul_sum]
  rw [sum_eq_zero_iff_of_nonneg (fun i hi => sum_nonneg (hn i hi))]
  constructor
  · intro h i hi j hj hp hq
    have he := (sum_eq_zero_iff_of_nonneg (hn i hi)).mp (h i hi) j hj
    have hz := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp.ne')).resolve_left hq.ne'
    have hz' : interaction P Q f i j = 0 := by simpa using hz
    unfold interaction at hz'; linarith
  · intro h i hi
    refine sum_eq_zero fun j hj => ?_
    unfold e
    rcases (P.nonneg i hi).eq_or_lt with hp | hp
    · rw [← hp, zero_mul]
    rcases (Q.nonneg j hj).eq_or_lt with hq | hq
    · rw [← hq, zero_mul, mul_zero]
    have hz : interaction P Q f i j = 0 := by unfold interaction; linarith [h i hi j hj hp hq]
    rw [hz]; ring

end GoldbachCircleToolkit.FiniteVariance
end
