/-
ZanyDReam with OpenAI Codex. Apache-2.0.

# Ratio and difference sums over a finite field

For nonzero x and y, fix a nonzero slope b and record the pair
(x / y, x - b * y). The ratio b contributes only at difference zero,
with multiplicity |Kˣ|. Each other ratio occurs once at each nonzero
difference. This description works with monoid-valued weights, including
weights that depend jointly on the two coordinates.
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.BigOperators

namespace GoldbachCircleToolkit.RatioFibreSum

open Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Joint distribution of the ratio and the difference of two units.
Taking `b = -1` gives the corresponding formula for their sum. -/
theorem sum_ratio_difference {A : Type*} [AddCommMonoid A]
    (b : Kˣ) (F : Kˣ → K → A) :
    (∑ p : Kˣ × Kˣ, F (p.1 / p.2) (p.1.val - b.val * p.2.val)) =
      Fintype.card Kˣ • F b 0 + ∑ r ∈ univ.erase b, ∑ t ∈ univ.erase (0 : K), F r t := by
  let e : Kˣ × Kˣ ≃ Kˣ × Kˣ :=
    { toFun := fun p => (p.1 * p.2, p.2)
      invFun := fun p => (p.1 / p.2, p.2)
      left_inv := fun p => Prod.ext (mul_div_cancel_right _ _) rfl
      right_inv := fun p => Prod.ext (div_mul_cancel _ _) rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, mul_div_cancel_right, Units.val_mul, ← sub_mul]
  rw [← add_sum_erase univ _ (mem_univ b)]
  simp only [sub_self, zero_mul, sum_const, card_univ]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  have hd : r.val - b.val ≠ 0 :=
    sub_ne_zero.mpr fun h => (mem_erase.mp hr).1 (Units.ext h)
  refine sum_bij (fun y _ => (r.val - b.val) * y.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun y _ => mem_erase.mpr ⟨mul_ne_zero hd y.ne_zero, mem_univ _⟩
  · exact fun _ _ _ _ h => Units.ext (mul_left_cancel₀ hd h)
  · intro t ht
    refine ⟨Units.mk0 (t / (r.val - b.val)) (div_ne_zero (mem_erase.mp ht).1 hd),
      mem_univ _, ?_⟩
    exact mul_div_cancel₀ t hd

/-- The weight of a fixed difference is independent of its nonzero value.
The zero fibre counts only the exceptional ratio, with full multiplicity. -/
theorem sum_ratio_fibre {A : Type*} [AddCommMonoid A]
    (b : Kˣ) (w : Kˣ → A) (m : K) :
    (∑ p : Kˣ × Kˣ, if p.1.val - b.val * p.2.val = m then w (p.1 / p.2) else 0) =
      if m = 0 then Fintype.card Kˣ • w b else ∑ r ∈ univ.erase b, w r := by
  rw [sum_ratio_difference b (fun r t => if t = m then w r else 0)]
  by_cases hm : m = 0
  · simp [hm]
  · simp [hm, Ne.symm hm]

/-- A test function of total sum zero recovers the weight at the chosen slope
up to the total mass of the weights. No division by the field size is needed. -/
theorem sum_ratio_mul_of_sum_eq_zero {R : Type*} [Ring R]
    (b : Kˣ) (w : Kˣ → R) (g : K → R) (hg : ∑ t, g t = 0) :
    (∑ p : Kˣ × Kˣ, w (p.1 / p.2) * g (p.1.val - b.val * p.2.val)) =
      ((Fintype.card K : R) * w b - ∑ r, w r) * g 0 := by
  rw [sum_ratio_difference b (fun r t => w r * g t)]
  simp only [← mul_sum]
  rw [← sum_mul, sum_erase_eq_sub (mem_univ b), sum_erase_eq_sub (mem_univ (0 : K)),
    hg, zero_sub, mul_neg, ← neg_mul, neg_sub, nsmul_eq_mul]
  rw [Fintype.card_eq_card_units_add_one (α := K), Nat.cast_add, Nat.cast_one]
  rw [add_mul, one_mul, add_sub_assoc, add_mul, mul_assoc]

end GoldbachCircleToolkit.RatioFibreSum
