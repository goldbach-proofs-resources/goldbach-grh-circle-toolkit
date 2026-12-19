import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Logarithmic budgets for repeated success conditioning

Use SuccessMoment for powers of one score, or DistinctMoment for a normalized
discounted update. DistinctDecrement bounds the cost when at most half the
mean is removed. The caller supplies the weight updates. The path version
SuccessDecrement.path_exists_small works for a supplied sequence of scales.

Independent Mathlib implementation by ZanyDReam with OpenAI Codex assistance.
Released under Apache-2.0.
-/

namespace GoldbachCircleToolkit.SuccessConditioningKit

/-! Success probabilities under repeated weighting by the same function.
The two variance identities only require nonvanishing denominators,
expressed here via positivity. -/
namespace SuccessMoment

variable {ι : Type*} (X : Finset ι) (w g : ι → ℝ) (k : ℕ)

noncomputable def z : ℝ := ∑ x ∈ X, w x * g x ^ k

noncomputable def p : ℝ := z X w g (k + 1) / z X w g k

theorem p_mul_z (hz : 0 < z X w g k) :
    p X w g k * z X w g k = z X w g (k + 1) :=
  div_mul_cancel₀ _ hz.ne'

theorem variance (hz : 0 < z X w g k) :
    (∑ x ∈ X, w x * g x ^ k * (g x - p X w g k) ^ 2) =
      z X w g (k + 2) - p X w g k * z X w g (k + 1) := by
  calc
    _ = z X w g (k + 2) - 2 * p X w g k * z X w g (k + 1) +
          p X w g k ^ 2 * z X w g k := by
        unfold z
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        rw [pow_add, pow_succ]
        ring
    _ = _ := by
        rw [sq, mul_assoc (p X w g k) (p X w g k), p_mul_z X w g k hz]
        ring

theorem relative_variance (hz : 0 < z X w g k) (hp : 0 < p X w g k) :
    (∑ x ∈ X, w x * g x ^ k * (g x / p X w g k - 1) ^ 2) / z X w g k =
      p X w g (k + 1) / p X w g k - 1 := by
  have h (x : ι) : w x * g x ^ k * (g x / p X w g k - 1) ^ 2 =
      w x * g x ^ k * (g x - p X w g k) ^ 2 / p X w g k ^ 2 := by
    rw [div_sub_one hp.ne', div_pow, mul_div_assoc]
  simp_rw [h, div_eq_mul_inv _ (p X w g k ^ 2)]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, variance X w g k hz,
    show p X w g (k + 1) = z X w g (k + 2) / z X w g (k + 1) from rfl,
    ← p_mul_z X w g k hz]
  field_simp

theorem p_le_one (hw : ∀ x ∈ X, 0 ≤ w x) (hg : ∀ x ∈ X, 0 ≤ g x)
    (hg1 : ∀ x ∈ X, g x ≤ 1) : p X w g k ≤ 1 := by
  have hz : 0 ≤ z X w g k :=
    Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (pow_nonneg (hg x hx) k)
  unfold p
  rcases hz.eq_or_lt with h | h
  · rw [← h, div_zero]
    exact zero_le_one
  rw [div_le_iff₀ h, one_mul]
  unfold z
  apply Finset.sum_le_sum
  intro x hx
  rw [pow_succ, ← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg (hw x hx) (pow_nonneg (hg x hx) k)) (hg1 x hx)

end SuccessMoment


/-! Telescoping relative success gains along arbitrary scales.
Only positivity and the terminal probability cap enter the upper bound.
In particular the gains need not all be nonnegative. -/

namespace SuccessDecrement

variable {p c : ℕ → ℝ} {N : ℕ}

theorem path_log_sum (t : ℕ → ℕ) (hp : ∀ k, 0 < p k)
    (hr : ∀ j < N, 1 + c j = p (t (j + 1)) / p (t j)) :
    ∑ j ∈ Finset.range N, Real.log (1 + c j) =
      Real.log (p (t N)) - Real.log (p (t 0)) := by
  rw [← Finset.sum_range_sub (fun j => Real.log (p (t j))) N]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hr j (Finset.mem_range.mp hj), Real.log_div (hp _).ne' (hp _).ne']

theorem path_log_bound (t : ℕ → ℕ) (hp : ∀ k, 0 < p k) (hcap : p (t N) ≤ 1)
    (hr : ∀ j < N, 1 + c j = p (t (j + 1)) / p (t j)) :
    ∑ j ∈ Finset.range N, Real.log (1 + c j) ≤ -Real.log (p (t 0)) := by
  rw [path_log_sum t hp hr, sub_eq_add_neg]
  exact add_le_of_nonpos_left (Real.log_nonpos (hp _).le hcap)

theorem path_exists_small (t : ℕ → ℕ) (hp : ∀ k, 0 < p k) (hcap : p (t N) ≤ 1)
    (hr : ∀ j < N, 1 + c j = p (t (j + 1)) / p (t j)) (hN : 0 < N) :
    ∃ j < N, Real.log (1 + c j) ≤ -Real.log (p (t 0)) / N := by
  by_contra h
  have hlt : ∑ _j ∈ Finset.range N, -Real.log (p (t 0)) / N <
      ∑ j ∈ Finset.range N, Real.log (1 + c j) := by
    apply Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩
    intro j hj
    exact lt_of_not_ge (fun hj' => h ⟨j, Finset.mem_range.mp hj, hj'⟩)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _
    (Nat.cast_pos.mpr hN : (0 : ℝ) < N).ne'] at hlt
  exact (path_log_bound t hp hcap hr).not_gt hlt

theorem log_sum (s N : ℕ) (hp : ∀ k, 0 < p k)
    (hr : ∀ k, 1 + c k = p (k + 1) / p k) :
    ∑ j ∈ Finset.range N, Real.log (1 + c (s + j)) =
      Real.log (p (s + N)) - Real.log (p s) :=
  path_log_sum (c := fun j => c (s + j)) (fun j => s + j) hp
    (fun j _ => by simpa only [Nat.add_assoc] using hr (s + j))

theorem log_bound (s N : ℕ) (hp : ∀ k, 0 < p k) (hcap : ∀ k, p k ≤ 1)
    (hr : ∀ k, 1 + c k = p (k + 1) / p k) :
    ∑ j ∈ Finset.range N, Real.log (1 + c (s + j)) ≤ -Real.log (p s) :=
  path_log_bound (N := N) (c := fun j => c (s + j)) (fun j => s + j) hp (hcap _)
    (fun j _ => by simpa only [Nat.add_assoc] using hr (s + j))

theorem exists_small (s : ℕ) (hp : ∀ k, 0 < p k) (hcap : ∀ k, p k ≤ 1)
    (hr : ∀ k, 1 + c k = p (k + 1) / p k) (hN : 0 < N) :
    ∃ j < N, Real.log (1 + c (s + j)) ≤ -Real.log (p s) / N :=
  path_exists_small (c := fun j => c (s + j)) (fun j => s + j) hp (hcap _)
    (fun j _ => by simpa only [Nat.add_assoc] using hr (s + j)) hN

end SuccessDecrement


/-! A single reweighting step for sampling without replacement. The identities
also hold for signed weights. A probability interpretation additionally needs
nonnegative weights and a nonnegative multiplier on their support. -/
namespace DistinctMoment

variable {ι : Type*} (X : Finset ι) (w g : ι → ℝ) (b t : ℝ)
    (hw : ∑ x ∈ X, w x = 1) (hb : ∑ x ∈ X, w x * g x = b) (ht : 0 < b - t)

include hw hb ht

theorem sum_reweight :
    (∑ x ∈ X, w x * ((g x - t) / (b - t))) = 1 := by
  simp_rw [div_eq_mul_inv, ← mul_assoc, mul_sub]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, hb, ← Finset.sum_mul, hw, one_mul,
      mul_inv_cancel₀ ht.ne']

theorem mean_reweight :
    (∑ x ∈ X, w x * ((g x - t) / (b - t)) * g x) =
      b + (b - t) * (∑ x ∈ X, w x * ((g x - t) / (b - t) - 1) ^ 2) := by
  have h (x : ι) :
      w x * ((g x - t) / (b - t)) * g x =
        b * (w x * ((g x - t) / (b - t))) + w x * g x - b * w x +
        (b - t) * (w x * ((g x - t) / (b - t) - 1) ^ 2) := by
    field_simp
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_reweight X w g b t hw hb ht, hb, hw, mul_one, add_sub_cancel_right]

end DistinctMoment


/-! A logarithmic budget for success gains without replacement.
The consumed fraction t only enters through the inequality 2 t ≤ b.
No independence assumption is made. -/

namespace DistinctDecrement

theorem log_step {b b' t c : ℝ} (hb : 0 < b) (ht : 2 * t ≤ b) (hc : 0 ≤ c)
    (hr : b' = b + (b - t) * c) :
    Real.log (1 + c) ≤ 2 * (Real.log b' - Real.log b) := by
  have hratio : 1 + c / 2 ≤ b' / b := by
    rw [le_div_iff₀ hb, hr]
    linarith [mul_le_mul_of_nonneg_right ht hc]
  have hpos : 0 < b' := by
    rw [hr]
    exact add_pos_of_pos_of_nonneg hb (mul_nonneg (by linarith) hc)
  have hs : 1 + c ≤ (b' / b) ^ 2 := by
    calc
      _ ≤ (1 + c / 2) ^ 2 := by nlinarith [sq_nonneg c]
      _ ≤ _ := pow_le_pow_left₀ (by linarith) hratio 2
  have h := Real.log_le_log (by linarith : 0 < 1 + c) hs
  rw [Real.log_pow, Real.log_div hpos.ne' hb.ne', Nat.cast_ofNat] at h
  exact h

variable {b t c : ℕ → ℝ} {N : ℕ}
    (hb : ∀ k, 0 < b k) (ht : ∀ k < N, 2 * t k ≤ b k)
    (hc : ∀ k < N, 0 ≤ c k)
    (hr : ∀ k < N, b (k + 1) = b k + (b k - t k) * c k)

include hb ht hc hr

theorem log_sum :
    ∑ k ∈ Finset.range N, Real.log (1 + c k) ≤
      2 * (Real.log (b N) - Real.log (b 0)) := by
  rw [← Finset.sum_range_sub (fun k => Real.log (b k)) N, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have h := Finset.mem_range.mp hk
  exact log_step (hb k) (ht k h) (hc k h) (hr k h)

theorem log_bound (hcap : b N ≤ 1) :
    ∑ k ∈ Finset.range N, Real.log (1 + c k) ≤ -2 * Real.log (b 0) := by
  linarith [log_sum hb ht hc hr, Real.log_nonpos (hb N).le hcap]

theorem exists_small (hcap : b N ≤ 1) (hN : 0 < N) :
    ∃ k < N, Real.log (1 + c k) ≤ -2 * Real.log (b 0) / N := by
  by_contra h
  have hlt : ∑ _k ∈ Finset.range N, -2 * Real.log (b 0) / N <
      ∑ k ∈ Finset.range N, Real.log (1 + c k) := by
    apply Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩
    intro k hk
    exact lt_of_not_ge (fun hk' => h ⟨k, Finset.mem_range.mp hk, hk'⟩)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _
    (Nat.cast_pos.mpr hN : (0 : ℝ) < N).ne'] at hlt
  exact (log_bound hb ht hc hr hcap).not_gt hlt

end DistinctDecrement

end GoldbachCircleToolkit.SuccessConditioningKit
