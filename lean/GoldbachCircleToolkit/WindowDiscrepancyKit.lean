/-
Copyright (c) 2026 Kasifa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Stability of reflected window products under bounded cumulative discrepancy.
The two inputs are cumulative functions. No bound on their pointwise
increments or independence of the two signals is required.
-/
import Mathlib

open Finset
noncomputable section

namespace GoldbachCircleToolkit.WindowDiscrepancy

/-- The increment of a cumulative function, truncated at the left endpoint. -/
def inc (F : ℕ → ℝ) (h x : ℕ) : ℝ := F x - F (x - h)

/-- Reflected autocorrelation of increments, with triangular normalization. -/
def reflected (F : ℕ → ℝ) (N h : ℕ) : ℝ :=
  (∑ x ∈ Ico 1 N, inc F h x * inc F h (N - x)) / (2 * (h : ℝ))

theorem inc_sub_le {F G : ℕ → ℝ} {N : ℕ} {D : ℝ}
    (hD : ∀ t ≤ N, |G t - F t| ≤ D) (h : ℕ) {x : ℕ} (hx : x ≤ N) :
    |inc G h x - inc F h x| ≤ 2 * D := by
  unfold inc
  rw [sub_sub_sub_comm, two_mul]
  exact (abs_sub _ _).trans (add_le_add (hD x hx) (hD _ ((Nat.sub_le x h).trans hx)))

/-- One-scale comparison. Only the reference signal needs a window bound. -/
theorem reflected_sub_le {F G : ℕ → ℝ} {N h : ℕ} {D A : ℝ}
    (hD : ∀ t ≤ N, |G t - F t| ≤ D) (hA : ∀ t ≤ N, |inc F h t| ≤ A) :
    |reflected G N h - reflected F N h| ≤
      (↑(N - 1) : ℝ) * (4 * D * (A + D)) / (2 * (h : ℝ)) := by
  have hD0 := (abs_nonneg _).trans (hD N le_rfl)
  have hA0 := (abs_nonneg _).trans (hA N le_rfl)
  unfold reflected
  rw [← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * (h : ℝ)),
    ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← Nat.card_Ico, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => ?_
  have hxN := (mem_Ico.mp hx).2.le
  have hy := Nat.sub_le N x
  have hG : |inc G h (N - x)| ≤ A + 2 * D := by
    simpa only [add_sub_cancel] using
      (abs_add_le (inc F h (N-x)) (inc G h (N-x) - inc F h (N-x))).trans
        (add_le_add (hA _ hy) (inc_sub_le hD h hy))
  rw [show inc G h x * inc G h (N-x) - inc F h x * inc F h (N-x) =
      (inc G h x - inc F h x) * inc G h (N-x) +
      inc F h x * (inc G h (N-x) - inc F h (N-x)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul (inc_sub_le hD h hxN) hG (abs_nonneg _) (by positivity))
    (mul_le_mul (hA _ hxN) (inc_sub_le hD h hy) (abs_nonneg _) hA0)).trans ?_
  exact le_of_eq (by ring)

/-- A geometric sum with a freely chosen lower bound on the square-root scale.
The exponents may have arbitrary gaps. -/
theorem dyadic_sqrt_sum_le (s : Finset ℕ) (r : ℝ)
    (hs : ∀ i ∈ s, r ≤ Real.sqrt ((2 : ℝ) ^ i)) :
    (∑ i ∈ s, r / Real.sqrt ((2 : ℝ) ^ i)) ≤ 4 := by
  induction s using Finset.induction_on_min generalizing r with
  | empty => simp
  | insert a s ha ih =>
    have hnot : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hfirst := hs a (mem_insert_self a s)
    have htail := ih (Real.sqrt 2 * r) (by
      intro i hi
      refine (mul_le_mul_of_nonneg_left hfirst (Real.sqrt_nonneg 2)).trans ?_
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← pow_succ']
      exact Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) (ha i hi)))
    simp only [mul_div_assoc, ← mul_sum] at htail
    rw [sum_insert hnot]
    have ht : (∑ i ∈ s, r / Real.sqrt ((2 : ℝ) ^ i)) ≤ 3 := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.sqrt 2)
      exact htail.trans (by
        have h : (4/3 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]
          norm_num
        linarith)
    exact (add_le_add (div_le_one_of_le₀ hfirst (Real.sqrt_nonneg _)) ht).trans (by norm_num)

/-- Across dyadic scales h ≥ r², a uniform cumulative error costs O(1/r)
when the reference increments grow at most as the square root of h. -/
theorem dyadic_reflected_sub_le {F G : ℕ → ℝ} {N : ℕ} {D K r : ℝ}
    (s : Finset ℕ) (hr : 0 < r) (hK : 0 ≤ K)
    (hs : ∀ i ∈ s, r ≤ Real.sqrt ((2 : ℝ) ^ i))
    (hD : ∀ t ≤ N, |G t - F t| ≤ D)
    (hF : ∀ i ∈ s, ∀ t ≤ N, |inc F (2 ^ i) t| ≤ K * Real.sqrt ((2 : ℝ) ^ i)) :
    (∑ i ∈ s, |reflected G N (2 ^ i) - reflected F N (2 ^ i)|) ≤
      8 * (↑(N - 1) : ℝ) * D * (K + D / r) / r := by
  have hd := (abs_nonneg _).trans (hD N le_rfl)
  let C := 2 * (↑(N - 1) : ℝ) * D * (K + D / r) / r
  have hc : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ i ∈ s, C * (r / Real.sqrt ((2 : ℝ) ^ i)) := by
      refine sum_le_sum fun i hi => (reflected_sub_le hD (hF i hi)).trans ?_
      push_cast
      let u := Real.sqrt ((2 : ℝ) ^ i)
      have hu : 0 < u := hr.trans_le (hs i hi)
      have hb : K * u + D ≤ (K + D / r) * u := by
        rw [add_mul]
        exact add_le_add le_rfl (by
          rw [div_mul_eq_mul_div, le_div_iff₀ hr]
          exact mul_le_mul_of_nonneg_left (hs i hi) hd)
      have hu2 : u ^ 2 = (2 : ℝ) ^ i := Real.sq_sqrt (by positivity)
      calc
        _ ≤ (↑(N - 1) : ℝ) * (4 * D * ((K + D / r) * u)) / (2 * (2 : ℝ) ^ i) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity))
              (by positivity)) (by positivity)
        _ = C * (r / u) := by
          rw [← hu2]
          unfold C
          field_simp
          ring
    _ = C * (∑ i ∈ s, r / Real.sqrt ((2 : ℝ) ^ i)) := (mul_sum ..).symm
    _ ≤ C * 4 := mul_le_mul_of_nonneg_left (dyadic_sqrt_sum_le s r hs) hc
    _ = _ := by unfold C; ring

end GoldbachCircleToolkit.WindowDiscrepancy
