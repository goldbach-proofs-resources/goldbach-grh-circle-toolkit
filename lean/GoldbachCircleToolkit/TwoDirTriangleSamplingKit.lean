/-
Copyright (c) 2026 dhw1225. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-direction, two-scale discrete triangle sampling lemma

Pure-Mathlib finite proof of the two-direction, two-scale discrete triangle sampling gain:
On the discrete triangle `Δ_n = {(i, j) ∈ ℕ² : i + j ≤ n}` with `n` odd (`N = n + 1 = 2 * h`),
uniformly choosing direction 1 (rows) or direction 2 (columns), with parent uniform slice mean
`a`, child uniform slice mean `b`, and child lower-half corner-biased slice mean `q`, the
two-stage extraction rate
`T = u + (1/2) E[(1 - a) b] + (1/2) E[(1 - a) q]`
satisfies `min(m, (1 - m)^2) ≤ 4648 * (T - m)` and hence `T ≥ m + m * (1 - m)^2 / 5000`,
where `m = min(u, u')`.
-/

namespace GoldbachCircleToolkit.TwoDirTriangleSampling

open Finset
open scoped BigOperators

section BasicAlg

/-- For `a, b ∈ [0, 1]`, `b * (1 - b) ≤ (1 - a) * b + a * (1 - b)`. -/
private lemma mul_one_sub_le_cross {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    b * (1 - b) ≤ (1 - a) * b + a * (1 - b) := by
  nlinarith [sq_nonneg (a - b), mul_nonneg ha0 (sub_nonneg.mpr ha1)]

/-- Discrete slice variance bound: for `g : ι → ℝ` with values in `[0, 1]` and nonempty `s`,
    let `r = (∑ x ∈ s, g x) / s.card`. Then `∑ x ∈ s, (g x - r)^2 ≤ s.card * r * (1 - r)`. -/
lemma sum_sq_sub_avg_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ)
    (hg0 : ∀ x ∈ s, 0 ≤ g x) (hg1 : ∀ x ∈ s, g x ≤ 1) :
    ∑ x ∈ s, (g x - (∑ y ∈ s, g y) / (s.card : ℝ)) ^ 2 ≤
      (s.card : ℝ) * ((∑ y ∈ s, g y) / (s.card : ℝ)) *
        (1 - (∑ y ∈ s, g y) / (s.card : ℝ)) := by
  set n : ℝ := (s.card : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  set S : ℝ := ∑ y ∈ s, g y
  set r : ℝ := S / n
  have hS : S = n * r := by
    dsimp [r]; field_simp [hn.ne']
  have hexp : ∑ x ∈ s, (g x - r) ^ 2 = (∑ x ∈ s, (g x) ^ 2) - n * r ^ 2 := by
    have h1 : ∑ x ∈ s, (g x - r) ^ 2 =
        (∑ x ∈ s, (g x) ^ 2) - 2 * r * (∑ x ∈ s, g x) + ∑ _x ∈ s, r ^ 2 := by
      have ha : ∑ x ∈ s, (g x - r) ^ 2 =
          ∑ x ∈ s, ((g x) ^ 2 - 2 * r * g x + r ^ 2) :=
        sum_congr rfl fun x _ => by ring
      rw [ha, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [h1, sum_const, nsmul_eq_mul]
    change (∑ x ∈ s, (g x) ^ 2) - 2 * r * S + n * r ^ 2 = _
    rw [hS]; ring
  rw [hexp]
  have hsq : ∑ x ∈ s, (g x) ^ 2 ≤ S := by
    refine sum_le_sum fun x hx => ?_
    nlinarith [hg0 x hx, hg1 x hx]
  nlinarith [hS]

/-- Average of `x * (1 - x)` plus variance equals `c * (1 - c)`. -/
lemma avg_mul_one_sub_add_var {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    let n : ℝ := s.card
    let c : ℝ := (∑ x ∈ s, f x) / n
    c * (1 - c) = (∑ x ∈ s, (f x - c) ^ 2) / n + (∑ x ∈ s, f x * (1 - f x)) / n := by
  intro n c
  have hn : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs.card_pos).ne'
  have hS : ∑ x ∈ s, f x = n * c := by
    dsimp [c]; field_simp [hn]
  have h1 : ∑ x ∈ s, (f x - c) ^ 2 + ∑ x ∈ s, f x * (1 - f x) = n * (c * (1 - c)) := by
    rw [← sum_add_distrib]
    have h2 : ∑ x ∈ s, ((f x - c) ^ 2 + f x * (1 - f x)) =
        ∑ x ∈ s, ((1 - 2 * c) * f x + c ^ 2) :=
      sum_congr rfl fun x _ => by ring
    rw [h2, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hS]
    ring
  rw [← add_div, h1, mul_div_cancel_left₀ _ hn]

/-- Variance of `f(S)` is at most `E[(f(S) - g(S'))^2]` for independent uniform `S, S'`. -/
lemma var_le_double_sq_diff {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℝ) :
    let n : ℝ := s.card
    let c : ℝ := (∑ x ∈ s, f x) / n
    (∑ x ∈ s, (f x - c) ^ 2) / n ≤ (∑ x ∈ s, ∑ y ∈ s, (f x - g y) ^ 2) / n ^ 2 := by
  intro n c
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hS : ∑ x ∈ s, f x = n * c := by
    dsimp [c]; field_simp [hn.ne']
  have hstep : ∀ y ∈ s, ∑ x ∈ s, (f x - c) ^ 2 ≤ ∑ x ∈ s, (f x - g y) ^ 2 := by
    intro y _
    have hid : ∑ x ∈ s, (f x - g y) ^ 2 =
        (∑ x ∈ s, (f x - c) ^ 2) + n * (c - g y) ^ 2 := by
      have hsub : ∑ x ∈ s, (f x - g y) ^ 2 =
          ∑ x ∈ s, ((f x - c) ^ 2 + 2 * (c - g y) * (f x - c) + (c - g y) ^ 2) :=
        sum_congr rfl fun x _ => by ring
      rw [hsub, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const,
        nsmul_eq_mul, hS, sum_const, nsmul_eq_mul]
      ring
    rw [hid]
    nlinarith only [sq_nonneg (c - g y), hn]
  have hsum : ∑ y ∈ s, ∑ x ∈ s, (f x - c) ^ 2 ≤ ∑ y ∈ s, ∑ x ∈ s, (f x - g y) ^ 2 :=
    sum_le_sum hstep
  rw [sum_const, nsmul_eq_mul, sum_comm] at hsum
  have hdiv : (n * ∑ x ∈ s, (f x - c) ^ 2) / n ^ 2 ≤
      (∑ x ∈ s, ∑ y ∈ s, (f x - g y) ^ 2) / n ^ 2 :=
    div_le_div_of_nonneg_right hsum (sq_nonneg n)
  have hsimp : (n * ∑ x ∈ s, (f x - c) ^ 2) / n ^ 2 = (∑ x ∈ s, (f x - c) ^ 2) / n := by
    field_simp [hn.ne']
  linarith

end BasicAlg

section DiscreteTriangle

variable (h : ℕ) (hh : 0 < h)

/-- `N = 2 * h` (even), `n = 2 * h - 1` (odd). -/
abbrev sideLen (h : ℕ) : ℕ := 2 * h
abbrev maxIdx (h : ℕ) : ℕ := 2 * h - 1

/-- Uniform row slice mean `r₁(s)` for `s < 2*h`. -/
noncomputable def rowMean (h : ℕ) (g : ℕ → ℕ → ℝ) (s : ℕ) : ℝ :=
  (∑ j ∈ range (2 * h - s), g s j) / ((2 * h - s : ℕ) : ℝ)

/-- Uniform column slice mean `r₂(s)` for `s < 2*h`. -/
noncomputable def colMean (h : ℕ) (g : ℕ → ℕ → ℝ) (s : ℕ) : ℝ :=
  (∑ i ∈ range (2 * h - s), g i s) / ((2 * h - s : ℕ) : ℝ)

/-- Biased row slice mean `q₁(s)` for `s < h`: average of `g(s, j)` over `j ∈ [n - 2s, n - s]`,
    i.e., `j = (2*h - 1 - 2*s) + k` for `k ∈ range (s + 1)`. Zero for `s ≥ h`. -/
noncomputable def rowBias (h : ℕ) (g : ℕ → ℕ → ℝ) (s : ℕ) : ℝ :=
  if s < h then
    (∑ k ∈ range (s + 1), g s (2 * h - 1 - 2 * s + k)) / ((s + 1 : ℕ) : ℝ)
  else 0

/-- Biased column slice mean `q₂(s)` for `s < h`: average of `g(i, s)` over `i ∈ [n - 2s, n - s]`,
    i.e., `i = (2*h - 1 - 2*s) + k` for `k ∈ range (s + 1)`. Zero for `s ≥ h`. -/
noncomputable def colBias (h : ℕ) (g : ℕ → ℕ → ℝ) (s : ℕ) : ℝ :=
  if s < h then
    (∑ k ∈ range (s + 1), g (2 * h - 1 - 2 * s + k) s) / ((s + 1 : ℕ) : ℝ)
  else 0

lemma rowMean_nonneg {h : ℕ} {g : ℕ → ℕ → ℝ} (hg0 : ∀ i j, i + j < 2 * h → 0 ≤ g i j)
    {s : ℕ} (hs : s < 2 * h) : 0 ≤ rowMean h g s := by
  unfold rowMean
  exact div_nonneg (sum_nonneg fun j hj => hg0 s j (by rw [mem_range] at hj; omega))
    (Nat.cast_nonneg _)

lemma rowMean_le_one {h : ℕ} {g : ℕ → ℕ → ℝ} (hg1 : ∀ i j, i + j < 2 * h → g i j ≤ 1)
    {s : ℕ} (hs : s < 2 * h) : rowMean h g s ≤ 1 := by
  unfold rowMean
  have hpos : (0 : ℝ) < ((2 * h - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_one hpos]
  calc ∑ j ∈ range (2 * h - s), g s j
      ≤ ∑ _j ∈ range (2 * h - s), (1 : ℝ) :=
        sum_le_sum fun j hj => hg1 s j (by rw [mem_range] at hj; omega)
    _ = ((2 * h - s : ℕ) : ℝ) := by simp

lemma colMean_nonneg {h : ℕ} {g : ℕ → ℕ → ℝ} (hg0 : ∀ i j, i + j < 2 * h → 0 ≤ g i j)
    {s : ℕ} (hs : s < 2 * h) : 0 ≤ colMean h g s := by
  unfold colMean
  exact div_nonneg (sum_nonneg fun i hi => hg0 i s (by rw [mem_range] at hi; omega))
    (Nat.cast_nonneg _)

lemma colMean_le_one {h : ℕ} {g : ℕ → ℕ → ℝ} (hg1 : ∀ i j, i + j < 2 * h → g i j ≤ 1)
    {s : ℕ} (hs : s < 2 * h) : colMean h g s ≤ 1 := by
  unfold colMean
  have hpos : (0 : ℝ) < ((2 * h - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_one hpos]
  calc ∑ i ∈ range (2 * h - s), g i s
      ≤ ∑ _i ∈ range (2 * h - s), (1 : ℝ) :=
        sum_le_sum fun i hi => hg1 i s (by rw [mem_range] at hi; omega)
    _ = ((2 * h - s : ℕ) : ℝ) := by simp

lemma rowMean_one_sub {h : ℕ} (g : ℕ → ℕ → ℝ) {s : ℕ} (hs : s < 2 * h) :
    rowMean h (fun i j => 1 - g i j) s = 1 - rowMean h g s := by
  unfold rowMean
  have hpos : ((2 * h - s : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, sub_div, div_self hpos]

lemma colMean_one_sub {h : ℕ} (g : ℕ → ℕ → ℝ) {s : ℕ} (hs : s < 2 * h) :
    colMean h (fun i j => 1 - g i j) s = 1 - colMean h g s := by
  unfold colMean
  have hpos : ((2 * h - s : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, sub_div, div_self hpos]

/-- Square variance bound on `[0, h) × [0, h) ⊂ Δ_n`. -/
lemma square_row_var_le {h : ℕ} (hh : 0 < h) (g : ℕ → ℕ → ℝ)
    (hg0 : ∀ i j, i + j < 2 * h → 0 ≤ g i j)
    (hg1 : ∀ i j, i + j < 2 * h → g i j ≤ 1) :
    (∑ i ∈ range h, ∑ j ∈ range h, (g i j - rowMean h g i) ^ 2) / ((h : ℝ) ^ 2) ≤
      4 * ((∑ s ∈ range (2 * h), rowMean h g s * (1 - rowMean h g s)) / ((2 * h : ℕ) : ℝ)) := by
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hstep : ∀ i ∈ range h,
      ∑ j ∈ range h, (g i j - rowMean h g i) ^ 2 ≤
        ((2 * h : ℕ) : ℝ) * (rowMean h g i * (1 - rowMean h g i)) := by
    intro i hi
    rw [mem_range] at hi
    have hsub : range h ⊆ range (2 * h - i) := by
      intro j hj; rw [mem_range] at hj ⊢; omega
    have h1 : ∑ j ∈ range h, (g i j - rowMean h g i) ^ 2 ≤
        ∑ j ∈ range (2 * h - i), (g i j - rowMean h g i) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hne : (range (2 * h - i)).Nonempty := nonempty_range_iff.mpr (by omega)
    have h2 := sum_sq_sub_avg_le (range (2 * h - i)) hne (fun j => g i j)
      (fun j hj => hg0 i j (by rw [mem_range] at hj; omega))
      (fun j hj => hg1 i j (by rw [mem_range] at hj; omega))
    rw [card_range] at h2
    have hrm : rowMean h g i = (∑ y ∈ range (2 * h - i), g i y) / ((2 * h - i : ℕ) : ℝ) := rfl
    rw [← hrm] at h2
    have hle : ((2 * h - i : ℕ) : ℝ) ≤ ((2 * h : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (2 * h) i
    have hprod_nn : 0 ≤ rowMean h g i * (1 - rowMean h g i) :=
      mul_nonneg (rowMean_nonneg hg0 (by omega)) (sub_nonneg.mpr (rowMean_le_one hg1 (by omega)))
    calc ∑ j ∈ range h, (g i j - rowMean h g i) ^ 2
        ≤ ((2 * h - i : ℕ) : ℝ) * rowMean h g i * (1 - rowMean h g i) := h1.trans h2
      _ = ((2 * h - i : ℕ) : ℝ) * (rowMean h g i * (1 - rowMean h g i)) := by ring
      _ ≤ ((2 * h : ℕ) : ℝ) * (rowMean h g i * (1 - rowMean h g i)) :=
        mul_le_mul_of_nonneg_right hle hprod_nn
  have hsum1 : ∑ i ∈ range h, ∑ j ∈ range h, (g i j - rowMean h g i) ^ 2 ≤
      ∑ i ∈ range h, ((2 * h : ℕ) : ℝ) * (rowMean h g i * (1 - rowMean h g i)) :=
    sum_le_sum hstep
  have hsum2 : ∑ i ∈ range h, rowMean h g i * (1 - rowMean h g i) ≤
      ∑ s ∈ range (2 * h), rowMean h g s * (1 - rowMean h g s) := by
    refine sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun s hs _ => ?_
    rw [mem_range] at hs
    exact mul_nonneg (rowMean_nonneg hg0 hs) (sub_nonneg.mpr (rowMean_le_one hg1 hs))
  rw [← mul_sum] at hsum1
  have hN : ((2 * h : ℕ) : ℝ) = 2 * (h : ℝ) := by push_cast; ring
  rw [hN] at hsum1 ⊢
  calc (∑ i ∈ range h, ∑ j ∈ range h, (g i j - rowMean h g i) ^ 2) / (h : ℝ) ^ 2
      ≤ (2 * (h : ℝ) * ∑ s ∈ range (2 * h), rowMean h g s * (1 - rowMean h g s)) / (h : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact hsum1.trans (mul_le_mul_of_nonneg_left hsum2 (by positivity))
    _ = 4 * ((∑ s ∈ range (2 * h), rowMean h g s * (1 - rowMean h g s)) / (2 * (h : ℝ))) := by
        field_simp [hhR.ne']; ring

lemma square_col_var_le {h : ℕ} (hh : 0 < h) (g : ℕ → ℕ → ℝ)
    (hg0 : ∀ i j, i + j < 2 * h → 0 ≤ g i j)
    (hg1 : ∀ i j, i + j < 2 * h → g i j ≤ 1) :
    (∑ i ∈ range h, ∑ j ∈ range h, (g i j - colMean h g j) ^ 2) / ((h : ℝ) ^ 2) ≤
      4 * ((∑ s ∈ range (2 * h), colMean h g s * (1 - colMean h g s)) / ((2 * h : ℕ) : ℝ)) := by
  have hsym := square_row_var_le hh (fun i j => g j i)
    (fun i j hij => hg0 j i (by omega)) (fun i j hij => hg1 j i (by omega))
  have h1 : ∀ s, rowMean h (fun i j => g j i) s = colMean h g s := fun _ => rfl
  simp_rw [h1] at hsym
  rw [sum_comm]
  exact hsym

/-- Low-half uniform bound when `c = avg_{i < h} r₁(i) ≤ 1/2`. -/
lemma low_half_le_of_le_half {h : ℕ} (hh : 0 < h) (g : ℕ → ℕ → ℝ)
    (hg0 : ∀ i j, i + j < 2 * h → 0 ≤ g i j)
    (hg1 : ∀ i j, i + j < 2 * h → g i j ≤ 1)
    (hc : (∑ i ∈ range h, rowMean h g i) / (h : ℝ) ≤ 1 / 2) :
    let A₁ := (∑ s ∈ range (2 * h), rowMean h g s * (1 - rowMean h g s)) / ((2 * h : ℕ) : ℝ)
    let A₂ := (∑ s ∈ range (2 * h), colMean h g s * (1 - colMean h g s)) / ((2 * h : ℕ) : ℝ)
    let W := A₁ + A₂
    (∑ s ∈ range h, rowMean h g s) / ((2 * h : ℕ) : ℝ) ≤ 29 * W ∧
    (∑ s ∈ range h, colMean h g s) / ((2 * h : ℕ) : ℝ) ≤ 29 * W := by
  intro A₁ A₂ W
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hN : ((2 * h : ℕ) : ℝ) = 2 * (h : ℝ) := by push_cast; ring
  have hne : (range h).Nonempty := nonempty_range_iff.mpr hh.ne'
  have hA1_nn : 0 ≤ A₁ := div_nonneg (sum_nonneg fun s hs => by
    rw [mem_range] at hs
    exact mul_nonneg (rowMean_nonneg hg0 hs) (sub_nonneg.mpr (rowMean_le_one hg1 hs))) (by positivity)
  have hA2_nn : 0 ≤ A₂ := div_nonneg (sum_nonneg fun s hs => by
    rw [mem_range] at hs
    exact mul_nonneg (colMean_nonneg hg0 hs) (sub_nonneg.mpr (colMean_le_one hg1 hs))) (by positivity)
  set c : ℝ := (∑ i ∈ range h, rowMean h g i) / (h : ℝ)
  have hc0 : 0 ≤ c := div_nonneg (sum_nonneg fun i hi =>
    rowMean_nonneg hg0 (by rw [mem_range] at hi; omega)) hhR.le
  -- E[(r₁(i) - r₂(j))²] ≤ 8 W
  have hdiff : (∑ i ∈ range h, ∑ j ∈ range h, (rowMean h g i - colMean h g j) ^ 2) / (h : ℝ) ^ 2 ≤
      8 * W := by
    have hpt : ∑ i ∈ range h, ∑ j ∈ range h, (rowMean h g i - colMean h g j) ^ 2 ≤
        2 * (∑ i ∈ range h, ∑ j ∈ range h, (g i j - rowMean h g i) ^ 2) +
        2 * (∑ i ∈ range h, ∑ j ∈ range h, (g i j - colMean h g j) ^ 2) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      nlinarith [sq_nonneg ((rowMean h g i - g i j) + (colMean h g j - g i j))]
    have hr := square_row_var_le hh g hg0 hg1
    have hcl := square_col_var_le hh g hg0 hg1
    calc (∑ i ∈ range h, ∑ j ∈ range h, (rowMean h g i - colMean h g j) ^ 2) / (h : ℝ) ^ 2
        ≤ (2 * (∑ i ∈ range h, ∑ j ∈ range h, (g i j - rowMean h g i) ^ 2) +
           2 * (∑ i ∈ range h, ∑ j ∈ range h, (g i j - colMean h g j) ^ 2)) / (h : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hpt (by positivity)
      _ = 2 * ((∑ i ∈ range h, ∑ j ∈ range h, (g i j - rowMean h g i) ^ 2) / (h : ℝ) ^ 2) +
          2 * ((∑ i ∈ range h, ∑ j ∈ range h, (g i j - colMean h g j) ^ 2) / (h : ℝ) ^ 2) := by ring
      _ ≤ 2 * (4 * A₁) + 2 * (4 * A₂) := by linarith
      _ = 8 * W := by dsimp [W]; ring
  -- Var(r₁(S)) ≤ 8 W
  have hvar : (∑ i ∈ range h, (rowMean h g i - c) ^ 2) / (h : ℝ) ≤ 8 * W := by
    have hv := var_le_double_sq_diff (range h) hne (rowMean h g) (colMean h g)
    rw [card_range] at hv
    exact hv.trans hdiff
  -- avg_{i < h} r₁(1 - r₁) ≤ 2 A₁
  have hlow_a1 : (∑ i ∈ range h, rowMean h g i * (1 - rowMean h g i)) / (h : ℝ) ≤ 2 * A₁ := by
    have hsub : ∑ i ∈ range h, rowMean h g i * (1 - rowMean h g i) ≤
        ∑ s ∈ range (2 * h), rowMean h g s * (1 - rowMean h g s) := by
      refine sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun s hs _ => ?_
      rw [mem_range] at hs
      exact mul_nonneg (rowMean_nonneg hg0 hs) (sub_nonneg.mpr (rowMean_le_one hg1 hs))
    have hdiv := div_le_div_of_nonneg_right hsub hhR.le
    have heq : (∑ s ∈ range (2 * h), rowMean h g s * (1 - rowMean h g s)) / (h : ℝ) = 2 * A₁ := by
      dsimp [A₁]; rw [hN]; field_simp [hhR.ne']
    linarith
  have hlow_a2 : (∑ j ∈ range h, colMean h g j * (1 - colMean h g j)) / (h : ℝ) ≤ 2 * A₂ := by
    have hsub : ∑ j ∈ range h, colMean h g j * (1 - colMean h g j) ≤
        ∑ s ∈ range (2 * h), colMean h g s * (1 - colMean h g s) := by
      refine sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun s hs _ => ?_
      rw [mem_range] at hs
      exact mul_nonneg (colMean_nonneg hg0 hs) (sub_nonneg.mpr (colMean_le_one hg1 hs))
    have hdiv := div_le_div_of_nonneg_right hsub hhR.le
    have heq : (∑ s ∈ range (2 * h), colMean h g s * (1 - colMean h g s)) / (h : ℝ) = 2 * A₂ := by
      dsimp [A₂]; rw [hN]; field_simp [hhR.ne']
    linarith
  -- c(1 - c) ≤ 10 W, hence c ≤ 20 W
  have hc_bound : c ≤ 20 * W := by
    have hid := avg_mul_one_sub_add_var (range h) hne (rowMean h g)
    rw [card_range] at hid
    have hcc : c * (1 - c) ≤ 10 * W := by dsimp [W] at *; linarith
    nlinarith
  -- E[r₂(S')²] ≤ 2 c + 16 W, hence E[r₂(S')] ≤ 58 W
  have hr2_sq : (∑ j ∈ range h, (colMean h g j) ^ 2) / (h : ℝ) ≤ 2 * c + 16 * W := by
    have hpt : ∑ i ∈ range h, ∑ j ∈ range h, (colMean h g j) ^ 2 ≤
        2 * (∑ i ∈ range h, ∑ j ∈ range h, (rowMean h g i) ^ 2) +
        2 * (∑ i ∈ range h, ∑ j ∈ range h, (rowMean h g i - colMean h g j) ^ 2) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      nlinarith [sq_nonneg (2 * rowMean h g i - colMean h g j)]
    have hr1_sq : ∑ i ∈ range h, (rowMean h g i) ^ 2 ≤ ∑ i ∈ range h, rowMean h g i := by
      refine sum_le_sum fun i hi => ?_
      rw [mem_range] at hi
      have hi2 : i < 2 * h := by omega
      nlinarith only [rowMean_nonneg hg0 hi2, rowMean_le_one hg1 hi2]
    have hlhs : ∑ i ∈ range h, ∑ j ∈ range h, (colMean h g j) ^ 2 =
        (h : ℝ) * ∑ j ∈ range h, (colMean h g j) ^ 2 := by
      rw [sum_const, card_range, nsmul_eq_mul]
    have hrhs1 : ∑ i ∈ range h, ∑ j ∈ range h, (rowMean h g i) ^ 2 =
        (h : ℝ) * ∑ i ∈ range h, (rowMean h g i) ^ 2 := by
      simp_rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    rw [hlhs, hrhs1] at hpt
    have hdiv := div_le_div_of_nonneg_right hpt (by positivity : (0 : ℝ) ≤ (h : ℝ) ^ 2)
    have hdiv1 : ((h : ℝ) * ∑ j ∈ range h, (colMean h g j) ^ 2) / (h : ℝ) ^ 2 =
        (∑ j ∈ range h, (colMean h g j) ^ 2) / (h : ℝ) := by field_simp [hhR.ne']
    have hdiv2 : (2 * ((h : ℝ) * ∑ i ∈ range h, (rowMean h g i) ^ 2)) / (h : ℝ) ^ 2 =
        2 * ((∑ i ∈ range h, (rowMean h g i) ^ 2) / (h : ℝ)) := by field_simp [hhR.ne']
    have hr1_avg : (∑ i ∈ range h, (rowMean h g i) ^ 2) / (h : ℝ) ≤ c :=
      div_le_div_of_nonneg_right hr1_sq hhR.le
    rw [hdiv1, add_div, hdiv2, mul_div_assoc] at hdiv
    linarith
  have hr2_mean : (∑ j ∈ range h, colMean h g j) / (h : ℝ) ≤ 58 * W := by
    have heq : ∑ j ∈ range h, colMean h g j =
        (∑ j ∈ range h, (colMean h g j) ^ 2) + ∑ j ∈ range h, colMean h g j * (1 - colMean h g j) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [heq, add_div]
    dsimp [W] at *
    linarith
  constructor
  · rw [hN]
    have : (∑ s ∈ range h, rowMean h g s) / (2 * (h : ℝ)) = c / 2 := by
      dsimp [c]; ring
    rw [this]; linarith
  · rw [hN]
    have : (∑ s ∈ range h, colMean h g s) / (2 * (h : ℝ)) =
        ((∑ j ∈ range h, colMean h g j) / (h : ℝ)) / 2 := by ring
    rw [this]; linarith

/-- High-half slice bound for direction 1:
    `H₁ ≤ 4 A₁ + (4 / (2h)) ∑_{j < h} q₂(j)`. -/
lemma high_row_le_bias {h : ℕ} (hh : 0 < h) (g : ℕ → ℕ → ℝ)
    (hg0 : ∀ i j, i + j < 2 * h → 0 ≤ g i j)
    (hg1 : ∀ i j, i + j < 2 * h → g i j ≤ 1) :
    (∑ v ∈ range h, rowMean h g (2 * h - 1 - v)) / ((2 * h : ℕ) : ℝ) ≤
      4 * ((∑ s ∈ range (2 * h), rowMean h g s * (1 - rowMean h g s)) / ((2 * h : ℕ) : ℝ)) +
      4 * ((∑ j ∈ range h, colBias h g j) / ((2 * h : ℕ) : ℝ)) := by
  have hNpos : (0 : ℝ) < ((2 * h : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Pointwise bound for each v < h (s = 2h - 1 - v, slice length = v + 1):
  have hpt : ∀ v ∈ range h,
      rowMean h g (2 * h - 1 - v) ≤
        4 * (rowMean h g (2 * h - 1 - v) * (1 - rowMean h g (2 * h - 1 - v))) +
        4 * ((∑ j ∈ (range (v + 1)).filter (fun j => v ≤ 2 * j), g (2 * h - 1 - v) j) /
              ((v + 1 : ℕ) : ℝ)) := by
    intro v hv
    rw [mem_range] at hv
    set s := 2 * h - 1 - v
    have hs : s < 2 * h := by omega
    have hlen : 2 * h - s = v + 1 := by omega
    set r := rowMean h g s
    have hr0 : 0 ≤ r := rowMean_nonneg hg0 hs
    have hr1 : r ≤ 1 := rowMean_le_one hg1 hs
    have hvpos : (0 : ℝ) < ((v + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos v)
    by_cases hle : r ≤ 3 / 4
    · have hnn : 0 ≤ (∑ j ∈ (range (v + 1)).filter (fun j => v ≤ 2 * j), g s j) / ((v + 1 : ℕ) : ℝ) :=
        div_nonneg (sum_nonneg fun j hj => by
          rw [mem_filter, mem_range] at hj
          exact hg0 s j (by omega)) hvpos.le
      nlinarith
    · push Not at hle
      -- Split range (v + 1) into 2*j < v and v ≤ 2*j
      have hsplit : ∑ j ∈ range (v + 1), g s j =
          (∑ j ∈ (range (v + 1)).filter (fun j => ¬ (v ≤ 2 * j)), g s j) +
          (∑ j ∈ (range (v + 1)).filter (fun j => v ≤ 2 * j), g s j) := by
        rw [add_comm (∑ j ∈ (range (v + 1)).filter (fun j => ¬ (v ≤ 2 * j)), g s j)]
        exact (sum_filter_add_sum_filter_not (range (v + 1)) (fun j => v ≤ 2 * j) (fun j => g s j)).symm
      have hsmall_card : ((range (v + 1)).filter (fun j => ¬ (v ≤ 2 * j))).card * 2 ≤ v + 1 := by
        have hsub : (range (v + 1)).filter (fun j => ¬ (v ≤ 2 * j)) ⊆ range ((v + 1) / 2) := by
          intro j hj; rw [mem_filter, mem_range] at hj; rw [mem_range]; omega
        have hc := card_le_card hsub
        rw [card_range] at hc
        omega
      have hsmall_sum : ∑ j ∈ (range (v + 1)).filter (fun j => ¬ (v ≤ 2 * j)), g s j ≤
          ((v + 1 : ℕ) : ℝ) / 2 := by
        calc ∑ j ∈ (range (v + 1)).filter (fun j => ¬ (v ≤ 2 * j)), g s j
            ≤ ∑ _j ∈ (range (v + 1)).filter (fun j => ¬ (v ≤ 2 * j)), (1 : ℝ) :=
              sum_le_sum fun j hj => by
                rw [mem_filter, mem_range] at hj
                exact hg1 s j (by omega)
          _ = (((range (v + 1)).filter (fun j => ¬ (v ≤ 2 * j))).card : ℝ) := by simp
          _ ≤ ((v + 1 : ℕ) : ℝ) / 2 := by
              have : ((((range (v + 1)).filter (fun j => ¬ (v ≤ 2 * j))).card : ℝ) * 2) ≤
                  ((v + 1 : ℕ) : ℝ) := by exact_mod_cast hsmall_card
              linarith
      have hr_eq : r = (∑ j ∈ range (v + 1), g s j) / ((v + 1 : ℕ) : ℝ) := by
        dsimp [r, rowMean]; rw [hlen]
      have htail : r - 1 / 2 ≤
          (∑ j ∈ (range (v + 1)).filter (fun j => v ≤ 2 * j), g s j) / ((v + 1 : ℕ) : ℝ) := by
        rw [hr_eq, hsplit, add_div]
        have h1 : (∑ j ∈ (range (v + 1)).filter (fun j => ¬ (v ≤ 2 * j)), g s j) / ((v + 1 : ℕ) : ℝ) ≤
            1 / 2 := by
          rw [div_le_iff₀ hvpos]; linarith
        linarith
      nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
  -- Sum over v ∈ range h
  have hsum_pt := sum_le_sum hpt
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum_pt
  -- Compare first sum to full range (2 * h)
  have hterm1 : ∑ v ∈ range h, rowMean h g (2 * h - 1 - v) * (1 - rowMean h g (2 * h - 1 - v)) ≤
      ∑ s ∈ range (2 * h), rowMean h g s * (1 - rowMean h g s) := by
    let f : ℕ → ℝ := fun s => rowMean h g s * (1 - rowMean h g s)
    change ∑ v ∈ range h, f (2 * h - 1 - v) ≤ ∑ s ∈ range (2 * h), f s
    have hmap : ∑ v ∈ range h, f (2 * h - 1 - v) =
        ∑ s ∈ (range h).image (fun v => 2 * h - 1 - v), f s := by
      rw [sum_image]
      intro a ha b hb hab
      rw [mem_coe, mem_range] at ha hb
      dsimp only at hab
      omega
    rw [hmap]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun s hs _ => ?_
    · intro s hs; rw [mem_image] at hs; obtain ⟨v, hv, rfl⟩ := hs
      rw [mem_range] at hv ⊢; omega
    · rw [mem_range] at hs
      exact mul_nonneg (rowMean_nonneg hg0 hs) (sub_nonneg.mpr (rowMean_le_one hg1 hs))
  -- Exchange v and j in the second sum and compare to ∑_{j < h} colBias h g j
  have hterm2 : ∑ v ∈ range h,
      (∑ j ∈ (range (v + 1)).filter (fun j => v ≤ 2 * j), g (2 * h - 1 - v) j) / ((v + 1 : ℕ) : ℝ) ≤
      ∑ j ∈ range h, colBias h g j := by
    have h1 : ∑ v ∈ range h,
        (∑ j ∈ (range (v + 1)).filter (fun j => v ≤ 2 * j), g (2 * h - 1 - v) j) / ((v + 1 : ℕ) : ℝ) =
        ∑ v ∈ range h, ∑ j ∈ range h,
          if j ≤ v ∧ v ≤ 2 * j then g (2 * h - 1 - v) j / ((v + 1 : ℕ) : ℝ) else 0 := by
      refine sum_congr rfl fun v hv => ?_
      rw [mem_range] at hv
      rw [sum_div, sum_filter]
      symm
      rw [← sum_filter, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext j; simp only [mem_filter, mem_range]; omega
    rw [h1, sum_comm]
    refine sum_le_sum fun j hj => ?_
    rw [mem_range] at hj
    have hcb : colBias h g j =
        (∑ k ∈ range (j + 1), g (2 * h - 1 - 2 * j + k) j) / ((j + 1 : ℕ) : ℝ) := by
      unfold colBias; simp [hj]
    rw [hcb, sum_div]
    -- Rewrite LHS as sum over k = 2*j - v ∈ range (j + 1) (restricted to v < h)
    have hstep : ∑ v ∈ range h,
        (if j ≤ v ∧ v ≤ 2 * j then g (2 * h - 1 - v) j / ((v + 1 : ℕ) : ℝ) else 0) ≤
        ∑ v ∈ (range h).filter (fun v => j ≤ v ∧ v ≤ 2 * j),
          g (2 * h - 1 - v) j / ((j + 1 : ℕ) : ℝ) := by
      rw [sum_filter]
      refine sum_le_sum fun v hv => ?_
      split_ifs with hcond
      · apply div_le_div_of_nonneg_left
        · rw [mem_range] at hv; exact hg0 _ _ (by omega)
        · exact Nat.cast_pos.mpr (Nat.succ_pos j)
        · exact_mod_cast Nat.succ_le_succ hcond.1
      · exact le_rfl
    refine hstep.trans ?_
    have hinj : ∑ v ∈ (range h).filter (fun v => j ≤ v ∧ v ≤ 2 * j),
          g (2 * h - 1 - v) j / ((j + 1 : ℕ) : ℝ) =
        ∑ k ∈ ((range h).filter (fun v => j ≤ v ∧ v ≤ 2 * j)).image (fun v => 2 * j - v),
          g (2 * h - 1 - 2 * j + k) j / ((j + 1 : ℕ) : ℝ) := by
      rw [sum_image]
      · refine sum_congr rfl fun v hv => ?_
        rw [mem_filter, mem_range] at hv
        congr 2; omega
      · intro a ha b hb hab
        rw [mem_coe, mem_filter] at ha hb
        dsimp only at hab
        omega
    rw [hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun k hk _ => ?_
    · intro k hk; rw [mem_image] at hk; obtain ⟨v, hv, rfl⟩ := hk
      rw [mem_filter] at hv; rw [mem_range]; omega
    · rw [mem_range] at hk
      exact div_nonneg (hg0 _ _ (by omega)) (Nat.cast_nonneg _)
  -- Divide by 2*h
  have hcomb : ∑ v ∈ range h, rowMean h g (2 * h - 1 - v) ≤
      4 * (∑ s ∈ range (2 * h), rowMean h g s * (1 - rowMean h g s)) +
      4 * (∑ j ∈ range h, colBias h g j) := by
    linarith
  calc (∑ v ∈ range h, rowMean h g (2 * h - 1 - v)) / ((2 * h : ℕ) : ℝ)
      ≤ (4 * (∑ s ∈ range (2 * h), rowMean h g s * (1 - rowMean h g s)) +
         4 * (∑ j ∈ range h, colBias h g j)) / ((2 * h : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hcomb hNpos.le
    _ = _ := by ring

lemma high_col_le_bias {h : ℕ} (hh : 0 < h) (g : ℕ → ℕ → ℝ)
    (hg0 : ∀ i j, i + j < 2 * h → 0 ≤ g i j)
    (hg1 : ∀ i j, i + j < 2 * h → g i j ≤ 1) :
    (∑ v ∈ range h, colMean h g (2 * h - 1 - v)) / ((2 * h : ℕ) : ℝ) ≤
      4 * ((∑ s ∈ range (2 * h), colMean h g s * (1 - colMean h g s)) / ((2 * h : ℕ) : ℝ)) +
      4 * ((∑ i ∈ range h, rowBias h g i) / ((2 * h : ℕ) : ℝ)) := by
  have hsym := high_row_le_bias hh (fun i j => g j i)
    (fun i j hij => hg0 j i (by omega)) (fun i j hij => hg1 j i (by omega))
  exact hsym

/-- Helper: splitting `range (2 * h)` into lower half `range h` and reversed upper half `2h - 1 - v`. -/
lemma sum_range_double_split (h : ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ range (2 * h), f s =
      (∑ s ∈ range h, f s) + ∑ v ∈ range h, f (2 * h - 1 - v) := by
  have h1 : ∑ s ∈ range (2 * h), f s =
      (∑ s ∈ range h, f s) + ∑ k ∈ range h, f (h + k) := by
    rw [show 2 * h = h + h by omega, sum_range_add]
  rw [h1]
  congr 1
  symm
  rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  congr 1; omega

/-- Tip-cutting bound in Case 2 (`c > 1/2`):
    for `0 ≤ a_area` with `a_area = (1/(2h)^2) ∑_{i+j < 2h} (1 - g i j)`,
    `(1 - u₁)^2 ≤ 4 * a_area`. -/
lemma one_sub_rowAvg_sq_le {h : ℕ} (hh : 0 < h) (g : ℕ → ℕ → ℝ)
    (hg0 : ∀ i j, i + j < 2 * h → 0 ≤ g i j)
    (hg1 : ∀ i j, i + j < 2 * h → g i j ≤ 1) :
    let N : ℝ := ((2 * h : ℕ) : ℝ)
    let u₁ : ℝ := (∑ s ∈ range (2 * h), rowMean h g s) / N
    let a_area : ℝ := (∑ i ∈ range (2 * h), ∑ j ∈ range (2 * h - i), (1 - g i j)) / N ^ 2
    (1 - u₁) ^ 2 ≤ 4 * a_area := by
  intro N u₁ a_area
  have hN : 0 < N := Nat.cast_pos.mpr (by omega)
  have ha0 : 0 ≤ a_area := div_nonneg
    (sum_nonneg fun i hi => sum_nonneg fun j hj => by
      rw [mem_range] at hi hj; linarith [hg1 i j (by omega)]) (by positivity)
  have h1mu : 1 - u₁ = (∑ s ∈ range (2 * h), (1 - rowMean h g s)) / N := by
    dsimp [u₁]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, sub_div, div_self hN.ne']
  have h1mu_nn : 0 ≤ 1 - u₁ := by
    rw [h1mu]
    exact div_nonneg (sum_nonneg fun s hs => by
      rw [mem_range] at hs; linarith [rowMean_le_one hg1 hs]) hN.le
  by_cases ha_zero : a_area = 0
  · -- Then every term 1 - g i j = 0, so rowMean h g s = 1 for all s < 2h
    have hsum0 : ∑ i ∈ range (2 * h), ∑ j ∈ range (2 * h - i), (1 - g i j) = 0 := by
      dsimp [a_area] at ha_zero
      exact (div_eq_zero_iff.mp ha_zero).resolve_right (by positivity)
    have hall : ∀ i ∈ range (2 * h), ∀ j ∈ range (2 * h - i), 1 - g i j = 0 := by
      have h1 := (sum_eq_zero_iff_of_nonneg (fun i hi => sum_nonneg fun j hj => by
        rw [mem_range] at hi hj; linarith [hg1 i j (by omega)])).mp hsum0
      intro i hi
      exact (sum_eq_zero_iff_of_nonneg (fun j hj => by
        rw [mem_range] at hi hj; linarith [hg1 i j (by omega)])).mp (h1 i hi)
    have hu1 : 1 - u₁ = 0 := by
      rw [h1mu]
      have hzero : ∑ s ∈ range (2 * h), (1 - rowMean h g s) = 0 := by
        refine sum_eq_zero fun s hs => ?_
        rw [mem_range] at hs
        rw [← rowMean_one_sub g hs]
        unfold rowMean
        rw [sum_eq_zero (hall s (mem_range.mpr hs)), zero_div]
      rw [hzero, zero_div]
    rw [hu1, ha_zero]; norm_num
  · have ha_pos : 0 < a_area := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
    set t : ℝ := Real.sqrt a_area
    have ht : 0 < t := Real.sqrt_pos.mpr ha_pos
    have hcut : 1 - u₁ ≤ t + a_area / t := by
      rw [h1mu]
      have hsplit : ∑ s ∈ range (2 * h), (1 - rowMean h g s) =
          (∑ s ∈ (range (2 * h)).filter (fun s => ((2 * h - s : ℕ) : ℝ) < t * N), (1 - rowMean h g s)) +
          (∑ s ∈ (range (2 * h)).filter (fun s => ¬ (((2 * h - s : ℕ) : ℝ) < t * N)), (1 - rowMean h g s)) :=
        (sum_filter_add_sum_filter_not _ _ _).symm
      -- First part: at most t * N terms, each ≤ 1
      have htip_card : (((range (2 * h)).filter (fun s => ((2 * h - s : ℕ) : ℝ) < t * N)).card : ℝ) ≤
          t * N := by
        set K := Nat.floor (t * N)
        have hsub : (range (2 * h)).filter (fun s => ((2 * h - s : ℕ) : ℝ) < t * N) ⊆
            (range K).image (fun k => 2 * h - 1 - k) := by
          intro s hs
          rw [mem_filter, mem_range] at hs
          rw [mem_image]
          refine ⟨2 * h - 1 - s, ?_, by omega⟩
          rw [mem_range]
          have hk : (2 * h - 1 - s : ℕ) + 1 = 2 * h - s := by omega
          have hlt : (((2 * h - 1 - s : ℕ) + 1 : ℕ) : ℝ) < t * N := by rw [hk]; exact hs.2
          have hle_fl : 2 * h - 1 - s + 1 ≤ K + 1 := by
            have := Nat.lt_floor_add_one (t * N)
            have : (((2 * h - 1 - s + 1 : ℕ) : ℝ)) < ((K + 1 : ℕ) : ℝ) := by
              push_cast at hlt this ⊢; linarith
            exact_mod_cast le_of_lt this
          -- If 2*h - s < t * N, then 2*h - s ≤ floor(t*N) = K, so 2*h - 1 - s < K
          have hleK : 2 * h - s ≤ K := Nat.le_floor (le_of_lt hs.2)
          omega
        calc (((range (2 * h)).filter (fun s => ((2 * h - s : ℕ) : ℝ) < t * N)).card : ℝ)
            ≤ (((range K).image (fun k => 2 * h - 1 - k)).card : ℝ) :=
              Nat.cast_le.mpr (card_le_card hsub)
          _ ≤ ((range K).card : ℝ) := Nat.cast_le.mpr card_image_le
          _ = (K : ℝ) := by rw [card_range]
          _ ≤ t * N := Nat.floor_le (by positivity)
      have hpart1 : ∑ s ∈ (range (2 * h)).filter (fun s => ((2 * h - s : ℕ) : ℝ) < t * N),
            (1 - rowMean h g s) ≤ t * N := by
        calc _ ≤ ∑ _s ∈ (range (2 * h)).filter (fun s => ((2 * h - s : ℕ) : ℝ) < t * N), (1 : ℝ) :=
              sum_le_sum fun s hs => by
                rw [mem_filter, mem_range] at hs; linarith [rowMean_nonneg hg0 hs.1]
          _ = _ := by simp
          _ ≤ t * N := htip_card
      -- Second part: each slice has length ≥ t * N
      have hpart2 : ∑ s ∈ (range (2 * h)).filter (fun s => ¬ (((2 * h - s : ℕ) : ℝ) < t * N)),
            (1 - rowMean h g s) ≤ (a_area * N ^ 2) / (t * N) := by
        have h1 : ∀ s ∈ (range (2 * h)).filter (fun s => ¬ (((2 * h - s : ℕ) : ℝ) < t * N)),
            1 - rowMean h g s ≤ (∑ j ∈ range (2 * h - s), (1 - g s j)) / (t * N) := by
          intro s hs
          rw [mem_filter, mem_range] at hs
          rw [← rowMean_one_sub g hs.1]
          unfold rowMean
          apply div_le_div_of_nonneg_left
          · exact sum_nonneg fun j hj => by rw [mem_range] at hj; linarith [hg1 s j (by omega)]
          · positivity
          · linarith
        calc _ ≤ ∑ s ∈ (range (2 * h)).filter (fun s => ¬ (((2 * h - s : ℕ) : ℝ) < t * N)),
              (∑ j ∈ range (2 * h - s), (1 - g s j)) / (t * N) := sum_le_sum h1
          _ ≤ ∑ s ∈ range (2 * h), (∑ j ∈ range (2 * h - s), (1 - g s j)) / (t * N) := by
              refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s hs _ => ?_
              rw [mem_range] at hs
              exact div_nonneg (sum_nonneg fun j hj => by
                rw [mem_range] at hj; linarith [hg1 s j (by omega)]) (by positivity)
          _ = (∑ s ∈ range (2 * h), ∑ j ∈ range (2 * h - s), (1 - g s j)) / (t * N) := by
              rw [← sum_div]
          _ = (a_area * N ^ 2) / (t * N) := by dsimp [a_area]; field_simp [hN.ne']
      rw [hsplit, add_div]
      have h1' : (∑ s ∈ (range (2 * h)).filter (fun s => ((2 * h - s : ℕ) : ℝ) < t * N),
          (1 - rowMean h g s)) / N ≤ t := by
        rw [div_le_iff₀ hN]; exact hpart1
      have h2' : (∑ s ∈ (range (2 * h)).filter (fun s => ¬ (((2 * h - s : ℕ) : ℝ) < t * N)),
          (1 - rowMean h g s)) / N ≤ a_area / t := by
        calc _ ≤ ((a_area * N ^ 2) / (t * N)) / N := div_le_div_of_nonneg_right hpart2 hN.le
          _ = a_area / t := by field_simp [hN.ne', ht.ne']
      linarith
    have ht_eq : t + a_area / t = 2 * Real.sqrt a_area := by
      dsimp [t]
      have hsq : Real.sqrt a_area * Real.sqrt a_area = a_area := Real.mul_self_sqrt ha0
      field_simp [ht.ne']
      linarith
    rw [ht_eq] at hcut
    have hsq := mul_self_le_mul_self h1mu_nn hcut
    have h4 : (2 * Real.sqrt a_area) * (2 * Real.sqrt a_area) = 4 * a_area := by
      nlinarith [Real.mul_self_sqrt ha0]
    nlinarith

lemma one_sub_colAvg_sq_le {h : ℕ} (hh : 0 < h) (g : ℕ → ℕ → ℝ)
    (hg0 : ∀ i j, i + j < 2 * h → 0 ≤ g i j)
    (hg1 : ∀ i j, i + j < 2 * h → g i j ≤ 1) :
    let N : ℝ := ((2 * h : ℕ) : ℝ)
    let u₂ : ℝ := (∑ s ∈ range (2 * h), colMean h g s) / N
    let a_area : ℝ := (∑ i ∈ range (2 * h), ∑ j ∈ range (2 * h - i), (1 - g i j)) / N ^ 2
    (1 - u₂) ^ 2 ≤ 4 * a_area := by
  have hsym := one_sub_rowAvg_sq_le hh (fun i j => g j i)
    (fun i j hij => hg0 j i (by omega)) (fun i j hij => hg1 j i (by omega))
  -- Show triangle sum is symmetric in i, j
  have htri : ∑ i ∈ range (2 * h), ∑ j ∈ range (2 * h - i), (1 - g j i) =
      ∑ i ∈ range (2 * h), ∑ j ∈ range (2 * h - i), (1 - g i j) := by
    have h1 : ∀ f : ℕ → ℕ → ℝ,
        ∑ i ∈ range (2 * h), ∑ j ∈ range (2 * h - i), f i j =
        ∑ i ∈ range (2 * h), ∑ j ∈ range (2 * h), if i + j < 2 * h then f i j else 0 := by
      intro f
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext j; simp only [mem_filter, mem_range]; omega
    rw [h1 (fun i j => 1 - g j i), h1 (fun i j => 1 - g i j), sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Nat.add_comm]
  dsimp only at hsym ⊢
  rw [htri] at hsym
  exact hsym

set_option maxHeartbeats 600000 in
/-- **Theorem 1.1 (Two-direction, two-scale discrete triangle sampling gain)**.
    Takes an arbitrary finite pairing space `Ω` with probability weights `w : Ω → ℝ`
    (summing to `1`), direction `dir : Ω → Bool` (`false` = row, `true` = col),
    child longitudinal index `sp : Ω → ℕ`, parent uniform slice success `a : Ω → ℝ`,
    and child grid function `g : ℕ → ℕ → ℝ` (averaged over child strategy) on `Δ_{2h-1}`,
    requiring ONLY that the marginal of `(dir, sp)` under `w` is uniform on `Bool × range (2*h)`. -/
theorem two_dir_two_scale_gain {Ω : Type*} (S : Finset Ω) (w : Ω → ℝ)
    (hw0 : ∀ ω ∈ S, 0 ≤ w ω) (hw1 : ∑ ω ∈ S, w ω = 1)
    (h : ℕ) (hh : 0 < h)
    (dir : Ω → Bool) (sp : Ω → ℕ)
    (a : Ω → ℝ) (ha0 : ∀ ω ∈ S, 0 ≤ a ω) (ha1 : ∀ ω ∈ S, a ω ≤ 1)
    (g : ℕ → ℕ → ℝ) (hg0 : ∀ i j, i + j < 2 * h → 0 ≤ g i j)
    (hg1 : ∀ i j, i + j < 2 * h → g i j ≤ 1)
    (hmarg : ∀ (d : Bool) (s : ℕ), s < 2 * h →
      ∑ ω ∈ S.filter (fun ω => dir ω = d ∧ sp ω = s), w ω = 1 / (2 * ((2 * h : ℕ) : ℝ)))
    (hsp_lt : ∀ ω ∈ S, sp ω < 2 * h) :
    let b : Ω → ℝ := fun ω => if dir ω then colMean h g (sp ω) else rowMean h g (sp ω)
    let q : Ω → ℝ := fun ω => if dir ω then colBias h g (sp ω) else rowBias h g (sp ω)
    let u : ℝ := ∑ ω ∈ S, w ω * a ω
    let u' : ℝ := ∑ ω ∈ S, w ω * b ω
    let m : ℝ := min u u'
    let T : ℝ := u + (1 / 2) * (∑ ω ∈ S, w ω * ((1 - a ω) * b ω)) +
                     (1 / 2) * (∑ ω ∈ S, w ω * ((1 - a ω) * q ω))
    let V : ℝ := T - m
    min m ((1 - m) ^ 2) ≤ 4648 * V ∧ m + m * (1 - m) ^ 2 / 5000 ≤ T := by
  classical
  intro b q u u' m T V
  have hN : (0 : ℝ) < ((2 * h : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2N : (0 : ℝ) < 2 * ((2 * h : ℕ) : ℝ) := by positivity
  -- Helper: expectation of a function of `(dir ω, sp ω)` under `w`
  have hexp_marg : ∀ F : Bool → ℕ → ℝ,
      ∑ ω ∈ S, w ω * F (dir ω) (sp ω) =
        ((∑ s ∈ range (2 * h), F false s) + ∑ s ∈ range (2 * h), F true s) / (2 * ((2 * h : ℕ) : ℝ)) := by
    intro F
    let P : Finset (Bool × ℕ) := (Finset.univ : Finset Bool) ×ˢ range (2 * h)
    have hpart : S = P.biUnion
        (fun p : Bool × ℕ => S.filter (fun ω => dir ω = p.1 ∧ sp ω = p.2)) := by
      ext ω
      simp only [P, mem_biUnion, mem_filter]
      constructor
      · intro hω; exact ⟨(dir ω, sp ω), mem_product.mpr ⟨mem_univ _, mem_range.mpr (hsp_lt ω hω)⟩, hω, rfl, rfl⟩
      · rintro ⟨_, _, hω, _, _⟩; exact hω
    have hdisj : Set.PairwiseDisjoint (P : Set (Bool × ℕ))
        (fun p : Bool × ℕ => S.filter (fun ω => dir ω = p.1 ∧ sp ω = p.2)) := by
      intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ω h1 h2
      rw [mem_filter] at h1 h2
      apply hne; ext <;> [exact h1.2.1.symm.trans h2.2.1; exact h1.2.2.symm.trans h2.2.2]
    conv_lhs => rw [hpart]
    rw [sum_biUnion hdisj]
    have hinner : ∀ p ∈ P,
        ∑ ω ∈ S.filter (fun ω => dir ω = p.1 ∧ sp ω = p.2), w ω * F (dir ω) (sp ω) =
          F p.1 p.2 / (2 * ((2 * h : ℕ) : ℝ)) := by
      intro p hp
      dsimp only [P] at hp
      rw [mem_product, mem_range] at hp
      have hc : ∑ ω ∈ S.filter (fun ω => dir ω = p.1 ∧ sp ω = p.2), w ω * F (dir ω) (sp ω) =
          (∑ ω ∈ S.filter (fun ω => dir ω = p.1 ∧ sp ω = p.2), w ω) * F p.1 p.2 := by
        rw [sum_mul]
        refine sum_congr rfl fun ω hω => ?_
        rw [mem_filter] at hω; rw [hω.2.1, hω.2.2]
      rw [hc, hmarg p.1 p.2 hp.2]; ring
    rw [sum_congr rfl hinner]
    dsimp only [P]
    rw [sum_product, Fintype.sum_bool, add_comm, ← sum_div, ← sum_div, ← add_div]
  -- Bounds on b, q
  have hb0 : ∀ ω ∈ S, 0 ≤ b ω := fun ω hω => by
    dsimp [b]; split_ifs
    · exact colMean_nonneg hg0 (hsp_lt ω hω)
    · exact rowMean_nonneg hg0 (hsp_lt ω hω)
  have hb1 : ∀ ω ∈ S, b ω ≤ 1 := fun ω hω => by
    dsimp [b]; split_ifs
    · exact colMean_le_one hg1 (hsp_lt ω hω)
    · exact rowMean_le_one hg1 (hsp_lt ω hω)
  have hq0 : ∀ ω ∈ S, 0 ≤ q ω := fun ω hω => by
    dsimp [q]; split_ifs
    · unfold colBias; split_ifs with hs
      · exact div_nonneg (sum_nonneg fun k hk => by rw [mem_range] at hk; exact hg0 _ _ (by omega))
          (Nat.cast_nonneg _)
      · exact le_rfl
    · unfold rowBias; split_ifs with hs
      · exact div_nonneg (sum_nonneg fun k hk => by rw [mem_range] at hk; exact hg0 _ _ (by omega))
          (Nat.cast_nonneg _)
      · exact le_rfl
  have hq1 : ∀ ω ∈ S, q ω ≤ 1 := fun ω hω => by
    dsimp [q]; split_ifs
    · unfold colBias; split_ifs with hs
      · have hpos : (0 : ℝ) < ((sp ω + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        rw [div_le_one hpos]
        calc ∑ k ∈ range (sp ω + 1), g (2 * h - 1 - 2 * sp ω + k) (sp ω)
            ≤ ∑ _k ∈ range (sp ω + 1), (1 : ℝ) :=
              sum_le_sum fun k hk => by rw [mem_range] at hk; exact hg1 _ _ (by omega)
          _ = _ := by simp
      · norm_num
    · unfold rowBias; split_ifs with hs
      · have hpos : (0 : ℝ) < ((sp ω + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        rw [div_le_one hpos]
        calc ∑ k ∈ range (sp ω + 1), g (sp ω) (2 * h - 1 - 2 * sp ω + k)
            ≤ ∑ _k ∈ range (sp ω + 1), (1 : ℝ) :=
              sum_le_sum fun k hk => by rw [mem_range] at hk; exact hg1 _ _ (by omega)
          _ = _ := by simp
      · norm_num
  -- Basic inequalities on A, B, C, V
  set A := ∑ ω ∈ S, w ω * ((1 - a ω) * b ω)
  set B := ∑ ω ∈ S, w ω * (a ω * (1 - b ω))
  set C := ∑ ω ∈ S, w ω * ((1 - a ω) * q ω)
  have hA0 : 0 ≤ A := sum_nonneg fun ω hω =>
    mul_nonneg (hw0 ω hω) (mul_nonneg (sub_nonneg.mpr (ha1 ω hω)) (hb0 ω hω))
  have hB0 : 0 ≤ B := sum_nonneg fun ω hω =>
    mul_nonneg (hw0 ω hω) (mul_nonneg (ha0 ω hω) (sub_nonneg.mpr (hb1 ω hω)))
  have hC0 : 0 ≤ C := sum_nonneg fun ω hω =>
    mul_nonneg (hw0 ω hω) (mul_nonneg (sub_nonneg.mpr (ha1 ω hω)) (hq0 ω hω))
  have hu0 : 0 ≤ u := sum_nonneg fun ω hω => mul_nonneg (hw0 ω hω) (ha0 ω hω)
  have hu'0 : 0 ≤ u' := sum_nonneg fun ω hω => mul_nonneg (hw0 ω hω) (hb0 ω hω)
  have hm0 : 0 ≤ m := le_min hu0 hu'0
  have hu1 : u ≤ 1 := by
    calc u ≤ ∑ ω ∈ S, w ω * 1 := sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (ha1 ω hω) (hw0 ω hω)
      _ = 1 := by simp [hw1]
  have hu'1 : u' ≤ 1 := by
    calc u' ≤ ∑ ω ∈ S, w ω * 1 := sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hb1 ω hω) (hw0 ω hω)
      _ = 1 := by simp [hw1]
  have hm1 : m ≤ 1 := min_le_of_left_le hu1
  have hT_le_one : T ≤ 1 := by
    have h1 : A + C ≤ 2 * (1 - u) := by
      have : A + C = ∑ ω ∈ S, w ω * ((1 - a ω) * (b ω + q ω)) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun ω _ => by ring
      rw [this]
      calc ∑ ω ∈ S, w ω * ((1 - a ω) * (b ω + q ω))
          ≤ ∑ ω ∈ S, w ω * ((1 - a ω) * 2) :=
            sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith [hb1 ω hω, hq1 ω hω]) (sub_nonneg.mpr (ha1 ω hω)))
              (hw0 ω hω)
        _ = 2 * (∑ ω ∈ S, w ω - ∑ ω ∈ S, w ω * a ω) := by
            rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun ω _ => by ring
        _ = 2 * (1 - u) := by rw [hw1]
    dsimp [T]; linarith
  have hV_ge : 0 ≤ V := by dsimp [V, T, m]; linarith [min_le_left u u']
  have hV_le : V ≤ 1 := by dsimp [V]; linarith
  have hA_le : A ≤ 2 * V := by dsimp [V, T, m]; linarith [min_le_left u u']
  have hC_le : C ≤ 2 * V := by dsimp [V, T, m]; linarith [min_le_left u u']
  have hB_eq : B = A + u - u' := by
    dsimp [A, B, u, u']
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun ω _ => by ring
  have hB_le : B ≤ 3 * V := by
    dsimp [V, T, m] at *
    linarith [min_le_left u u', min_le_right u u']
  have hu'_sub_m : u' - m ≤ 2 * V := by
    by_cases hle : u' ≤ u
    · have : m = u' := min_eq_right hle
      linarith
    · push Not at hle
      have : m = u := min_eq_left hle.le
      -- u' - u = A - B ≤ A ≤ 2 V
      linarith
  -- Express A₁, A₂, W'
  set A₁ := (∑ s ∈ range (2 * h), rowMean h g s * (1 - rowMean h g s)) / ((2 * h : ℕ) : ℝ)
  set A₂ := (∑ s ∈ range (2 * h), colMean h g s * (1 - colMean h g s)) / ((2 * h : ℕ) : ℝ)
  set W' := A₁ + A₂
  have hW'_eq : W' = 2 * ∑ ω ∈ S, w ω * (b ω * (1 - b ω)) := by
    have hm := hexp_marg (fun d s =>
      (if d then colMean h g s else rowMean h g s) * (1 - if d then colMean h g s else rowMean h g s))
    dsimp [b]
    rw [hm]
    dsimp [W', A₁, A₂]
    field_simp [hN.ne']
  have hW'_le : W' ≤ 10 * V := by
    rw [hW'_eq]
    have h1 : ∑ ω ∈ S, w ω * (b ω * (1 - b ω)) ≤ A + B := by
      dsimp [A, B]
      rw [← sum_add_distrib]
      refine sum_le_sum fun ω hω => ?_
      have hpt := mul_one_sub_le_cross (b := b ω) (ha0 ω hω) (ha1 ω hω)
      nlinarith [hw0 ω hω]
    linarith
  -- Express u' via rowMean and colMean
  have hu'_eq : u' =
      ((∑ s ∈ range (2 * h), rowMean h g s) / ((2 * h : ℕ) : ℝ) +
       (∑ s ∈ range (2 * h), colMean h g s) / ((2 * h : ℕ) : ℝ)) / 2 := by
    have hm := hexp_marg (fun d s => if d then colMean h g s else rowMean h g s)
    dsimp [u', b] at *
    rw [hm]; ring
  -- Main case split on c = avg_{i < h} r₁(i)
  have hmain : min m ((1 - m) ^ 2) ≤ 4648 * V := by
    by_cases hc : (∑ i ∈ range h, rowMean h g i) / (h : ℝ) ≤ 1 / 2
    · -- Case 1: c ≤ 1/2 => m ≤ 1490 V ≤ 4648 V
      have ⟨hL1, hL2⟩ := low_half_le_of_le_half hh g hg0 hg1 hc
      have hH1 := high_row_le_bias hh g hg0 hg1
      have hH2 := high_col_le_bias hh g hg0 hg1
      -- Bound (∑ q₁ + ∑ q₂) / (2h) using C + B + L₁ + L₂
      have hq_exp : ((∑ s ∈ range (2 * h), rowBias h g s) + ∑ s ∈ range (2 * h), colBias h g s) /
          (2 * ((2 * h : ℕ) : ℝ)) = ∑ ω ∈ S, w ω * q ω :=
        (hexp_marg (fun d s => if d then colBias h g s else rowBias h g s)).symm
      have hq_trim1 : ∑ s ∈ range (2 * h), rowBias h g s = ∑ i ∈ range h, rowBias h g i := by
        rw [show 2 * h = h + h by omega, sum_range_add]
        have hz : ∑ k ∈ range h, rowBias h g (h + k) = 0 :=
          sum_eq_zero fun k _ => by unfold rowBias; split_ifs with hk; omega; rfl
        linarith
      have hq_trim2 : ∑ s ∈ range (2 * h), colBias h g s = ∑ j ∈ range h, colBias h g j := by
        rw [show 2 * h = h + h by omega, sum_range_add]
        have hz : ∑ k ∈ range h, colBias h g (h + k) = 0 :=
          sum_eq_zero fun k _ => by unfold colBias; split_ifs with hk; omega; rfl
        linarith
      -- On sp ω < h: q ω ≤ (1 - a ω) * q ω + a ω ≤ (1 - a ω) * q ω + a ω * (1 - b ω) + b ω
      have hq_bound : ∑ ω ∈ S, w ω * q ω ≤
          C + B + ((∑ s ∈ range h, rowMean h g s) / ((2 * h : ℕ) : ℝ) +
                   (∑ s ∈ range h, colMean h g s) / ((2 * h : ℕ) : ℝ)) / 2 := by
        have hlow_b : ((∑ s ∈ range h, rowMean h g s) / ((2 * h : ℕ) : ℝ) +
                       (∑ s ∈ range h, colMean h g s) / ((2 * h : ℕ) : ℝ)) / 2 =
            ∑ ω ∈ S, w ω * (if sp ω < h then b ω else 0) := by
          have hm := hexp_marg (fun d s => if s < h then (if d then colMean h g s else rowMean h g s) else 0)
          dsimp [b]
          rw [hm]
          have ht1 : ∑ s ∈ range (2 * h), (if s < h then rowMean h g s else 0) =
              ∑ s ∈ range h, rowMean h g s := by
            rw [show 2 * h = h + h by omega, sum_range_add]
            have h1 : ∑ s ∈ range h, (if s < h then rowMean h g s else 0) = ∑ s ∈ range h, rowMean h g s :=
              sum_congr rfl fun s hs => by rw [mem_range] at hs; simp [hs]
            have h2 : ∑ k ∈ range h, (if h + k < h then rowMean h g (h + k) else 0) = 0 :=
              sum_eq_zero fun k _ => by split_ifs with hk; omega; rfl
            linarith
          have ht2 : ∑ s ∈ range (2 * h), (if s < h then colMean h g s else 0) =
              ∑ s ∈ range h, colMean h g s := by
            rw [show 2 * h = h + h by omega, sum_range_add]
            have h1 : ∑ s ∈ range h, (if s < h then colMean h g s else 0) = ∑ s ∈ range h, colMean h g s :=
              sum_congr rfl fun s hs => by rw [mem_range] at hs; simp [hs]
            have h2 : ∑ k ∈ range h, (if h + k < h then colMean h g (h + k) else 0) = 0 :=
              sum_eq_zero fun k _ => by split_ifs with hk; omega; rfl
            linarith
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ht1, ht2]; ring
        rw [hlow_b]
        dsimp [C, B]
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_le_sum fun ω hω => ?_
        by_cases hsp : sp ω < h
        · simp only [hsp, ite_true]
          have hsc : q ω ≤ (1 - a ω) * q ω + a ω * (1 - b ω) + b ω := by
            nlinarith only [ha0 ω hω, ha1 ω hω, hb0 ω hω, hb1 ω hω, hq1 ω hω]
          have hmul := mul_le_mul_of_nonneg_left hsc (hw0 ω hω)
          linarith only [hmul]
        · simp only [hsp, ite_false]
          have hq0_eq : q ω = 0 := by
            dsimp [q]; split_ifs <;> [unfold colBias; unfold rowBias] <;> simp [hsp]
          rw [hq0_eq, mul_zero]
          have hsc : 0 ≤ (1 - a ω) * 0 + a ω * (1 - b ω) := by
            nlinarith only [ha0 ω hω, hb1 ω hω]
          have hmul := mul_le_mul_of_nonneg_left hsc (hw0 ω hω)
          linarith only [hmul]
      -- Combine 2 * u' = (L₁ + L₂) + (H₁ + H₂)
      have h2u' : 2 * u' =
          (∑ s ∈ range h, rowMean h g s) / ((2 * h : ℕ) : ℝ) +
          (∑ v ∈ range h, rowMean h g (2 * h - 1 - v)) / ((2 * h : ℕ) : ℝ) +
          (∑ s ∈ range h, colMean h g s) / ((2 * h : ℕ) : ℝ) +
          (∑ v ∈ range h, colMean h g (2 * h - 1 - v)) / ((2 * h : ℕ) : ℝ) := by
        rw [hu'_eq, sum_range_double_split h (rowMean h g), sum_range_double_split h (colMean h g)]
        ring
      have hq_sum_le : ((∑ i ∈ range h, rowBias h g i) / ((2 * h : ℕ) : ℝ) +
                        (∑ j ∈ range h, colBias h g j) / ((2 * h : ℕ) : ℝ)) ≤
          2 * C + 2 * B + (∑ s ∈ range h, rowMean h g s) / ((2 * h : ℕ) : ℝ) +
                          (∑ s ∈ range h, colMean h g s) / ((2 * h : ℕ) : ℝ) := by
        rw [hq_trim1, hq_trim2] at hq_exp
        have : ((∑ i ∈ range h, rowBias h g i) / ((2 * h : ℕ) : ℝ) +
                (∑ j ∈ range h, colBias h g j) / ((2 * h : ℕ) : ℝ)) =
               2 * (∑ ω ∈ S, w ω * q ω) := by
          rw [← hq_exp]; ring
        linarith
      have h2u'_le : 2 * u' ≤ 2980 * V := by
        dsimp [W', A₁, A₂] at hL1 hL2 hW'_le
        linarith only [h2u', hL1, hL2, hH1, hH2, hq_sum_le, hW'_le, hC_le, hB_le]
      have hm_le : m ≤ 1490 * V := by linarith only [h2u'_le, min_le_right u u']
      exact (min_le_left _ _).trans (by linarith only [hm_le, hV_ge])
    · -- Case 2: c > 1/2 => (1 - m)^2 ≤ 4648 V
      push Not at hc
      let g' : ℕ → ℕ → ℝ := fun i j => 1 - g i j
      have hg'0 : ∀ i j, i + j < 2 * h → 0 ≤ g' i j := fun i j hij => by dsimp [g']; linarith [hg1 i j hij]
      have hg'1 : ∀ i j, i + j < 2 * h → g' i j ≤ 1 := fun i j hij => by dsimp [g']; linarith [hg0 i j hij]
      have hc' : (∑ i ∈ range h, rowMean h g' i) / (h : ℝ) ≤ 1 / 2 := by
        have h1 : ∑ i ∈ range h, rowMean h g' i = (h : ℝ) - ∑ i ∈ range h, rowMean h g i := by
          have : ∑ i ∈ range h, rowMean h g' i = ∑ i ∈ range h, (1 - rowMean h g i) :=
            sum_congr rfl fun i hi => rowMean_one_sub g (by rw [mem_range] at hi; omega)
          rw [this, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
        rw [h1, sub_div, div_self (Nat.cast_pos.mpr hh).ne']
        linarith
      have ⟨hL1', hL2'⟩ := low_half_le_of_le_half hh g' hg'0 hg'1 hc'
      -- W for g' equals W' for g
      have hA1' : (∑ s ∈ range (2 * h), rowMean h g' s * (1 - rowMean h g' s)) / ((2 * h : ℕ) : ℝ) = A₁ := by
        congr 1; refine sum_congr rfl fun s hs => ?_
        rw [mem_range] at hs; rw [rowMean_one_sub g hs]; ring
      have hA2' : (∑ s ∈ range (2 * h), colMean h g' s * (1 - colMean h g' s)) / ((2 * h : ℕ) : ℝ) = A₂ := by
        congr 1; refine sum_congr rfl fun s hs => ?_
        rw [mem_range] at hs; rw [colMean_one_sub g hs]; ring
      rw [hA1', hA2'] at hL1' hL2'
      -- Every (i, j) with i + j < 2*h has i < h or j < h => a_area ≤ L₁' + L₂' ≤ 58 W'
      set a_area := (∑ i ∈ range (2 * h), ∑ j ∈ range (2 * h - i), (1 - g i j)) / ((2 * h : ℕ) : ℝ) ^ 2
      have ha_le : a_area ≤ 58 * W' := by
        have hcov : ∑ i ∈ range (2 * h), ∑ j ∈ range (2 * h - i), (1 - g i j) ≤
            (∑ i ∈ range h, ∑ j ∈ range (2 * h - i), (1 - g i j)) +
            (∑ j ∈ range h, ∑ i ∈ range (2 * h - j), (1 - g i j)) := by
          rw [show 2 * h = h + h by omega, sum_range_add]
          refine add_le_add le_rfl ?_
          -- For i = h + k (k < h) and j < 2h - (h + k) = h - k, we have j < h and i < 2h - j
          have hstep : ∑ k ∈ range h, ∑ j ∈ range (h + h - (h + k)), (1 - g (h + k) j) =
              ∑ j ∈ range h, ∑ k ∈ range (h - j), (1 - g (h + k) j) := by
            have h1 : ∀ k ∈ range h,
                ∑ j ∈ range (h + h - (h + k)), (1 - g (h + k) j) =
                ∑ j ∈ range h, if j < h - k then 1 - g (h + k) j else 0 := by
              intro k hk; rw [mem_range] at hk
              rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
              ext j; simp only [mem_filter, mem_range]; omega
            rw [sum_congr rfl h1, sum_comm]
            refine sum_congr rfl fun j hj => ?_
            rw [mem_range] at hj
            rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
            ext k; simp only [mem_filter, mem_range]; omega
          rw [hstep]
          refine sum_le_sum fun j hj => ?_
          rw [mem_range] at hj
          have hinj : ∑ k ∈ range (h - j), (1 - g (h + k) j) =
              ∑ i ∈ (range (h - j)).image (fun k => h + k), (1 - g i j) := by
            rw [sum_image]; intro a _ b _ hab; dsimp only at hab; omega
          rw [hinj]
          refine sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ => ?_
          · intro i hi; rw [mem_image] at hi; obtain ⟨k, hk, rfl⟩ := hi
            rw [mem_range] at hk ⊢; omega
          · rw [mem_range] at hi; linarith [hg1 i j (by omega)]
        have hrow_le : ∑ i ∈ range h, ∑ j ∈ range (2 * h - i), (1 - g i j) ≤
            ((2 * h : ℕ) : ℝ) * ∑ i ∈ range h, rowMean h g' i := by
          rw [mul_sum]
          refine sum_le_sum fun i hi => ?_
          rw [mem_range] at hi
          have hpos : (0 : ℝ) < ((2 * h - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have heq : ∑ j ∈ range (2 * h - i), (1 - g i j) =
              ((2 * h - i : ℕ) : ℝ) * rowMean h g' i := by
            dsimp [rowMean, g']; field_simp [hpos.ne']
          rw [heq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (2 * h) i)
            (rowMean_nonneg hg'0 (by omega))
        have hcol_le : ∑ j ∈ range h, ∑ i ∈ range (2 * h - j), (1 - g i j) ≤
            ((2 * h : ℕ) : ℝ) * ∑ j ∈ range h, colMean h g' j := by
          rw [mul_sum]
          refine sum_le_sum fun j hj => ?_
          rw [mem_range] at hj
          have hpos : (0 : ℝ) < ((2 * h - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have heq : ∑ i ∈ range (2 * h - j), (1 - g i j) =
              ((2 * h - j : ℕ) : ℝ) * colMean h g' j := by
            dsimp [colMean, g']; field_simp [hpos.ne']
          rw [heq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (2 * h) j)
            (colMean_nonneg hg'0 (by omega))
        have hdiv : a_area ≤
            (∑ i ∈ range h, rowMean h g' i) / ((2 * h : ℕ) : ℝ) +
            (∑ j ∈ range h, colMean h g' j) / ((2 * h : ℕ) : ℝ) := by
          dsimp [a_area]
          have hnum : ∑ i ∈ range (2 * h), ∑ j ∈ range (2 * h - i), (1 - g i j) ≤
              ((2 * h : ℕ) : ℝ) * (∑ i ∈ range h, rowMean h g' i + ∑ j ∈ range h, colMean h g' j) := by
            linarith only [hcov, hrow_le, hcol_le]
          calc _ ≤ (((2 * h : ℕ) : ℝ) * (∑ i ∈ range h, rowMean h g' i + ∑ j ∈ range h, colMean h g' j)) /
                ((2 * h : ℕ) : ℝ) ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
            _ = _ := by field_simp [hN.ne']
        dsimp [W', A₁, A₂] at hL1' hL2' ⊢
        linarith only [hdiv, hL1', hL2']
      -- Tip-cutting on both directions => (1 - u')^2 ≤ 4 * a_area ≤ 232 W' ≤ 2320 V
      have htip1 := one_sub_rowAvg_sq_le hh g hg0 hg1
      have htip2 := one_sub_colAvg_sq_le hh g hg0 hg1
      have hu'_sq : (1 - u') ^ 2 ≤ 4 * a_area := by
        set u₁ := (∑ s ∈ range (2 * h), rowMean h g s) / ((2 * h : ℕ) : ℝ)
        set u₂ := (∑ s ∈ range (2 * h), colMean h g s) / ((2 * h : ℕ) : ℝ)
        have hmid : 1 - u' = ((1 - u₁) + (1 - u₂)) / 2 := by rw [hu'_eq]; ring
        rw [hmid]
        nlinarith only [htip1, htip2, sq_nonneg ((1 - u₁) - (1 - u₂))]
      have hm_sq : (1 - m) ^ 2 ≤ 4648 * V := by
        have hsplit : (1 - m) ^ 2 ≤ 2 * (1 - u') ^ 2 + 2 * (u' - m) ^ 2 := by
          nlinarith only [sq_nonneg ((1 - u') - (u' - m))]
        have hV2 : V ^ 2 ≤ V := by nlinarith only [hV_ge, hV_le]
        have hu'm_sq : (u' - m) ^ 2 ≤ 4 * V ^ 2 := by
          have hnn : 0 ≤ u' - m := sub_nonneg.mpr (min_le_right u u')
          nlinarith only [hnn, hu'_sub_m]
        nlinarith only [hsplit, hu'_sq, ha_le, hW'_le, hu'm_sq, hV2]
      exact (min_le_right _ _).trans hm_sq
  refine ⟨hmain, ?_⟩
  have hprod : m * (1 - m) ^ 2 ≤ min m ((1 - m) ^ 2) := by
    have hsq1 : (1 - m) ^ 2 ≤ 1 := by nlinarith only [hm0, hm1]
    refine le_min ?_ ?_
    · nlinarith only [hm0, hsq1]
    · nlinarith only [hm1, sq_nonneg (1 - m)]
  dsimp [V] at hmain
  linarith only [hprod, hmain, hV_ge]

end DiscreteTriangle
end GoldbachCircleToolkit.TwoDirTriangleSampling
