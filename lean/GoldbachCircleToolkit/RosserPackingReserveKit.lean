/-
Copyright (c) 2026 ftxj. Released under Apache-2.0.

Parity-dependent capacity bounds for Asaiuta's RosserPackingKit.
The cutoff k separates the early positions, controlled by the item bound,
from later positions, controlled by monotonicity and the last checked item.
The imported partition preserves the objects and their multiplicities.
-/
import GoldbachCircleToolkit.RosserPackingKit

namespace GoldbachCircleToolkit.RosserPacking

variable {α : Type*} {w : α → ℝ} {xs ys : List α} {first : Bool}
variable {r B L a b c : ℝ} {k n : ℕ} {s : ℝ}

/-- The n items already processed have total weight s. An unchecked item
after a nonempty initial segment inherits a quadratic bound from its predecessor. -/
private theorem cubic_after_items
    (hk : 2 ≤ k) (hr : 0 ≤ r) (hB : ((k : ℝ) + 1) * B ≤ L)
    (hL : ((k : ℝ) + 3) * r ≤ ((k : ℝ) + 2) * L)
    (h : Alternating w first (r - s) xs)
    (hw : ∀ x ∈ xs, 0 ≤ w x ∧ w x ≤ B)
    (hpar : first = true ↔ (n + k) % 2 = 1)
    (hsmall : s ≤ n * B)
    (hlarge : ∀ x ∈ xs, (n : ℝ) * w x ≤ s)
    (hprev : first = false → 0 < n → ∀ x ∈ xs, s + 2 * w x ≤ r) :
    Cubic w (L - s) xs := by
  have hpos : 0 < (k : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hrL : r ≤ L := le_of_mul_le_mul_left (by linarith only [hr, hL]) hpos
  induction xs generalizing first n s with
  | nil => trivial
  | cons x xs ih =>
    rw [Alternating] at h
    obtain ⟨checked, desc, rest⟩ := h
    obtain ⟨hx, hxB⟩ := hw x (by simp)
    rw [Cubic]
    constructor
    · by_cases hf : first = true
      · linarith only [checked hf, hrL]
      by_cases early : n + 2 ≤ k
      · have he : (n : ℝ) + 2 ≤ k := by exact_mod_cast early
        have heB := mul_le_mul_of_nonneg_right he (hx.trans hxB)
        linarith only [heB, hsmall, hxB, hB]
      have hp := mt hpar.mpr hf
      have hkn : k ≤ n := by omega
      have hl : (k : ℝ) ≤ n := by exact_mod_cast hkn
      have hxs := (mul_le_mul_of_nonneg_right hl hx).trans (hlarge x (by simp))
      have htwo := hprev (by simpa using hf) (by omega) x (by simp)
      have hscaled := mul_le_mul_of_nonneg_left htwo hpos.le
      exact le_of_mul_le_mul_left (by linarith only [hscaled, htwo, hxs, hL]) hpos
    · rw [sub_sub] at rest ⊢
      refine ih (n := n + 1) rest (fun y hy => hw y (by simp [hy])) ?_ ?_ ?_ ?_
      · cases first <;> simp at hpar ⊢ <;> omega
      · rw [Nat.cast_succ, add_mul, one_mul]
        exact add_le_add hsmall hxB
      · intro y hy
        rw [Nat.cast_succ, add_mul, one_mul]
        exact add_le_add (hlarge y (by simp [hy])) (desc y hy)
      · intro hf _ y hy
        have hf' : first = true := by simpa using hf
        linarith only [checked hf', desc y hy]

/-- Choose k of the checked parity, counting positions from one. Unchecked
positions have at most k-2 predecessors or at least k. In the latter case
the current weight is at most r/(k+2), so a full item of reserve is unnecessary. -/
theorem cubic_of_parity_reserve (h : Alternating w first r xs) (hr : 0 ≤ r)
    (hw : ∀ x ∈ xs, 0 ≤ w x ∧ w x ≤ B)
    (hk : 2 ≤ k) (hfirst : first = decide (k % 2 = 1))
    (hB : ((k : ℝ) + 1) * B ≤ L)
    (hL : ((k : ℝ) + 3) * r ≤ ((k : ℝ) + 2) * L) : Cubic w L xs := by
  have hs := cubic_after_items (s := 0) (n := 0) (first := first) (w := w)
    (xs := xs) hk hr hB hL (by simpa using h) hw
    (by simp [hfirst]) (by simp) (by simp) (by simp)
  simpa using hs

/-- Even positions checked, with k = 4. -/
theorem cubic_of_even_reserve (h : Alternating w false r xs) (hr : 0 ≤ r)
    (hw : ∀ x ∈ xs, 0 ≤ w x ∧ w x ≤ B) (hB : 5 * B ≤ L)
    (hL : 7 * r ≤ 6 * L) : Cubic w L xs := by
  apply cubic_of_parity_reserve h hr hw (k := 4) (by decide) rfl
  · norm_num
    exact hB
  · norm_num
    exact hL

/-- Odd positions checked, with k = 5. -/
theorem cubic_of_odd_reserve (h : Alternating w true r xs) (hr : 0 ≤ r)
    (hw : ∀ x ∈ xs, 0 ≤ w x ∧ w x ≤ B) (hB : 6 * B ≤ L)
    (hL : 8 * r ≤ 7 * L) : Cubic w L xs := by
  apply cubic_of_parity_reserve h hr hw (k := 5) (by decide) rfl
  · norm_num
    exact hB
  · norm_num
    exact hL

/-- Bounding the total weight requires only a linear bound on an unchecked
first item. The remaining list begins with a checked item. -/
theorem alternating_weight_le (h : Alternating w first r xs) (hr : 0 ≤ r)
    (hw : ∀ x ∈ xs, 0 ≤ w x ∧ w x ≤ B)
    (hfirst : first = false → B ≤ r) : (xs.map w).sum ≤ r := by
  cases first with
  | true => exact (cubic_of_alternating h hr hw (by simp)).2
  | false =>
    cases xs with
    | nil => simpa using hr
    | cons x xs =>
      rw [Alternating] at h
      have hx := (hw x (by simp)).2.trans (hfirst rfl)
      have hs := (cubic_of_alternating h.2.2 (sub_nonneg.mpr hx)
        (s := B) (fun y hy => hw y (by simp [hy])) (by simp)).2
      rw [List.map_cons, List.sum_cons]
      linarith only [hs]

/-- An even-position certificate leaves L-r available for a separately tested tail. -/
theorem partition_even_reserve_tail (h : Alternating w false r xs) (hr : 0 ≤ r)
    (hw : ∀ x ∈ xs, 0 ≤ w x ∧ w x ≤ B) (hBr : B ≤ r)
    (hB : 5 * B ≤ L) (hL : 7 * r ≤ 6 * L) (hy : Cubic w (L - r) ys)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : L ≤ a + b + c) :
    Partition w (xs ++ ys) a b c := by
  have hs := alternating_weight_le h hr hw (fun _ => hBr)
  apply partition_three _ ha hb hc ht
  exact cubic_append_iff.mpr ⟨cubic_of_even_reserve h hr hw hB hL,
    hy.mono (sub_le_sub_left hs L)⟩

/-- An odd-position certificate needs no extra first-item hypothesis. -/
theorem partition_odd_reserve_tail (h : Alternating w true r xs) (hr : 0 ≤ r)
    (hw : ∀ x ∈ xs, 0 ≤ w x ∧ w x ≤ B)
    (hB : 6 * B ≤ L) (hL : 8 * r ≤ 7 * L) (hy : Cubic w (L - r) ys)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : L ≤ a + b + c) :
    Partition w (xs ++ ys) a b c := by
  have hs := alternating_weight_le h hr hw (by simp)
  apply partition_three _ ha hb hc ht
  exact cubic_append_iff.mpr ⟨cubic_of_odd_reserve h hr hw hB hL,
    hy.mono (sub_le_sub_left hs L)⟩

end GoldbachCircleToolkit.RosserPacking
