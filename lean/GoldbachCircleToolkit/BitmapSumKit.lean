import Mathlib

/-!
# Weighted sums over a bitmap

Bit zero is the least significant bit. Each call reads a window of
power-of-two width. Splitting the word gives a balanced addition tree
and lets a zero subword skip all of its descendants.
-/

namespace GoldbachCircleToolkit.BitmapSumKit
open Finset

/-- Indices selected by the low `width` bits of `word`. -/
def selected (word width : ℕ) : Finset ℕ :=
  (range width).filter fun i => word.testBit i = true

/-- Sum the weights at the selected positions, starting the weights at `offset`.
The window has width `2 ^ depth`. Higher bits have no effect. -/
def weighted {A : Type*} [AddCommMonoid A] (f : ℕ → A) : ℕ → ℕ → ℕ → A
  | 0, word, offset => if word.testBit 0 then f offset else 0
  | d + 1, word, offset =>
    if word = 0 then 0 else
      weighted f d (word % 2 ^ (2 ^ d)) offset +
      weighted f d (word >>> (2 ^ d)) (offset + 2 ^ d)

/-- Relate the balanced computation to an ordinary finite sum. -/
theorem weighted_eq_sum {A : Type*} [AddCommMonoid A] (f : ℕ → A)
    (depth word offset : ℕ) :
    weighted f depth word offset =
      ∑ i ∈ selected word (2 ^ depth), f (offset + i) := by
  unfold selected
  rw [sum_filter]
  induction depth generalizing word offset with
  | zero => simp [weighted]
  | succ d ih =>
    rw [weighted]
    split
    · subst word
      simp
    · rw [ih, ih, pow_succ, mul_two, sum_range_add]
      congr 1
      · apply sum_congr rfl
        intro i hi
        simp only [Nat.testBit_mod_two_pow, decide_eq_true (mem_range.mp hi), Bool.true_and]
      · simp only [Nat.testBit_shiftRight, Nat.add_assoc]

/-- Population count in a window of width `2 ^ depth`. -/
def count (depth word : ℕ) : ℕ := weighted (fun _ => 1) depth word 0

/-- The count is the cardinality of the selected indices. -/
theorem count_eq_card (depth word : ℕ) :
    count depth word = (selected word (2 ^ depth)).card := by
  rw [count, weighted_eq_sum]
  simp

/-- Count the common indices of two bitmaps with one bitwise intersection. -/
theorem count_and_eq_card (depth u v : ℕ) :
    count depth (u &&& v) =
      (selected u (2 ^ depth) ∩ selected v (2 ^ depth)).card := by
  rw [count_eq_card]
  congr 1
  ext i
  simp only [selected, mem_inter, mem_filter, Nat.testBit_and, Bool.and_eq_true]
  tauto

end GoldbachCircleToolkit.BitmapSumKit
