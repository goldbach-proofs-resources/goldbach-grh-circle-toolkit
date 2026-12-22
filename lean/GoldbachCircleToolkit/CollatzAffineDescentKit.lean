/-
Copyright (c) 2026 StudyingFather. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Affine iteration of the compressed Collatz map on dyadic progressions.
The affine viewpoint follows Polson and Sokolov (CollatzProved.lean).
This development derives iterate_dyadic and first_descent_iff directly
from the parity of the step, with no external proof dependencies.
-/
import Mathlib.Logic.Function.Iterate

namespace GoldbachCircleToolkit.CollatzAffine

/-- The odd branch includes its first halving. -/
def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd inputs among the first k steps from r. -/
def oddCount (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => oddCount r k + if step^[k] r % 2 = 0 then 0 else 1

/-- First strict descent below the initial value. Equality earlier is allowed. -/
def FirstDescent (n k : ℕ) : Prop :=
  step^[k] n < n ∧ ∀ i < k, n ≤ step^[i] n

/-- A shift by twice q leaves the branch unchanged. -/
theorem step_add_two_mul (a q : ℕ) :
    step (a + 2 * q) = step a + if a % 2 = 0 then q else 3 * q := by
  unfold step
  split <;> split <;> omega

/-- After k steps, the slope on a progression of stride 2^k is a power of three. -/
theorem iterate_dyadic (r k q : ℕ) :
    step^[k] (r + 2 ^ k * q) = step^[k] r + 3 ^ oddCount r k * q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.pow_succ, Nat.mul_assoc, ih,
      Nat.mul_left_comm (3 ^ _) 2, step_add_two_mul, Function.iterate_succ_apply', oddCount]
    split
    · rfl
    · rw [Nat.pow_succ, Nat.mul_comm _ 3, Nat.mul_assoc]

/-- Each earlier step retains the unspent power of two in the slope. -/
theorem iterate_dyadic_of_le (r q : ℕ) {i k : ℕ} (h : i ≤ k) :
    step^[i] (r + 2 ^ k * q) =
      step^[i] r + (3 ^ oddCount r i * 2 ^ (k - i)) * q := by
  have e : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le h]
  rw [e, Nat.mul_assoc, iterate_dyadic, Nat.mul_assoc]

/-- Comparison on the whole progression detects the constant and the slope.
For the slope it suffices to test just beyond the right-hand constant. -/
theorem affine_le_iff (a b c d : ℕ) :
    (∀ q : ℕ, a + b * q ≤ c + d * q) ↔ a ≤ c ∧ b ≤ d := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, ?_⟩
    by_contra hbd
    have hmul := Nat.mul_le_mul_right (c + 1) (Nat.lt_of_not_ge hbd)
    rw [Nat.succ_mul] at hmul
    have := h (c + 1)
    omega
  · rintro ⟨hac, hbd⟩ q
    exact Nat.add_le_add hac (Nat.mul_le_mul_right q hbd)

/-- Strict comparison needs a strict gap only at q = 0. -/
theorem affine_lt_iff (a b c d : ℕ) :
    (∀ q : ℕ, a + b * q < c + d * q) ↔ a < c ∧ b ≤ d := by
  simp only [Nat.lt_iff_add_one_le, Nat.add_right_comm a _ 1, affine_le_iff]

/-- The test at step i is independent of how many extra powers of two
occur in the initial stride. -/
theorem no_drop_iff (r : ℕ) {i k : ℕ} (h : i ≤ k) :
    (∀ q, r + 2 ^ k * q ≤ step^[i] (r + 2 ^ k * q)) ↔
      r ≤ step^[i] r ∧ 2 ^ i ≤ 3 ^ oddCount r i := by
  simp only [iterate_dyadic_of_le r _ h, affine_le_iff]
  have e : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le h]
  rw [e]
  exact and_congr_right fun _ =>
    ⟨fun hmul => Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide)),
     Nat.mul_le_mul_right _⟩

/-- A finite criterion for a common first descent time on an entire progression.
The right side can be checked by kernel reduction for concrete r and k. -/
theorem first_descent_iff (r k : ℕ) :
    (∀ q, FirstDescent (r + 2 ^ k * q) k) ↔
      (step^[k] r < r ∧ 3 ^ oddCount r k ≤ 2 ^ k) ∧
      ∀ i : Fin k, r ≤ step^[i.val] r ∧ 2 ^ i.val ≤ 3 ^ oddCount r i.val := by
  have last : (∀ q, step^[k] (r + 2 ^ k * q) < r + 2 ^ k * q) ↔
      step^[k] r < r ∧ 3 ^ oddCount r k ≤ 2 ^ k := by
    simp only [iterate_dyadic, affine_lt_iff]
  constructor
  · intro h
    exact ⟨last.mp fun q => (h q).1, fun i =>
      (no_drop_iff r (Nat.le_of_lt i.isLt)).mp fun q => (h q).2 i.val i.isLt⟩
  · rintro ⟨hend, hearly⟩ q
    exact ⟨last.mpr hend q, fun i hi =>
      (no_drop_iff r (Nat.le_of_lt hi)).mpr (hearly ⟨i, hi⟩) q⟩

end GoldbachCircleToolkit.CollatzAffine
