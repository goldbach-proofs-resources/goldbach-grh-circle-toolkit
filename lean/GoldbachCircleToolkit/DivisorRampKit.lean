/-
Copyright (c) 2026 SpCoGov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

A finite-difference kernel for truncated divisor sums.
Steps can repeat and the reflection law does not require positive steps.
For the logarithms of the distinct prime factors of a squarefree integer,
the recursion sums over divisors with the Möbius sign.
-/
import Mathlib

namespace GoldbachCircleToolkit.DivisorRamp

/-- Apply the backward differences for a list of real steps. -/
def diff {E : Type*} [Sub E] (f : ℝ → E) : List ℝ → ℝ → E
  | [], x => f x
  | t :: ts, x => diff f ts x - diff f ts (x - t)

/-- Positive part of the identity, after taking the indicated differences. -/
def kernel (ts : List ℝ) (x : ℝ) : ℝ := diff (fun y => max y 0) ts x

/-- A split into two disjoint blocks of steps, in the supplied order. -/
theorem diff_append {E : Type*} [Sub E] (f : ℝ → E) (s t : List ℝ) (x : ℝ) :
    diff f (s ++ t) x = diff (diff f t) s x := by
  induction s generalizing x with
  | nil => rfl
  | cons a s ih => simp only [List.cons_append, diff, ih]

/-- Adjacent differences commute, including differences with equal steps. -/
theorem diff_perm {E : Type*} [AddCommGroup E] (f : ℝ → E)
    {s t : List ℝ} (h : s.Perm t) (x : ℝ) : diff f s x = diff f t x := by
  induction h generalizing x with
  | nil => rfl
  | cons a h ih => simp only [diff, ih]
  | swap a b s =>
    simp only [diff]
    rw [show x - a - b = x - b - a by ring]
    abel
  | trans _ _ ih₁ ih₂ => exact (ih₁ x).trans (ih₂ x)

/-- The multiplier of a character is a product of one-step multipliers. -/
theorem diff_character {R : Type*} [CommRing R] (χ : ℝ → R)
    (hχ : ∀ x y, χ (x + y) = χ x * χ y) (s : List ℝ) (x : ℝ) :
    diff χ s x = χ x * (s.map (fun t => 1 - χ (-t))).prod := by
  induction s generalizing x with
  | nil => simp [diff]
  | cons a s ih =>
    rw [diff, ih, ih, sub_eq_add_neg x a, hχ, List.map_cons, List.prod_cons]
    ring

/-- Reflection around half the sum of the steps, including the affine term. -/
theorem kernel_reflect (s : List ℝ) (x : ℝ) :
    kernel s x - (-1 : ℝ)^s.length * kernel s (s.sum - x) = diff id s x := by
  induction s generalizing x with
  | nil =>
    simp only [kernel, diff, List.length_nil, List.sum_nil, zero_sub, pow_zero,
      one_mul, id_eq]
    rcases le_total 0 x with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  | cons a s ih =>
    have step (y : ℝ) : kernel (a :: s) y = kernel s y - kernel s (y - a) := rfl
    rw [List.length_cons, List.sum_cons, pow_succ, step, step, diff, ← ih x, ← ih (x-a),
      show a + s.sum - x - a = s.sum - x by ring,
      show a + s.sum - x = s.sum - (x-a) by ring]
    ring

/-- Two or more steps kill every linear remainder in the reflection formula. -/
theorem kernel_parity (s : List ℝ) (hs : 2 ≤ s.length) (x : ℝ) :
    kernel s x = (-1 : ℝ)^s.length * kernel s (s.sum - x) := by
  apply sub_eq_zero.mp
  rw [kernel_reflect]
  suffices h : ∀ (t : List ℝ), 2 ≤ t.length → ∀ y, diff (id : ℝ → ℝ) t y = 0 from
    h s hs x
  intro t
  induction t with
  | nil => simp
  | cons a t ih =>
    intro ht y
    by_cases h : 2 ≤ t.length
    · rw [diff, ih h, ih h, sub_zero]
    · cases t with
      | nil => simp at ht
      | cons b t =>
        have he : t = [] := List.length_eq_zero_iff.mp (by
          rw [List.length_cons] at h
          omega)
        subst t
        simp only [diff, id_eq]
        ring

/-- The central value vanishes for any odd number of at least three steps. -/
theorem kernel_odd_midpoint (s : List ℝ) (hs : 2 ≤ s.length) (ho : Odd s.length) :
    kernel s (s.sum / 2) = 0 := by
  have h := kernel_parity s hs (s.sum / 2)
  rw [ho.neg_one_pow, show s.sum - s.sum / 2 = s.sum / 2 by ring] at h
  linarith

/-- The kernel vanishes to the left of the first knot. -/
theorem kernel_nonpos (s : List ℝ) (hs : ∀ a ∈ s, 0 ≤ a)
    {x : ℝ} (hx : x ≤ 0) : kernel s x = 0 := by
  induction s generalizing x with
  | nil => exact max_eq_right hx
  | cons a s ih =>
    have ha := hs a List.mem_cons_self
    have ht : ∀ b ∈ s, 0 ≤ b := fun b hb => hs b (List.mem_cons_of_mem _ hb)
    change kernel s x - kernel s (x-a) = 0
    rw [ih ht hx, ih ht (by linarith : x-a ≤ 0), sub_zero]

/-- Two nonnegative steps suffice for compact support if all other steps
are nonnegative as well. Both endpoints are included in the zero set. -/
theorem kernel_outside (s : List ℝ) (hs : 2 ≤ s.length) (h : ∀ a ∈ s, 0 ≤ a)
    {x : ℝ} (hx : x ≤ 0 ∨ s.sum ≤ x) : kernel s x = 0 := by
  rcases hx with hl | hr
  · exact kernel_nonpos s h hl
  · rw [kernel_parity s hs, kernel_nonpos s h (sub_nonpos.mpr hr), mul_zero]

/-- A step at least as long as all the others together makes the central
value zero if at least two steps remain. -/
theorem kernel_dominant (a : ℝ) (s : List ℝ) (hs : 2 ≤ s.length)
    (h : ∀ t ∈ s, 0 ≤ t) (ha : s.sum ≤ a) :
    kernel (a :: s) ((a :: s).sum / 2) = 0 := by
  rw [List.sum_cons]
  change kernel s ((a+s.sum)/2) - kernel s ((a+s.sum)/2-a) = 0
  rw [kernel_outside s hs h (Or.inr (by linarith : s.sum ≤ (a+s.sum)/2)),
    kernel_nonpos s h (by linarith : (a+s.sum)/2-a ≤ 0), sub_zero]

/-- Central value of a pair of nonnegative steps. -/
theorem kernel_pair {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    kernel [a,b] ((a+b)/2) = a := by
  simp only [kernel, diff]
  rw [max_eq_left (by linarith : 0 ≤ (a+b)/2),
    max_eq_right (by linarith : (a+b)/2-b ≤ 0),
    max_eq_left (by linarith : 0 ≤ (a+b)/2-a),
    max_eq_right (by linarith : (a+b)/2-a-b ≤ 0)]
  ring

end GoldbachCircleToolkit.DivisorRamp
