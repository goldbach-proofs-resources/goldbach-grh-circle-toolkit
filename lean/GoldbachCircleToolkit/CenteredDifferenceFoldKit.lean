/-
Copyright (c) 2026 Goldbach community contributors. Released under Apache 2.0 as described in LICENSE.

Centered-difference folds on real lists.

For a list `xs` of real shifts, the operator `centeredStep x F t = F (t + x) - F (t - x)`
is a centered finite difference. Iterating it over a list defines `foldStep xs F`,
and evaluating the fold on the one-sided hinge `hinge t = (max t 0)^2` at `0` defines
`bRaw xs`.

The main results are:
* `bRaw_even_zero`: on any list of even length at least `4`, `bRaw xs = 0`;
* `bRaw_two`: for arbitrary reals, `bRaw [x1, x2] = 4 * x1 * x2`;
* `bRaw_three_le_half`, `bRaw_three_gt_half`: the two explicit shapes of the
  three-variable fold.

These identities are elementary and independent of any arithmetic normalization.
-/
import Mathlib

open scoped BigOperators

namespace GoldbachCircleToolkit.CenteredDifferenceFold
noncomputable section

/-- Centered difference with centeredStep `x`. -/
def centeredStep (x : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ := F (t + x) - F (t - x)

/-- One-sided hinge `t ↦ (max t 0)^2`. -/
def hinge (t : ℝ) : ℝ := (max t 0) ^ 2

/-- Pure quadratic `t ↦ t^2`. -/
def pureSq (t : ℝ) : ℝ := t ^ 2

/-- Signed square `t ↦ t * |t|`. -/
def signedSq (t : ℝ) : ℝ := t * |t|

/-- Iterated centered difference over a list of shifts. -/
def foldStep (xs : List ℝ) (F : ℝ → ℝ) : ℝ → ℝ := xs.foldr centeredStep F

/-- The centered-difference fold of the one-sided hinge evaluated at `0`. -/
def bRaw (xs : List ℝ) : ℝ := foldStep xs hinge 0

/-- The two-sided hinge decomposition `hinge a + hinge (-a) = a^2`. -/
theorem hinge_add_neg (a : ℝ) : hinge a + hinge (-a) = a ^ 2 := by
  unfold hinge
  rcases le_total a 0 with ha | ha
  · have h1 : max a 0 = 0 := max_eq_right ha
    have h2 : max (-a) 0 = -a := max_eq_left (by linarith)
    rw [h1, h2]; ring
  · have h1 : max a 0 = a := max_eq_left ha
    have h2 : max (-a) 0 = 0 := max_eq_right (by linarith)
    rw [h1, h2]; ring

/-- For any two shifts, the fold of the hinge is `4 * x1 * x2`. -/
theorem bRaw_two (x1 x2 : ℝ) : bRaw [x1, x2] = 4 * x1 * x2 := by
  unfold bRaw foldStep centeredStep hinge
  simp only [List.foldr_cons, List.foldr_nil]
  have e1 : 0 + x1 + x2 = x1 + x2 := by ring
  have e2 : 0 + x1 - x2 = x1 - x2 := by ring
  have e3 : 0 - x1 + x2 = -(x1 - x2) := by ring
  have e4 : 0 - x1 - x2 = -(x1 + x2) := by ring
  rw [e1, e2, e3, e4]
  have hsum := hinge_add_neg (x1 + x2)
  have hdiff := hinge_add_neg (x1 - x2)
  unfold hinge at hsum hdiff
  nlinarith [hsum, hdiff]

/-- Unit shift gives value one. -/
theorem bRaw_one : bRaw [1] = 1 := by
  unfold bRaw foldStep centeredStep hinge
  norm_num [max_eq_left, max_eq_right]

/-- Decomposition of the one-sided hinge into even and odd parts. -/
theorem hinge_eq_pureSq_add_signedSq (t : ℝ) : hinge t = (pureSq t + signedSq t) / 2 := by
  unfold hinge pureSq signedSq
  rcases le_total t 0 with ht | ht
  · have hmax : max t 0 = 0 := max_eq_right ht
    have habs : |t| = -t := abs_of_nonpos ht
    rw [hmax, habs]; ring
  · have hmax : max t 0 = t := max_eq_left ht
    have habs : |t| = t := abs_of_nonneg ht
    rw [hmax, habs]; ring

/-- The centered centeredStep commutes with averaging. -/
theorem centeredStep_div2 (x : ℝ) (F G : ℝ → ℝ) :
    centeredStep x (fun t => (F t + G t) / 2) = fun t => (centeredStep x F t + centeredStep x G t) / 2 := by
  funext t; unfold centeredStep; ring

/-- The fold of the one-sided hinge is the average of the folds of `pureSq` and `signedSq`. -/
theorem foldStep_hinge_eq (xs : List ℝ) :
    foldStep xs hinge = fun t => (foldStep xs pureSq t + foldStep xs signedSq t) / 2 := by
  induction xs with
  | nil =>
      funext t
      exact hinge_eq_pureSq_add_signedSq t
  | cons x rest ih =>
      simp only [foldStep, List.foldr_cons]
      rw [show List.foldr centeredStep hinge rest = foldStep rest hinge from rfl, ih]
      exact centeredStep_div2 x (foldStep rest pureSq) (foldStep rest signedSq)

/-- Half-decomposition of `bRaw`. -/
theorem bRaw_eq_half (xs : List ℝ) :
    bRaw xs = (foldStep xs pureSq 0 + foldStep xs signedSq 0) / 2 := by
  unfold bRaw
  rw [foldStep_hinge_eq xs]

/-- On the pure quadratic the centeredStep is linear. -/
theorem centeredStep_pureSq (x : ℝ) : centeredStep x pureSq = fun t => 4 * x * t := by
  funext t; unfold centeredStep pureSq; ring

/-- Three or more centered differences kill the pure quadratic. -/
theorem foldStep_pureSq_zero (xs : List ℝ) (h : 3 ≤ xs.length) :
    foldStep xs pureSq = fun _ => 0 := by
  induction xs with
  | nil => simp at h
  | cons x rest ih =>
      by_cases hrest : 3 ≤ rest.length
      · have h0 : foldStep rest pureSq = fun _ => 0 := ih hrest
        rw [show foldStep (x :: rest) pureSq = centeredStep x (foldStep rest pureSq) from rfl, h0]
        funext t; unfold centeredStep; ring
      · have hge2 : 2 ≤ rest.length := by simpa using h
        have hlt3 : rest.length < 3 := Nat.lt_of_not_le hrest
        have hlen : rest.length = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt3) hge2
        obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen
        simp only [foldStep, List.foldr_cons, List.foldr_nil]
        rw [centeredStep_pureSq b]
        have hstep : centeredStep a (fun t => 4 * b * t) = fun _ => 8 * a * b := by
          funext t; unfold centeredStep; ring
        rw [hstep]
        funext t; unfold centeredStep; ring

/-- `signedSq` is odd. -/
theorem odd_signedSq : Function.Odd signedSq := by
  intro t
  unfold signedSq
  rw [abs_neg]
  ring

/-- A centered step turns odd into even. -/
theorem centeredStep_odd_even {F : ℝ → ℝ} (h : Function.Odd F) (x : ℝ) :
    Function.Even (centeredStep x F) := by
  intro t
  unfold centeredStep
  rw [show -t + x = -(t - x) by ring, show -t - x = -(t + x) by ring]
  rw [h (t - x), h (t + x)]
  ring

/-- A centered step turns even into odd. -/
theorem centeredStep_even_odd {F : ℝ → ℝ} (h : Function.Even F) (x : ℝ) :
    Function.Odd (centeredStep x F) := by
  intro t
  unfold centeredStep
  rw [show -t + x = -(t - x) by ring, show -t - x = -(t + x) by ring]
  rw [h (t - x), h (t + x)]
  ring

/-- Parity of the iterated fold of `signedSq`. -/
theorem foldStep_signedSq_parity_aux (xs : List ℝ) :
    (xs.length % 2 = 0 → Function.Odd (foldStep xs signedSq)) ∧
    (xs.length % 2 = 1 → Function.Even (foldStep xs signedSq)) := by
  induction xs with
  | nil =>
      constructor
      · intro _
        simpa [foldStep] using odd_signedSq
      · intro h
        simp at h
  | cons x rest ih =>
      constructor
      · intro h
        have hr : rest.length % 2 = 1 := by simp at h; omega
        have hev : Function.Even (foldStep rest signedSq) := ih.2 hr
        simpa [foldStep] using centeredStep_even_odd hev x
      · intro h
        have hr : rest.length % 2 = 0 := by simp at h; omega
        have hodd : Function.Odd (foldStep rest signedSq) := ih.1 hr
        simpa [foldStep] using centeredStep_odd_even hodd x

/-- An even-length fold of `signedSq` vanishes at `0`. -/
theorem foldStep_signedSq_zero (xs : List ℝ) (h : xs.length % 2 = 0) :
    foldStep xs signedSq 0 = 0 :=
  Function.Odd.map_zero ((foldStep_signedSq_parity_aux xs).1 h)

/-- On an even number of at least four shifts, `bRaw` vanishes identically. -/
theorem bRaw_even_zero (xs : List ℝ) (h4 : 4 ≤ xs.length) (heven : xs.length % 2 = 0) :
    bRaw xs = 0 := by
  rw [bRaw_eq_half]
  have hP : foldStep xs pureSq = fun _ => 0 := foldStep_pureSq_zero xs (by omega)
  have hA : foldStep xs signedSq 0 = 0 := foldStep_signedSq_zero xs heven
  rw [hP, hA]
  simp


/-- Full expansion of the three-variable fold. -/
theorem bRaw_three_expand (x1 x2 x3 : ℝ) :
    bRaw [x1, x2, x3] =
      hinge (x1 + x2 + x3) - hinge (x1 + x2 - x3) - hinge (x1 - x2 + x3)
      + hinge (x1 - x2 - x3) - hinge (-x1 + x2 + x3) + hinge (-x1 + x2 - x3)
      + hinge (-x1 - x2 + x3) - hinge (-x1 - x2 - x3) := by
  unfold bRaw foldStep centeredStep
  simp only [List.foldr_cons, List.foldr_nil]
  ring_nf

/-- On the simplex with the largest coordinate at most one half, the three-variable
fold is the quadratic form `2 - 4 (x1^2 + x2^2 + x3^2)`. -/
theorem bRaw_three_le_half (x1 x2 x3 : ℝ)
    (h12 : x1 ≤ x2) (h23 : x2 ≤ x3) (hsum : x1 + x2 + x3 = 1) (hx3 : x3 ≤ 1/2) :
    bRaw [x1, x2, x3] = 2 - 4*(x1^2 + x2^2 + x3^2) := by
  rw [bRaw_three_expand]
  have hA : x1 + x2 + x3 = 1 := hsum
  have hB : x1 + x2 - x3 = 1 - 2*x3 := by linarith
  have hC : x1 - x2 + x3 = 1 - 2*x2 := by linarith
  have hD : x1 - x2 - x3 = 2*x1 - 1 := by linarith
  have hE : -x1 + x2 + x3 = 1 - 2*x1 := by linarith
  have hF : -x1 + x2 - x3 = 2*x2 - 1 := by linarith
  have hG : -x1 - x2 + x3 = 2*x3 - 1 := by linarith
  have hH : -x1 - x2 - x3 = -1 := by linarith
  rw [hA, hB, hC, hD, hE, hF, hG, hH]
  have hx1 : x1 ≤ 1/2 := by linarith
  have hx2 : x2 ≤ 1/2 := by linarith
  have hx1' : (0:ℝ) ≤ 1 - 2*x1 := by linarith
  have hx2' : (0:ℝ) ≤ 1 - 2*x2 := by linarith
  have hx3' : (0:ℝ) ≤ 1 - 2*x3 := by linarith
  have hD' : 2*x1 - 1 ≤ 0 := by linarith
  have hF' : 2*x2 - 1 ≤ 0 := by linarith
  have hG' : 2*x3 - 1 ≤ 0 := by linarith
  unfold hinge
  rw [max_eq_left (show (0:ℝ) ≤ 1 by norm_num), max_eq_left hx3',
     max_eq_left hx2', max_eq_right hD', max_eq_left hx1',
     max_eq_right hF', max_eq_right hG', max_eq_right (show (-1:ℝ) ≤ 0 by norm_num)]
  nlinarith [hsum]

/-- When the largest coordinate exceeds one half, the three-variable fold equals
`8 x1 x2`. -/
theorem bRaw_three_gt_half (x1 x2 x3 : ℝ) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3)
    (hsum : x1 + x2 + x3 = 1) (hx3 : 1/2 < x3) :
    bRaw [x1, x2, x3] = 8*x1*x2 := by
  rw [bRaw_three_expand]
  have hA : x1 + x2 + x3 = 1 := hsum
  have hB : x1 + x2 - x3 = 1 - 2*x3 := by linarith
  have hC : x1 - x2 + x3 = 1 - 2*x2 := by linarith
  have hD : x1 - x2 - x3 = 2*x1 - 1 := by linarith
  have hE : -x1 + x2 + x3 = 1 - 2*x1 := by linarith
  have hF : -x1 + x2 - x3 = 2*x2 - 1 := by linarith
  have hG : -x1 - x2 + x3 = 2*x3 - 1 := by linarith
  have hH : -x1 - x2 - x3 = -1 := by linarith
  rw [hA, hB, hC, hD, hE, hF, hG, hH]
  have hx1 : x1 < 1/2 := by linarith
  have hx2 : x2 < 1/2 := by linarith
  have hx1' : (0:ℝ) ≤ 1 - 2*x1 := by linarith
  have hx2' : (0:ℝ) ≤ 1 - 2*x2 := by linarith
  have hx3n : 1 - 2*x3 < 0 := by linarith
  have hD' : 2*x1 - 1 < 0 := by linarith
  have hF' : 2*x2 - 1 < 0 := by linarith
  have hG' : (0:ℝ) < 2*x3 - 1 := by linarith
  unfold hinge
  rw [max_eq_left (show (0:ℝ) ≤ 1 by norm_num), max_eq_right (le_of_lt hx3n),
     max_eq_left hx2', max_eq_right (le_of_lt hD'), max_eq_left hx1',
     max_eq_right (le_of_lt hF'), max_eq_left (le_of_lt hG'),
     max_eq_right (show (-1:ℝ) ≤ 0 by norm_num)]
  nlinarith [hsum]

/-- For two ordered shifts on the simplex with smaller one at least one quarter,
the fold is at least one half. -/
theorem bRaw_two_ge_half (x1 x2 : ℝ) (h12 : x1 ≤ x2) (hsum : x1 + x2 = 1)
    (hx : 1/4 ≤ x1) : 1/2 ≤ bRaw [x1, x2] := by
  rw [bRaw_two]
  have hx2 : x1 ≤ 1/2 := by linarith
  nlinarith [mul_nonneg (by linarith : 0 ≤ x1 - 1/4) (by linarith : 0 ≤ 1/2 - x1)]

/-- Auxiliary quadratic bound on the ordered simplex. -/
theorem sq_sum_le_three_eighths (x1 x2 x3 : ℝ) (h1 : 1/4 ≤ x1)
    (h12 : x1 ≤ x2) (h23 : x2 ≤ x3) (hsum : x1 + x2 + x3 = 1) :
    x1^2 + x2^2 + x3^2 ≤ 3/8 := by
  nlinarith [sq_nonneg (x1 - 1/4), sq_nonneg (x2 - x1), sq_nonneg (x3 - x2),
    mul_nonneg (by linarith : 0 ≤ x1 - 1/4) (by linarith : 0 ≤ x2 - x1),
    mul_nonneg (by linarith : 0 ≤ x2 - x1) (by linarith : 0 ≤ x3 - x2),
    mul_nonneg (by linarith : 0 ≤ x1 - 1/4) (by linarith : 0 ≤ x3 - x2)]

/-- For three ordered shifts summing to one with smallest at least one quarter,
the fold is at least one half. -/
theorem bRaw_three_ge_half (x1 x2 x3 : ℝ) (h12 : x1 ≤ x2) (h23 : x2 ≤ x3)
    (hsum : x1 + x2 + x3 = 1) (hx : 1/4 ≤ x1) : 1/2 ≤ bRaw [x1, x2, x3] := by
  have hx3 : x3 ≤ 1/2 := by linarith
  have hb := bRaw_three_le_half x1 x2 x3 h12 h23 hsum hx3
  have hs := sq_sum_le_three_eighths x1 x2 x3 hx h12 h23 hsum
  rw [hb]; nlinarith

end
end GoldbachCircleToolkit.CenteredDifferenceFold
