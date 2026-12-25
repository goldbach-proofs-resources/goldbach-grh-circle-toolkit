/-
Copyright (c) 2026 TsumiKazu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Norm-Euclidean division in `Zsqrtd (-2)`

For `z = a + b√-2` and `w = c + e√-2` with `w ≠ 0`, choose nearest integers
`m, n` to `(a c + 2 b e) / N(w)` and `(b c - a e) / N(w)` respectively, where
`N(w) = c² + 2 e²`.  Then `r = z - q w`, `q = m + n√-2`, satisfies
`N(r) < N(w)`: equivalently `4 N(r) N(w) ≤ 3 N(w)²`.

This establishes a norm-decreasing remainder for the quadratic integer ring
`Z[√-2]`, with the division witness returned explicitly.  It does not register
a typeclass instance; `norm_mk` and `div_remainder` are the reusable interfaces.

The implementation is the standalone artifact previously checked against
Lean 4.36.0 and the Mathlib pin used by this toolkit.
-/

namespace GoldbachCircleToolkit
namespace ZsqrtdNegTwoEuclidean

private lemma exists_int_close (a : ℤ) (N : ℕ) (hN : 0 < N) :
    ∃ m : ℤ, 2 * |a - m * (N : ℤ)| ≤ (N : ℤ) := by
  set m0 : ℤ := a / (N : ℤ) with hm0
  set s : ℤ := a % (N : ℤ) with hs
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hkey := Int.mul_ediv_add_emod a (N : ℤ)
  rw [← hm0, ← hs] at hkey
  have hdecomp : a = m0 * (N : ℤ) + s := by rw [mul_comm]; exact hkey.symm
  have hs0 : 0 ≤ s := Int.emod_nonneg a (ne_of_gt hNpos)
  have hsN : s < (N : ℤ) := Int.emod_lt_of_pos a hNpos
  by_cases h : 2 * s ≤ (N : ℤ)
  · refine ⟨m0, ?_⟩
    have h1 : a - m0 * (N : ℤ) = s := by linarith [hdecomp]
    rw [h1, abs_of_nonneg hs0]
    linarith
  · push Not at h
    refine ⟨m0 + 1, ?_⟩
    have h1 : a - (m0 + 1) * (N : ℤ) = s - (N : ℤ) := by linarith [hdecomp]
    rw [h1, abs_of_nonpos (by linarith)]
    linarith

/-- The norm expansion in `Zsqrtd (-2)`: `norm ⟨x, y⟩ = x² + 2y²`. -/
lemma norm_mk (x y : ℤ) : (Zsqrtd.norm (⟨x, y⟩ : Zsqrtd (-2))) = x * x + 2 * y * y := by
  rw [Zsqrtd.norm_def]
  norm_num

/-- Norm-decreasing Euclidean division: `z = q * w + r` with `|r| < |w|`. -/
theorem div_remainder (z w : Zsqrtd (-2)) (hw : w ≠ 0) :
    ∃ q r : Zsqrtd (-2), z = q * w + r ∧ r.norm.natAbs < w.norm.natAbs := by
  classical
  obtain ⟨a, b⟩ := z
  obtain ⟨c, e⟩ := w
  have hw0 : (⟨c, e⟩ : Zsqrtd (-2)) ≠ 0 := hw
  -- N = c² + 2e² > 0
  have hnormc : (⟨c, e⟩ : Zsqrtd (-2)).norm = c * c + 2 * e * e := norm_mk c e
  have hNpos : 0 < (⟨c, e⟩ : Zsqrtd (-2)).norm := by
    have hnn := Zsqrtd.norm_nonneg (d := -2) (by norm_num : (-2 : ℤ) ≤ 0) (⟨c, e⟩ : Zsqrtd (-2))
    have hne : (⟨c, e⟩ : Zsqrtd (-2)).norm ≠ 0 := by
      intro h
      exact hw0 ((Zsqrtd.norm_eq_zero_iff (by norm_num : (-2 : ℤ) < 0)
        (⟨c, e⟩ : Zsqrtd (-2))).mp h)
    omega
  set N : ℕ := (⟨c, e⟩ : Zsqrtd (-2)).norm.natAbs with hN
  have hNpos' : 0 < N := by
    rw [hN]
    have := Zsqrtd.norm_nonneg (d := -2) (by norm_num : (-2 : ℤ) ≤ 0) (⟨c, e⟩ : Zsqrtd (-2))
    omega
  have hNcast : (N : ℤ) = (⟨c, e⟩ : Zsqrtd (-2)).norm := by
    rw [hN]
    exact Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (d := -2) (by norm_num) _)
  -- 取整
  obtain ⟨m, hm⟩ := exists_int_close (a * c + 2 * b * e) N hNpos'
  obtain ⟨n, hn⟩ := exists_int_close (b * c - a * e) N hNpos'
  refine ⟨⟨m, n⟩, ⟨a, b⟩ - ⟨m, n⟩ * ⟨c, e⟩, ?_, ?_⟩
  · abel
  · -- 范数比较
    set r : Zsqrtd (-2) := ⟨a, b⟩ - ⟨m, n⟩ * ⟨c, e⟩ with hr
    -- r * star w = (a*c + 2*b*e - m*N) + (b*c - a*e - n*N)√-2
    have hcoef : r * star (⟨c, e⟩ : Zsqrtd (-2))
        = (⟨a * c + 2 * b * e - m * (N : ℤ), b * c - a * e - n * (N : ℤ)⟩ : Zsqrtd (-2)) := by
      ext <;>
        simp [hr, Zsqrtd.re_mul, Zsqrtd.im_mul,
              Zsqrtd.re_sub, Zsqrtd.im_sub, hNcast, hnormc] <;> ring_nf
    have hnorm_star : (star (⟨c, e⟩ : Zsqrtd (-2))).norm = (⟨c, e⟩ : Zsqrtd (-2)).norm := by
      rw [Zsqrtd.norm_def, Zsqrtd.norm_def, Zsqrtd.re_star, Zsqrtd.im_star]
      norm_num
    have hprod : (a * c + 2 * b * e - m * (N : ℤ)) ^ 2
        + 2 * (b * c - a * e - n * (N : ℤ)) ^ 2
        = r.norm * (⟨c, e⟩ : Zsqrtd (-2)).norm := by
      have h1 : (r * star (⟨c, e⟩ : Zsqrtd (-2))).norm
          = r.norm * (⟨c, e⟩ : Zsqrtd (-2)).norm := by
        rw [Zsqrtd.norm_mul, hnorm_star]
      rw [← h1, hcoef, norm_mk]
      ring
    -- 由 2|x| ≤ N 得 4x² ≤ N²
    have hx1 : 4 * (a * c + 2 * b * e - m * (N : ℤ)) ^ 2 ≤ (N : ℤ) ^ 2 := by
      have hsq : |a * c + 2 * b * e - m * (N : ℤ)| ^ 2
          = (a * c + 2 * b * e - m * (N : ℤ)) ^ 2 := sq_abs _
      have hnn : (0 : ℤ) ≤ |a * c + 2 * b * e - m * (N : ℤ)| := abs_nonneg _
      nlinarith [hm, hsq, hnn]
    have hy1 : 4 * (b * c - a * e - n * (N : ℤ)) ^ 2 ≤ (N : ℤ) ^ 2 := by
      have hsq : |b * c - a * e - n * (N : ℤ)| ^ 2
          = (b * c - a * e - n * (N : ℤ)) ^ 2 := sq_abs _
      have hnn : (0 : ℤ) ≤ |b * c - a * e - n * (N : ℤ)| := abs_nonneg _
      nlinarith [hn, hsq, hnn]
    have hbound : 4 * (r.norm * (⟨c, e⟩ : Zsqrtd (-2)).norm) ≤ 3 * (N : ℤ) ^ 2 := by
      rw [← hprod]
      nlinarith [hx1, hy1]
    have hr0 : 0 ≤ r.norm := Zsqrtd.norm_nonneg (d := -2) (by norm_num) r
    have hNposZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hNpos'
    have hlt : r.norm < (⟨c, e⟩ : Zsqrtd (-2)).norm := by
      rw [← hNcast]
      nlinarith [hbound, hNposZ]
    rw [hN]
    have hc : (r.norm.natAbs : ℤ) < (((⟨c, e⟩ : Zsqrtd (-2)).norm.natAbs) : ℤ) := by
      rw [Int.natAbs_of_nonneg hr0, Int.natAbs_of_nonneg (le_of_lt hNpos)]
      exact hlt
    exact_mod_cast hc

end ZsqrtdNegTwoEuclidean
end GoldbachCircleToolkit
