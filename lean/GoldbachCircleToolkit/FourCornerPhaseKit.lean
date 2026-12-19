import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Four unit complex numbers with a prescribed phase

For the alternating sum of four corners, the squared norm falls short of 16
by a sum of squares. Fixing the ratio of the diagonal products gives an
optimal bound via the cross term between the diagonal sums.

Copyright (c) 2026 ZanyDReam, Apache-2.0. OpenAI Codex assisted.
-/

namespace GoldbachCircleToolkit.FourCornerPhase

section
variable {a b c d w : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
  (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)

/-- Decompose the Cauchy–Schwarz deficit into six squared distances. -/
theorem six_general (a b c d : ℂ) :
    4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) - ‖a - b - c + d‖ ^ 2 =
    ‖a + b‖ ^ 2 + ‖a + c‖ ^ 2 + ‖a - d‖ ^ 2 + ‖b - c‖ ^ 2 + ‖b + d‖ ^ 2 + ‖c + d‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- Parallelogram identity for the two pairings. -/
theorem split_pair (x y : ℂ) :
    ‖x - y‖ ^ 2 + ‖x + y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

include ha hb hc hd

/-- The six terms when all four entries have unit norm. -/
theorem six :
    16 - ‖a - b - c + d‖ ^ 2 =
    ‖a + b‖ ^ 2 + ‖a + c‖ ^ 2 + ‖a - d‖ ^ 2 + ‖b - c‖ ^ 2 + ‖b + d‖ ^ 2 + ‖c + d‖ ^ 2 := by
  rw [← six_general, ha, hb, hc, hd]
  ring

/-- Separate the determinant and both diagonal differences with an exact remainder. -/
theorem exact_remainder :
    16 - ‖a - b - c + d‖ ^ 2 = ‖a * d - b * c‖ ^ 2 + ‖a - d‖ ^ 2 + ‖b - c‖ ^ 2 +
      (‖(a + b) * d + b * (c + d)‖ ^ 2 + ‖(a + c) * d + c * (b + d)‖ ^ 2) / 2 := by
  have h := split_pair ((a + b) * d) (b * (c + d))
  have k := split_pair ((a + c) * d) (c * (b + d))
  rw [show (a + b) * d - b * (c + d) = a * d - b * c by ring,
      Complex.norm_mul, Complex.norm_mul, hd, hb,
      mul_one, one_mul] at h
  rw [show (a + c) * d - c * (b + d) = a * d - b * c by ring,
      Complex.norm_mul, Complex.norm_mul, hd, hc,
      mul_one, one_mul] at k
  rw [six ha hb hc hd]
  linarith only [h, k]

/-- The deficit controls three errors simultaneously. -/
theorem stable :
    ‖a * d - b * c‖ ^ 2 + ‖a - d‖ ^ 2 + ‖b - c‖ ^ 2 ≤ 16 - ‖a - b - c + d‖ ^ 2 := by
  rw [exact_remainder ha hb hc hd]
  exact le_add_of_nonneg_right (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_two)

/-- The squared determinant is bounded by the deficit. -/
theorem defect :
    ‖a * d - b * c‖ ^ 2 ≤ 16 - ‖a - b - c + d‖ ^ 2 := by
  linarith only [stable ha hb hc hd, sq_nonneg ‖a - d‖, sq_nonneg ‖b - c‖]

/-- A near-maximal alternating sum forces the phase to be close to one. -/
theorem phase (hw : a * d = b * c * w) :
    ‖w - 1‖ ^ 2 ≤ 16 - ‖a - b - c + d‖ ^ 2 := by
  have h := defect ha hb hc hd
  rw [hw, ← mul_sub_one, Complex.norm_mul, Complex.norm_mul, hb, hc, one_mul, one_mul] at h
  exact h

end

/-- Sum the phase inequality with arbitrary nonnegative weights. -/
theorem weighted {ι : Type*} (s : Finset ι) (r : ι → ℝ) (a b c d w : ι → ℂ)
    (hr : ∀ i ∈ s, 0 ≤ r i)
    (ha : ∀ i ∈ s, ‖a i‖ = 1) (hb : ∀ i ∈ s, ‖b i‖ = 1)
    (hc : ∀ i ∈ s, ‖c i‖ = 1) (hd : ∀ i ∈ s, ‖d i‖ = 1)
    (hw : ∀ i ∈ s, a i * d i = b i * c i * w i) :
    ∑ i ∈ s, r i * ‖w i - 1‖ ^ 2 ≤ ∑ i ∈ s, r i * (16 - ‖a i - b i - c i + d i‖ ^ 2) := by
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left
    (phase (ha i hi) (hb i hi) (hc i hi) (hd i hi) (hw i hi)) (hr i hi)

open scoped ComplexConjugate

private theorem pair_conj {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    conj (x + y) * (x * y) = x + y := by
  have h : x * conj x = 1 := by rw [Complex.mul_conj', hx]; simp
  have k : y * conj y = 1 := by rw [Complex.mul_conj', hy]; simp
  rw [map_add, show (conj x + conj y) * (x * y) = x * conj x * y + y * conj y * x by ring,
    h, k, one_mul, one_mul, add_comm]

private theorem cross (x y : ℂ) :
    ((‖x - y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2 : ℝ) : ℂ) =
      -(x * conj y + conj x * y) := by
  simp only [Complex.ofReal_sub, Complex.ofReal_pow, ← Complex.mul_conj', map_sub]
  ring

variable {a b c d w : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
  (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)

section
include ha hb hc hd

/-- The diagonal sums and the phase determine the absolute cross term. -/
theorem abs_cross_eq (hw : a * d = b * c * w) :
    |‖a - b - c + d‖ ^ 2 - ‖a + d‖ ^ 2 - ‖b + c‖ ^ 2| =
      ‖a + d‖ * ‖b + c‖ * ‖1 + w‖ := by
  let x := a + d
  let y := b + c
  have hx : conj x * (b * c) * w = x := by
    rw [mul_assoc, ← hw]; exact pair_conj ha hd
  have hy : conj y * (b * c) = y := pair_conj hb hc
  have key : (x * conj y + conj x * y) * (b * c) * w = x * y * (1 + w) := by
    calc
      _ = x * (conj y * (b * c)) * w + (conj x * (b * c) * w) * y := by ring
      _ = _ := by rw [hx, hy]; ring
  have hn : ‖w‖ = 1 := by
    have h := congrArg norm hw
    simpa [norm_mul, ha, hb, hc, hd] using h.symm
  rw [show a - b - c + d = x - y by unfold x y; ring,
    ← Real.norm_eq_abs, ← Complex.norm_real, cross, norm_neg]
  simpa only [norm_mul, hb, hc, hn, mul_one] using congrArg norm key

/-- The phase envelope with both diagonal losses retained. -/
theorem sharp_with_losses (hw : a * d = b * c * w) :
    ‖a - b - c + d‖ ^ 2 + ‖a - d‖ ^ 2 + ‖b - c‖ ^ 2 ≤ 8 + 4 * ‖1 + w‖ := by
  have hx := norm_add_le a d
  have hy := norm_add_le b c
  rw [ha, hd] at hx
  rw [hb, hc] at hy
  have hxy : ‖a + d‖ * ‖b + c‖ ≤ 4 :=
    (mul_le_mul hx hy (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h := (le_abs_self _).trans (abs_cross_eq ha hb hc hd hw).le
  have p := split_pair a d
  have q := split_pair b c
  rw [ha, hd] at p
  rw [hb, hc] at q
  linarith only [p, q, h.trans (mul_le_mul_of_nonneg_right hxy (norm_nonneg _))]

/-- Optimal bound for a fixed multiplicative phase. -/
theorem sharp_envelope (hw : a * d = b * c * w) :
    ‖a - b - c + d‖ ^ 2 ≤ 8 + 4 * ‖1 + w‖ := by
  linarith only [sharp_with_losses ha hb hc hd hw, sq_nonneg ‖a - d‖, sq_nonneg ‖b - c‖]

end

/-- Every unit phase attains the bound. Take equal entries along each diagonal
and choose a sign for one diagonal to make the cross term nonnegative. -/
theorem exists_eq_sharp_envelope (hw : ‖w‖ = 1) :
    ∃ a b c d : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ ‖d‖ = 1 ∧
      a * d = b * c * w ∧ ‖a - b - c + d‖ ^ 2 = 8 + 4 * ‖1 + w‖ := by
  let u := w ^ ((2 : ℂ)⁻¹)
  have hu : u ^ 2 = w := Complex.cpow_nat_inv_pow w (n := 2) (by decide)
  have hn : ‖u‖ = 1 := by
    have h := congrArg norm hu
    rw [norm_pow, hw] at h
    nlinarith [norm_nonneg u]
  have hp : u * u = 1 * 1 * w := by rw [← sq, hu, one_mul, one_mul]
  have h := abs_cross_eq hn (norm_one (α := ℂ)) norm_one hn hp
  have hx : ‖u + u‖ = 2 := by rw [← two_mul, norm_mul, hn, mul_one, Complex.norm_two]
  have hy : ‖(1 : ℂ) + 1‖ = 2 := by rw [one_add_one_eq_two, Complex.norm_two]
  rw [hx, hy, show u - 1 - 1 + u = (u + u) - (1 + 1) by ring] at h
  rcases le_total 0 (‖(u + u) - (1 + 1)‖ ^ 2 - 2 ^ 2 - 2 ^ 2) with hsign | hsign
  · rw [abs_of_nonneg hsign] at h
    refine ⟨u, 1, 1, u, hn, norm_one, norm_one, hn, hp, ?_⟩
    rw [show u - 1 - 1 + u = (u + u) - (1 + 1) by ring]
    linarith only [h]
  · rw [abs_of_nonpos hsign] at h
    have p := split_pair (u + u) (1 + 1)
    rw [hx, hy] at p
    refine ⟨u, -1, -1, u, hn, by simp, by simp, hn, by simpa using hp, ?_⟩
    rw [show u - -1 - -1 + u = (u + u) + (1 + 1) by ring]
    linarith only [h, p]

end GoldbachCircleToolkit.FourCornerPhase
