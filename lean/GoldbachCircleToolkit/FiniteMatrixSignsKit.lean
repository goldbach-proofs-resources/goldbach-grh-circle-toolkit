/- Copyright (c) 2026 Solitude1312. Released under the Apache 2.0 license.

Finite matrix sign selection by the exponential potential method.
Original Mathlib formalization with assistance from OpenAI Codex.
The main results are exists_signs_real and exists_signs_complex.
-/
import Mathlib

/-!
# One choice of column signs for all rows

For a finite real matrix, choose a sign for each column by comparing two
values of a sum of normalized hyperbolic cosines. The bound for each row
depends on its own sum of squares. For complex matrices, normalize each
row by a positive bound on its Euclidean norm and apply the real result
to the real and imaginary parts together.
-/

namespace GoldbachCircleToolkit.FiniteMatrixSigns

open Finset

noncomputable section

variable {ι κ : Type*}

/-- Every entry of the column vector is a real sign. -/
def IsSignVector (v : κ → ℝ) : Prop := ∀ j, v j = 1 ∨ v j = -1

/-- Each selected sign has absolute value one. -/
theorem IsSignVector.abs_eq_one {v : κ → ℝ} (hv : IsSignVector v) (j : κ) : |v j| = 1 := by
  rcases hv j with h | h <;> simp [h]

/-- Sum of row potentials after assigning signs on the columns in `J`. -/
def potential (I : Finset ι) (J : Finset κ) (f : ι → κ → ℝ) (v : κ → ℝ) : ℝ :=
  ∑ i ∈ I, Real.cosh (∑ j ∈ J, v j * f i j) *
    Real.exp (-(∑ j ∈ J, f i j ^ 2) / 2)

/-- Averaging the two possible signs of a new entry does not increase the row potential. -/
theorem two_choices (x y V : ℝ) :
    Real.cosh (y + x) * Real.exp (-(y ^ 2 + V) / 2) +
      Real.cosh (-y + x) * Real.exp (-(y ^ 2 + V) / 2) ≤
      2 * (Real.cosh x * Real.exp (-V / 2)) := by
  rw [← add_mul, add_comm y x, add_comm (-y) x, ← sub_eq_add_neg,
    Real.cosh_add, Real.cosh_sub]
  have hp := (Real.cosh_pos x).le
  have h := mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq y) hp
  calc
    _ = 2 * ((Real.cosh x * Real.cosh y) * Real.exp (-(y ^ 2 + V) / 2)) := by ring
    _ ≤ 2 * ((Real.cosh x * Real.exp (y ^ 2 / 2)) * Real.exp (-(y ^ 2 + V) / 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) (by norm_num)
    _ = _ := by
      rw [mul_assoc (Real.cosh x), ← Real.exp_add,
        show y ^ 2 / 2 + -(y ^ 2 + V) / 2 = -V / 2 by ring]

/-- Choose signs one column at a time. The initial potential is the number of rows,
and at every step one of the two choices keeps the same upper bound. -/
theorem exists_signs_potential_le_card (I : Finset ι) (J : Finset κ) (f : ι → κ → ℝ) :
    ∃ v : κ → ℝ, IsSignVector v ∧ potential I J f v ≤ I.card := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩
    simp [potential]
  | @insert j J hj ih =>
    obtain ⟨v, hs, hp⟩ := ih
    let w (a : ℝ) (k : κ) := if k = j then a else v k
    have hsign (a : ℝ) (ha : a = 1 ∨ a = -1) : IsSignVector (w a) := by
      intro k
      by_cases h : k = j
      · simpa [w, h] using ha
      · simpa [w, h] using hs k
    have hw (a : ℝ) (i : ι) :
        ∑ k ∈ insert j J, w a k * f i k = a * f i j + ∑ k ∈ J, v k * f i k := by
      rw [sum_insert hj]
      congr 1
      · simp [w]
      · refine sum_congr rfl fun k hk => ?_
        have hne : k ≠ j := fun e => hj (e ▸ hk)
        simp [w, hne]
    have hsum : potential I (insert j J) f (w 1) + potential I (insert j J) f (w (-1)) ≤
        2 * potential I J f v := by
      unfold potential
      rw [← sum_add_distrib, Finset.mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [hw, hw, sum_insert hj, one_mul, neg_one_mul]
      exact two_choices _ _ _
    by_cases h : potential I (insert j J) f (w 1) ≤ I.card
    · exact ⟨w 1, hsign _ (Or.inl rfl), h⟩
    · exact ⟨w (-1), hsign _ (Or.inr rfl), by linarith only [h, hsum, hp]⟩

/-- Extract an absolute bound on a single row from a bound on its potential. -/
theorem abs_le_of_cosh_mul_exp_le {x V M : ℝ}
    (h : Real.cosh x * Real.exp (-V / 2) ≤ M) :
    |x| ≤ Real.log (2 * M) + V / 2 := by
  have hpos : Real.exp |x| ≤ 2 * Real.cosh x := by
    have h1 : Real.cosh |x| = Real.cosh x := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_nonpos hx, Real.cosh_neg]
    rw [← h1, Real.cosh_eq]
    linarith only [Real.exp_pos (-|x|)]
  have hex : Real.exp (|x| + -V / 2) ≤ 2 * M := by
    rw [Real.exp_add]
    have h2 := mul_le_mul_of_nonneg_right hpos (Real.exp_pos (-V / 2)).le
    linarith only [h2, h]
  have ht := Real.log_le_log (Real.exp_pos _) hex
  rw [Real.log_exp] at ht
  linarith only [ht]

/-- A single sign vector controls all real row sums. No normalization or
nonzero row assumption is needed. -/
theorem exists_signs_real (I : Finset ι) (J : Finset κ) (f : ι → κ → ℝ) :
    ∃ v : κ → ℝ, IsSignVector v ∧ ∀ i ∈ I,
      |∑ j ∈ J, v j * f i j| ≤ Real.log (2 * I.card) + (∑ j ∈ J, f i j ^ 2) / 2 := by
  obtain ⟨v, hv, hp⟩ := exists_signs_potential_le_card I J f
  refine ⟨v, hv, fun i hi => abs_le_of_cosh_mul_exp_le ?_⟩
  unfold potential at hp
  refine le_trans (single_le_sum (f := fun l => Real.cosh (∑ j ∈ J, v j * f l j) *
    Real.exp (-(∑ j ∈ J, f l j ^ 2) / 2)) ?_ hi) hp
  intro l _
  exact mul_nonneg (Real.cosh_pos _).le (Real.exp_pos _).le

/-- For each row `i`, let `σ i` be a positive upper bound on its Euclidean norm.
The same real signs work for all rows and for both parts of each complex sum. -/
theorem exists_signs_complex (I : Finset ι) (J : Finset κ) (f : ι → κ → ℂ)
    (σ : ι → ℝ) (hpos : ∀ i ∈ I, 0 < σ i)
    (hvar : ∀ i ∈ I, (∑ j ∈ J, ‖f i j‖ ^ 2) ≤ (σ i) ^ 2) :
    ∃ v : κ → ℝ, IsSignVector v ∧ ∀ i ∈ I, ‖∑ j ∈ J, (v j : ℂ) * f i j‖ ≤
      2 * σ i * (Real.log (4 * I.card) + 1) := by
  classical
  let g (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im
  let r (p : ι × Bool) (j : κ) := g p.2 (f p.1 j) / σ p.1
  obtain ⟨v, hv, hv'⟩ := exists_signs_real (I ×ˢ (univ : Finset Bool)) J r
  refine ⟨v, hv, ?_⟩
  intro i hi
  have hs := hpos i hi
  have hb (b : Bool) :
      |∑ j ∈ J, v j * g b (f i j)| ≤ σ i * (Real.log (4 * I.card) + 1) := by
    have ht := hv' (i, b) (mem_product.mpr ⟨hi, mem_univ _⟩)
    have hbound : (∑ j ∈ J, r (i, b) j ^ 2) ≤ 1 := by
      calc
        _ ≤ ∑ j ∈ J, ‖f i j‖ ^ 2 / (σ i) ^ 2 := by
          apply sum_le_sum
          intro j _
          change (g b (f i j) / σ i) ^ 2 ≤ _
          rw [div_pow]
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          have hgr : |g b (f i j)| ≤ ‖f i j‖ := by
            cases b
            · exact Complex.abs_im_le_norm _
            · exact Complex.abs_re_le_norm _
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hgr 2
        _ ≤ 1 := by
          rw [← sum_div, div_le_one (sq_pos_of_pos hs)]
          exact hvar i hi
    have hc : 2 * ((I ×ˢ (univ : Finset Bool)).card : ℝ) = 4 * (I.card : ℝ) := by
      simp only [card_product, card_univ, Fintype.card_bool]
      push_cast
      ring
    rw [hc] at ht
    have ht' := ht.trans (show _ ≤ Real.log (4 * (I.card : ℝ)) + 1 by
      linarith only [hbound])
    change |∑ j ∈ J, v j * (g b (f i j) / σ i)| ≤ _ at ht'
    simp_rw [← mul_div_assoc, ← sum_div, abs_div, abs_of_pos hs] at ht'
    rw [mul_comm (σ i)]
    exact (div_le_iff₀ hs).mp ht'
  have hre := hb true
  have him := hb false
  simp only [g, ite_true, Bool.false_eq_true, ite_false] at hre him
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linarith only [hre, him]

/-- The real result for the rescaled matrix `c • f`, divided by `c`.
One scale `c > 0` serves every row. -/
theorem exists_signs_real_scaled (I : Finset ι) (J : Finset κ) (f : ι → κ → ℝ)
    {c : ℝ} (hc : 0 < c) :
    ∃ v : κ → ℝ, IsSignVector v ∧ ∀ i ∈ I,
      |∑ j ∈ J, v j * f i j| ≤
        Real.log (2 * I.card) / c + c * (∑ j ∈ J, f i j ^ 2) / 2 := by
  obtain ⟨v, hv, h⟩ := exists_signs_real I J (fun i j => c * f i j)
  refine ⟨v, hv, fun i hi => ?_⟩
  have hi' := h i hi
  have hs : (∑ j ∈ J, v j * (c * f i j)) = c * ∑ j ∈ J, v j * f i j := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hq : (∑ j ∈ J, (c * f i j) ^ 2) = c ^ 2 * ∑ j ∈ J, f i j ^ 2 := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [hs, hq, abs_mul, abs_of_pos hc] at hi'
  rw [div_add' _ _ _ hc.ne', le_div_iff₀ hc]
  nlinarith only [hi']

/-- With the optimal common scale, the complex bound improves from
`2 σ (log (4 m) + 1)` to `2 σ √(2 log (4 m))`, where `m` is the number of rows. -/
theorem exists_signs_complex_sqrt (I : Finset ι) (J : Finset κ) (f : ι → κ → ℂ)
    (σ : ι → ℝ) (hpos : ∀ i ∈ I, 0 < σ i)
    (hvar : ∀ i ∈ I, (∑ j ∈ J, ‖f i j‖ ^ 2) ≤ (σ i) ^ 2) :
    ∃ v : κ → ℝ, IsSignVector v ∧ ∀ i ∈ I, ‖∑ j ∈ J, (v j : ℂ) * f i j‖ ≤
      2 * σ i * Real.sqrt (2 * Real.log (4 * I.card)) := by
  classical
  rcases I.eq_empty_or_nonempty with hI | hI
  · exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp [hI]⟩
  set L := Real.log (4 * (I.card : ℝ)) with hL
  have hm : (1 : ℝ) ≤ I.card := by exact_mod_cast card_pos.mpr hI
  have hLpos : 0 < L := Real.log_pos (by linarith only [hm])
  set c := Real.sqrt (2 * L) with hcdef
  have hc : 0 < c := Real.sqrt_pos.mpr (by linarith only [hLpos])
  have hcsq : c ^ 2 = 2 * L := Real.sq_sqrt (by linarith only [hLpos])
  let g (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im
  let r (p : ι × Bool) (j : κ) := g p.2 (f p.1 j) / σ p.1
  obtain ⟨v, hv, hv'⟩ := exists_signs_real_scaled (I ×ˢ (univ : Finset Bool)) J r hc
  refine ⟨v, hv, ?_⟩
  intro i hi
  have hs := hpos i hi
  have hb (b : Bool) : |∑ j ∈ J, v j * g b (f i j)| ≤ σ i * c := by
    have ht := hv' (i, b) (mem_product.mpr ⟨hi, mem_univ _⟩)
    have hbound : (∑ j ∈ J, r (i, b) j ^ 2) ≤ 1 := by
      calc
        _ ≤ ∑ j ∈ J, ‖f i j‖ ^ 2 / (σ i) ^ 2 := by
          apply sum_le_sum
          intro j _
          change (g b (f i j) / σ i) ^ 2 ≤ _
          rw [div_pow]
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          have hgr : |g b (f i j)| ≤ ‖f i j‖ := by
            cases b
            · exact Complex.abs_im_le_norm _
            · exact Complex.abs_re_le_norm _
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hgr 2
        _ ≤ 1 := by
          rw [← sum_div, div_le_one (sq_pos_of_pos hs)]
          exact hvar i hi
    have hcard : 2 * ((I ×ˢ (univ : Finset Bool)).card : ℝ) = 4 * (I.card : ℝ) := by
      simp only [card_product, card_univ, Fintype.card_bool]
      push_cast
      ring
    rw [hcard, ← hL] at ht
    have hLc : L / c = c / 2 := by
      rw [div_eq_div_iff hc.ne' two_ne_zero]
      nlinarith only [hcsq]
    have ht' : |∑ j ∈ J, v j * r (i, b) j| ≤ c := by
      refine ht.trans ?_
      rw [hLc]
      nlinarith only [hbound, hc]
    change |∑ j ∈ J, v j * (g b (f i j) / σ i)| ≤ _ at ht'
    simp_rw [← mul_div_assoc, ← sum_div, abs_div, abs_of_pos hs] at ht'
    rw [mul_comm (σ i)]
    exact (div_le_iff₀ hs).mp ht'
  have hre := hb true
  have him := hb false
  simp only [g, ite_true, Bool.false_eq_true, ite_false] at hre him
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linarith only [hre, him]

end

end GoldbachCircleToolkit.FiniteMatrixSigns
