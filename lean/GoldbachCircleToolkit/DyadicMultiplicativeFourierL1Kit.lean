/-
Copyright (c) 2026 zhaojianqing93. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.ContinuousParsevalTrigKit

/-!
# Dyadic 2-Multiplicative Functions: Exact Product DFT and Exponential L¹ Gain

Pure-Mathlib formalization of the unconditional sub-square-root Fourier `L¹` bound
for arbitrary 0-cutwidth `2`-multiplicative phase functions on `ℤ / 2^m ℤ`:
1. `dyadicMultFunc θ m x`: `∏ j < m, e(θ j * bit_j(x))` for arbitrary bit-phases `θ : ℕ → ℝ`,
   reusing `GoldbachCircleToolkit.ContinuousParseval.eChar`.
2. `dyadicMult_dft_eq_prod` & `norm_dyadicDFT_eq_prod`: exact factorization of the
   normalized discrete Fourier transform into `∏ j < m, |cos(π (θ j - ξ / 2^(m - j)))|`.
3. `twoStepW_sq_add_quarter_le`: trigonometric 2-step identity
   `W(α)² + W(α - 1/4)² ≤ 2 + √2`, where `W(α) = |cos(πα)| + |sin(πα)|`.
4. `dyadicMult_dft_l1_pow4_le` & `dyadicMult_dft_l1_le`: unconditional exponential saving
   `∑_{ξ < 2^m} ‖dyadicDFT θ m ξ‖ ≤ √2 * (2 + √2)^(m / 4)`
   (exponent `log₂(2 + √2) / 4 ≈ 0.442885 < 1 / 2`, beating Cauchy–Schwarz `2^(m/2)`).
-/

open scoped BigOperators
open Finset
open GoldbachCircleToolkit.ContinuousParseval (eChar eChar_zero eChar_add eChar_neg eChar_int norm_eChar)

namespace GoldbachCircleToolkit.DyadicMultiplicativeFourierL1

/-! ### Section 1: Binary Expansion and Bitwise Product Distribution -/

/-- `j`-th binary bit (`0` or `1`) of `x : ℕ`. -/
def bitAt (x j : ℕ) : ℕ :=
  (x / 2 ^ j) % 2

theorem bitAt_lt_two (x j : ℕ) : bitAt x j < 2 := by
  unfold bitAt
  exact Nat.mod_lt _ (by decide)

theorem bitAt_zero_or_one (x j : ℕ) : bitAt x j = 0 ∨ bitAt x j = 1 := by
  have h := bitAt_lt_two x j
  omega

theorem bitAt_top_of_lt {m x : ℕ} (hx : x < 2 ^ m) : bitAt x m = 0 := by
  unfold bitAt
  rw [Nat.div_eq_of_lt hx, Nat.zero_mod]

theorem bitAt_add_two_pow_top {m x : ℕ} (hx : x < 2 ^ m) : bitAt (x + 2 ^ m) m = 1 := by
  unfold bitAt
  have hpos : 0 < 2 ^ m := pow_pos (by decide) m
  have hdiv : (x + 2 ^ m) / 2 ^ m = x / 2 ^ m + 1 := Nat.add_div_right x hpos
  rw [hdiv, Nat.div_eq_of_lt hx, zero_add]

theorem bitAt_add_two_pow_of_lt {m j x : ℕ} (hj : j < m) :
    bitAt (x + 2 ^ m) j = bitAt x j := by
  unfold bitAt
  have hm : m = j + 1 + (m - j - 1) := by omega
  have hpow : 2 ^ m = 2 ^ j * (2 * 2 ^ (m - j - 1)) := by
    calc 2 ^ m = 2 ^ (j + (1 + (m - j - 1))) := by congr 1; omega
      _ = 2 ^ j * 2 ^ (1 + (m - j - 1)) := pow_add 2 j _
      _ = 2 ^ j * (2 ^ 1 * 2 ^ (m - j - 1)) := by rw [pow_add]
      _ = 2 ^ j * (2 * 2 ^ (m - j - 1)) := by ring
  rw [hpow, show x + 2 ^ j * (2 * 2 ^ (m - j - 1)) = x + 2 ^ j * (2 * 2 ^ (m - j - 1)) from rfl]
  have hpos : 0 < 2 ^ j := pow_pos (by decide) j
  rw [Nat.add_mul_div_left x _ hpos, show (x / 2 ^ j + 2 * 2 ^ (m - j - 1)) % 2 = (x / 2 ^ j) % 2 by omega]

/-- Exact binary reconstruction for `x < 2^m`. -/
theorem sum_bitAt_mul_two_pow_eq {m x : ℕ} (hx : x < 2 ^ m) :
    ∑ j ∈ Finset.range m, bitAt x j * 2 ^ j = x := by
  induction m generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    have : x = 0 := by omega
    subst this
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases hlt : x < 2 ^ m
    · rw [bitAt_top_of_lt hlt, zero_mul, add_zero]
      exact ih hlt
    · have hy_lt : x - 2 ^ m < 2 ^ m := by
        have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        omega
      have hx_eq : x = (x - 2 ^ m) + 2 ^ m := (Nat.sub_add_cancel (by omega)).symm
      rw [hx_eq, bitAt_add_two_pow_top hy_lt, one_mul]
      have hcong :
          ∑ j ∈ Finset.range m, bitAt ((x - 2 ^ m) + 2 ^ m) j * 2 ^ j =
            ∑ j ∈ Finset.range m, bitAt (x - 2 ^ m) j * 2 ^ j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [bitAt_add_two_pow_of_lt (Finset.mem_range.mp hj)]
      rw [hcong, ih hy_lt]

/-- Bitwise product-sum distribution identity on `Finset.range (2 ^ m)`. -/
theorem sum_range_two_pow_prod_bitAt (m : ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ x ∈ Finset.range (2 ^ m), ∏ j ∈ Finset.range m, F j (bitAt x j) =
      ∏ j ∈ Finset.range m, (F j 0 + F j 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', two_mul, Finset.sum_range_add, Finset.prod_range_succ]
    have hlo :
        ∑ x ∈ Finset.range (2 ^ m), ∏ j ∈ Finset.range (m + 1), F j (bitAt x j) =
          (∑ x ∈ Finset.range (2 ^ m), ∏ j ∈ Finset.range m, F j (bitAt x j)) * F m 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.prod_range_succ, bitAt_top_of_lt (Finset.mem_range.mp hx)]
    have hhi :
        ∑ x ∈ Finset.range (2 ^ m), ∏ j ∈ Finset.range (m + 1), F j (bitAt (2 ^ m + x) j) =
          (∑ x ∈ Finset.range (2 ^ m), ∏ j ∈ Finset.range m, F j (bitAt x j)) * F m 1 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxlt : x < 2 ^ m := Finset.mem_range.mp hx
      rw [add_comm (2 ^ m) x, Finset.prod_range_succ, bitAt_add_two_pow_top hxlt]
      have hcongr :
          ∏ j ∈ Finset.range m, F j (bitAt (x + 2 ^ m) j) =
            ∏ j ∈ Finset.range m, F j (bitAt x j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [bitAt_add_two_pow_of_lt (Finset.mem_range.mp hj)]
      rw [hcongr]
    rw [hlo, hhi, ih, ← mul_add]

/-! ### Section 2: 2-Multiplicative Phase Functions and Exact DFT Factorization -/

/-- Zero-cutwidth `2`-multiplicative phase function on `{0, ..., 2^m - 1}`:
`g(x) = ∏_{j < m} e(θ_j * bit_j(x))`. -/
noncomputable def dyadicMultFunc (θ : ℕ → ℝ) (m x : ℕ) : ℂ :=
  ∏ j ∈ Finset.range m, eChar (θ j * (bitAt x j : ℝ))

/-- Normalized discrete Fourier transform on `ℤ / 2^m ℤ`:
`ĝ(ξ) = 2^(-m) ∑_{x < 2^m} g(x) e(-ξ x / 2^m)`. -/
noncomputable def dyadicDFT (θ : ℕ → ℝ) (m ξ : ℕ) : ℂ :=
  ((1 / ((2 ^ m : ℕ) : ℝ) : ℝ) : ℂ) *
    ∑ x ∈ Finset.range (2 ^ m),
      dyadicMultFunc θ m x * eChar (-((ξ : ℝ) * (x : ℝ) / ((2 ^ m : ℕ) : ℝ)))

private theorem eChar_sum_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    eChar (∑ j ∈ s, f j) = ∏ j ∈ s, eChar (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eChar_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, eChar_add, ih]

/-- Exact scalar product formula for `dyadicDFT θ m ξ`. -/
theorem dyadicMult_dft_eq_prod (θ : ℕ → ℝ) (m ξ : ℕ) :
    dyadicDFT θ m ξ =
      ∏ j ∈ Finset.range m,
        ((1 + eChar (θ j - (ξ : ℝ) / ((2 ^ (m - j) : ℕ) : ℝ))) / 2) := by
  unfold dyadicDFT
  have hsum :
      ∑ x ∈ Finset.range (2 ^ m),
          dyadicMultFunc θ m x * eChar (-((ξ : ℝ) * (x : ℝ) / ((2 ^ m : ℕ) : ℝ))) =
        ∏ j ∈ Finset.range m,
          (1 + eChar (θ j - (ξ : ℝ) / ((2 ^ (m - j) : ℕ) : ℝ))) := by
    have hterm :
        ∀ x ∈ Finset.range (2 ^ m),
          dyadicMultFunc θ m x * eChar (-((ξ : ℝ) * (x : ℝ) / ((2 ^ m : ℕ) : ℝ))) =
            ∏ j ∈ Finset.range m,
              eChar ((θ j - (ξ : ℝ) / ((2 ^ (m - j) : ℕ) : ℝ)) * (bitAt x j : ℝ)) := by
      intro x hx
      have hxlt : x < 2 ^ m := Finset.mem_range.mp hx
      have hx_decomp := sum_bitAt_mul_two_pow_eq hxlt
      have hphase :
          -((ξ : ℝ) * (x : ℝ) / ((2 ^ m : ℕ) : ℝ)) =
            ∑ j ∈ Finset.range m,
              -((ξ : ℝ) / ((2 ^ (m - j) : ℕ) : ℝ)) * (bitAt x j : ℝ) := by
        have hcast : (x : ℝ) = ∑ j ∈ Finset.range m, (bitAt x j : ℝ) * ((2 ^ j : ℕ) : ℝ) := by
          conv_lhs => rw [← hx_decomp]
          push_cast
          rfl
        rw [hcast, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < m := Finset.mem_range.mp hj
        have hpow : (2 ^ m : ℕ) = 2 ^ (m - j) * 2 ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjlt.le]
        have h2j_ne : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
        have h2mj_ne : ((2 ^ (m - j) : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hpow]
        push_cast
        field_simp
      rw [hphase, eChar_sum_prod]
      unfold dyadicMultFunc
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← eChar_add]
      congr 1
      ring
    calc
      ∑ x ∈ Finset.range (2 ^ m),
          dyadicMultFunc θ m x * eChar (-((ξ : ℝ) * (x : ℝ) / ((2 ^ m : ℕ) : ℝ)))
          = ∑ x ∈ Finset.range (2 ^ m),
              ∏ j ∈ Finset.range m,
                eChar ((θ j - (ξ : ℝ) / ((2 ^ (m - j) : ℕ) : ℝ)) * (bitAt x j : ℝ)) :=
            Finset.sum_congr rfl hterm
      _ = ∏ j ∈ Finset.range m,
            (eChar ((θ j - (ξ : ℝ) / ((2 ^ (m - j) : ℕ) : ℝ)) * (0 : ℕ)) +
             eChar ((θ j - (ξ : ℝ) / ((2 ^ (m - j) : ℕ) : ℝ)) * (1 : ℕ))) :=
            sum_range_two_pow_prod_bitAt m
              (fun j b => eChar ((θ j - (ξ : ℝ) / ((2 ^ (m - j) : ℕ) : ℝ)) * (b : ℝ)))
      _ = ∏ j ∈ Finset.range m,
            (1 + eChar (θ j - (ξ : ℝ) / ((2 ^ (m - j) : ℕ) : ℝ))) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            simp [eChar_zero]
  rw [hsum]
  have hinv : ((1 / ((2 ^ m : ℕ) : ℝ) : ℝ) : ℂ) = ∏ _j ∈ Finset.range m, ((1 / 2 : ℝ) : ℂ) := by
    rw [Finset.prod_const, Finset.card_range]
    push_cast
    rw [one_div, one_div, inv_pow]
  rw [hinv, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  push_cast
  ring

private theorem norm_one_add_eChar_div_two (α : ℝ) :
    ‖(1 + eChar α) / 2‖ = |Real.cos (Real.pi * α)| := by
  have he_add : eChar (-(α / 2)) + eChar (α / 2) = ((2 * Real.cos (Real.pi * α) : ℝ) : ℂ) := by
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((-(α / 2) : ℝ) : ℂ) =
        ((-(Real.pi * α) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((α / 2 : ℝ) : ℂ) =
        ((Real.pi * α : ℝ) : ℂ) * Complex.I := by push_cast; ring
    unfold eChar
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  have hfac : (1 + eChar α) / 2 = eChar (α / 2) * ((Real.cos (Real.pi * α) : ℝ) : ℂ) := by
    have h1 : eChar (α / 2) * eChar (-(α / 2)) = 1 := by
      rw [← eChar_add, add_neg_cancel, eChar_zero]
    have h2 : eChar (α / 2) * eChar (α / 2) = eChar α := by
      rw [← eChar_add]
      congr 1; ring
    calc (1 + eChar α) / 2
        = eChar (α / 2) * (eChar (-(α / 2)) + eChar (α / 2)) / 2 := by
          rw [mul_add, h1, h2]
      _ = eChar (α / 2) * ((2 * Real.cos (Real.pi * α) : ℝ) : ℂ) / 2 := by rw [he_add]
      _ = eChar (α / 2) * ((Real.cos (Real.pi * α) : ℝ) : ℂ) := by
          push_cast; ring
  rw [hfac, norm_mul, norm_eChar, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Non-negative cosine-product formula for the DFT modulus `‖dyadicDFT θ m ξ‖`. -/
theorem norm_dyadicDFT_eq_prod (θ : ℕ → ℝ) (m ξ : ℕ) :
    ‖dyadicDFT θ m ξ‖ =
      ∏ j ∈ Finset.range m, |Real.cos (Real.pi * (θ j - (ξ : ℝ) / ((2 ^ (m - j) : ℕ) : ℝ)))| := by
  rw [dyadicMult_dft_eq_prod, Complex.norm_prod]
  refine Finset.prod_congr rfl fun j _ => norm_one_add_eChar_div_two _

/-! ### Section 3: 2-Step Trigonometric Compression and Exponential L¹ Bound -/

/-- Local 1-bit `L¹` cosine-sine weight `W(α) = |cos(πα)| + |sin(πα)|`. -/
noncomputable def twoStepW (α : ℝ) : ℝ :=
  |Real.cos (Real.pi * α)| + |Real.sin (Real.pi * α)|

private theorem abs_cos_pi_add_nat (α : ℝ) (n : ℕ) :
    |Real.cos (Real.pi * (α + n))| = |Real.cos (Real.pi * α)| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show Real.pi * (α + ((n + 1 : ℕ) : ℝ)) = Real.pi * (α + (n : ℝ)) + Real.pi by push_cast; ring,
      Real.cos_add_pi, abs_neg, ih]

private theorem abs_cos_pi_add_int (α : ℝ) (k : ℤ) :
    |Real.cos (Real.pi * (α + k))| = |Real.cos (Real.pi * α)| := by
  cases k with
  | ofNat n =>
    simpa using abs_cos_pi_add_nat α n
  | negSucc n =>
    have hcast : (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) := by
      rw [Int.negSucc_eq]
      push_cast
      ring
    have hcos :
        Real.cos (Real.pi * (α + (Int.negSucc n : ℝ))) =
          Real.cos (Real.pi * (-α + ((n + 1 : ℕ) : ℝ))) := by
      rw [← Real.cos_neg]
      congr 1
      rw [hcast]
      ring
    rw [hcos, abs_cos_pi_add_nat (-α) (n + 1), show Real.pi * (-α) = -(Real.pi * α) by ring, Real.cos_neg]

private theorem abs_cos_pi_sub_half (α : ℝ) :
    |Real.cos (Real.pi * (α - 1 / 2))| = |Real.sin (Real.pi * α)| := by
  rw [show Real.pi * (α - 1 / 2) = Real.pi * α - Real.pi / 2 by ring,
    Real.cos_sub_pi_div_two]

private theorem abs_cos_pi_add_half (α : ℝ) :
    |Real.cos (Real.pi * (α + 1 / 2))| = |Real.sin (Real.pi * α)| := by
  rw [show Real.pi * (α + 1 / 2) = Real.pi * α + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two, abs_neg]

theorem twoStepW_le_sqrt_two (α : ℝ) : twoStepW α ≤ Real.sqrt 2 := by
  unfold twoStepW
  have hsq : (|Real.cos (Real.pi * α)| + |Real.sin (Real.pi * α)|) ^ 2 ≤ 2 := by
    have h1 : Real.cos (Real.pi * α) ^ 2 + Real.sin (Real.pi * α) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    nlinarith [sq_nonneg (|Real.cos (Real.pi * α)| - |Real.sin (Real.pi * α)|),
      sq_abs (Real.cos (Real.pi * α)), sq_abs (Real.sin (Real.pi * α))]
  exact Real.le_sqrt_of_sq_le hsq

theorem twoStepW_sq_eq (α : ℝ) :
    (twoStepW α) ^ 2 = 1 + |Real.sin (2 * Real.pi * α)| := by
  unfold twoStepW
  have h1 : Real.cos (Real.pi * α) ^ 2 + Real.sin (Real.pi * α) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have h2 : 2 * |Real.cos (Real.pi * α)| * |Real.sin (Real.pi * α)| =
      |Real.sin (2 * Real.pi * α)| := by
    rw [show 2 * Real.pi * α = 2 * (Real.pi * α) by ring, Real.sin_two_mul,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [add_sq, sq_abs, sq_abs]
  linarith

theorem twoStepW_sq_add_quarter_le (α : ℝ) :
    (twoStepW α) ^ 2 + (twoStepW (α - 1 / 4)) ^ 2 ≤ 2 + Real.sqrt 2 := by
  rw [twoStepW_sq_eq α, twoStepW_sq_eq (α - 1 / 4)]
  have hsin_shift : |Real.sin (2 * Real.pi * (α - 1 / 4))| = |Real.cos (2 * Real.pi * α)| := by
    rw [show 2 * Real.pi * (α - 1 / 4) = 2 * Real.pi * α - Real.pi / 2 by ring,
      Real.sin_sub_pi_div_two, abs_neg]
  rw [hsin_shift]
  have hsum : |Real.sin (2 * Real.pi * α)| + |Real.cos (2 * Real.pi * α)| ≤ Real.sqrt 2 := by
    have hsq : (|Real.sin (2 * Real.pi * α)| + |Real.cos (2 * Real.pi * α)|) ^ 2 ≤ 2 := by
      have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * α)
      nlinarith [sq_nonneg (|Real.sin (2 * Real.pi * α)| - |Real.cos (2 * Real.pi * α)|),
        sq_abs (Real.sin (2 * Real.pi * α)), sq_abs (Real.cos (2 * Real.pi * α))]
    exact Real.le_sqrt_of_sq_le hsq
  linarith

private theorem two_pair_cauchy_schwarz {a b c d : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) (hcd : c ^ 2 + d ^ 2 ≤ 2 + Real.sqrt 2) :
    a * c + b * d ≤ Real.sqrt (2 + Real.sqrt 2) := by
  have hcs : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a * d - b * c)]
  rw [hab, one_mul] at hcs
  exact Real.le_sqrt_of_sq_le (hcs.trans hcd)

private theorem prod_range_add_two_split (m : ℕ) (F : ℕ → ℝ) :
    ∏ j ∈ Finset.range (m + 2), F j = F 0 * F 1 * ∏ j ∈ Finset.range m, F (j + 2) := by
  rw [Finset.prod_range_succ', Finset.prod_range_succ']
  ring

/-- Inductive 2-step reduction for the `L¹` cosine-product sum on `2^(m + 2)`. -/
theorem two_step_cos_prod_sum_le (θ : ℕ → ℝ) (m : ℕ) :
    ∑ ξ ∈ Finset.range (2 ^ (m + 2)),
        ∏ j ∈ Finset.range (m + 2),
          |Real.cos (Real.pi * (θ j - (ξ : ℝ) / ((2 ^ (m + 2 - j) : ℕ) : ℝ)))| ≤
      Real.sqrt (2 + Real.sqrt 2) *
        ∑ ξ'' ∈ Finset.range (2 ^ m),
          ∏ j ∈ Finset.range m,
            |Real.cos (Real.pi * (θ (j + 2) - (ξ'' : ℝ) / ((2 ^ (m - j) : ℕ) : ℝ)))| := by
  have hsplit1 :
      ∑ ξ ∈ Finset.range (2 ^ (m + 2)),
          ∏ j ∈ Finset.range (m + 2),
            |Real.cos (Real.pi * (θ j - (ξ : ℝ) / ((2 ^ (m + 2 - j) : ℕ) : ℝ)))| =
        ∑ q ∈ Finset.range 4, ∑ ξ'' ∈ Finset.range (2 ^ m),
          ∏ j ∈ Finset.range (m + 2),
            |Real.cos (Real.pi * (θ j - (((ξ'' + 2 ^ m * q : ℕ) : ℝ)) / ((2 ^ (m + 2 - j) : ℕ) : ℝ)))| := by
    have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
    rw [h4]
    have hbij :
        ∑ ξ ∈ Finset.range (4 * 2 ^ m),
            (fun x : ℕ => ∏ j ∈ Finset.range (m + 2),
              |Real.cos (Real.pi * (θ j - (x : ℝ) / ((2 ^ (m + 2 - j) : ℕ) : ℝ)))|) ξ =
          ∑ p ∈ Finset.range 4 ×ˢ Finset.range (2 ^ m),
            (fun x : ℕ => ∏ j ∈ Finset.range (m + 2),
              |Real.cos (Real.pi * (θ j - (x : ℝ) / ((2 ^ (m + 2 - j) : ℕ) : ℝ)))|)
              (p.2 + 2 ^ m * p.1) := by
      refine Finset.sum_bij (fun x _ => (x / 2 ^ m, x % 2 ^ m)) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_range] at hx
        have hpos : 0 < 2 ^ m := pow_pos (by decide) m
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith)),
          Finset.mem_range.mpr (Nat.mod_lt x hpos)⟩
      · intro x₁ _ x₂ _ h
        have h1 : x₁ / 2 ^ m = x₂ / 2 ^ m := congrArg Prod.fst h
        have h2 : x₁ % 2 ^ m = x₂ % 2 ^ m := congrArg Prod.snd h
        have hx1 := Nat.div_add_mod x₁ (2 ^ m)
        have hx2 := Nat.div_add_mod x₂ (2 ^ m)
        rw [← hx1, ← hx2, h1, h2]
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rw [Finset.mem_range] at hp1 hp2
        refine ⟨p.2 + 2 ^ m * p.1, Finset.mem_range.mpr (by nlinarith), ?_⟩
        have hpos : 0 < 2 ^ m := pow_pos (by decide) m
        ext
        · dsimp only
          rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hp2, zero_add]
        · dsimp only
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2]
      · intro x _
        dsimp only
        rw [Nat.mod_add_div x (2 ^ m)]
    rw [hbij, Finset.sum_product]
  rw [hsplit1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun ξ'' _ => ?_
  have htail_eq (q : ℕ) :
      ∏ j ∈ Finset.range (m + 2),
          |Real.cos (Real.pi * (θ j - (((ξ'' + 2 ^ m * q : ℕ) : ℝ)) / ((2 ^ (m + 2 - j) : ℕ) : ℝ)))| =
        |Real.cos (Real.pi * (θ 0 - (((ξ'' + 2 ^ m * q : ℕ) : ℝ)) / ((2 ^ (m + 2) : ℕ) : ℝ)))| *
        |Real.cos (Real.pi * (θ 1 - (((ξ'' + 2 ^ m * q : ℕ) : ℝ)) / ((2 ^ (m + 1) : ℕ) : ℝ)))| *
        ∏ j ∈ Finset.range m,
          |Real.cos (Real.pi * (θ (j + 2) - (ξ'' : ℝ) / ((2 ^ (m - j) : ℕ) : ℝ)))| := by
    rw [prod_range_add_two_split m (fun j =>
      |Real.cos (Real.pi * (θ j - (((ξ'' + 2 ^ m * q : ℕ) : ℝ)) / ((2 ^ (m + 2 - j) : ℕ) : ℝ)))|)]
    simp only [Nat.sub_zero, show m + 2 - 1 = m + 1 by omega, show ∀ j, m + 2 - (j + 2) = m - j by intro j; omega]
    have hprod_tail :
        (∏ j ∈ Finset.range m,
            |Real.cos (Real.pi * (θ (j + 2) - (((ξ'' + 2 ^ m * q : ℕ) : ℝ)) / ((2 ^ (m - j) : ℕ) : ℝ)))|) =
          ∏ j ∈ Finset.range m,
            |Real.cos (Real.pi * (θ (j + 2) - (ξ'' : ℝ) / ((2 ^ (m - j) : ℕ) : ℝ)))| := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjlt : j < m := Finset.mem_range.mp hj
      have hpow : 2 ^ m = 2 ^ (m - j) * 2 ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjlt.le]
      have harg : θ (j + 2) - (((ξ'' + 2 ^ m * q : ℕ) : ℝ)) / ((2 ^ (m - j) : ℕ) : ℝ) =
          (θ (j + 2) - (ξ'' : ℝ) / ((2 ^ (m - j) : ℕ) : ℝ)) + ((-(2 ^ j * q : ℕ) : ℤ) : ℝ) := by
        have hne : ((2 ^ (m - j) : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hpow]
        push_cast
        field_simp
        ring
      rw [harg, abs_cos_pi_add_int]
    rw [hprod_tail]
  simp_rw [htail_eq, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ => abs_nonneg _)
  let β₀ : ℝ := θ 0 - (ξ'' : ℝ) / ((2 ^ (m + 2) : ℕ) : ℝ)
  let β₁ : ℝ := θ 1 - (ξ'' : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)
  have hq0 :
      |Real.cos (Real.pi * (θ 0 - (((ξ'' + 2 ^ m * 0 : ℕ) : ℝ)) / ((2 ^ (m + 2) : ℕ) : ℝ)))| *
      |Real.cos (Real.pi * (θ 1 - (((ξ'' + 2 ^ m * 0 : ℕ) : ℝ)) / ((2 ^ (m + 1) : ℕ) : ℝ)))| =
        |Real.cos (Real.pi * β₀)| * |Real.cos (Real.pi * β₁)| := by
    simp [β₀, β₁]
  have hq1 :
      |Real.cos (Real.pi * (θ 0 - (((ξ'' + 2 ^ m * 1 : ℕ) : ℝ)) / ((2 ^ (m + 2) : ℕ) : ℝ)))| *
      |Real.cos (Real.pi * (θ 1 - (((ξ'' + 2 ^ m * 1 : ℕ) : ℝ)) / ((2 ^ (m + 1) : ℕ) : ℝ)))| =
        |Real.cos (Real.pi * (β₀ - 1 / 4))| * |Real.sin (Real.pi * β₁)| := by
    have h0 : θ 0 - (((ξ'' + 2 ^ m * 1 : ℕ) : ℝ)) / ((2 ^ (m + 2) : ℕ) : ℝ) = β₀ - 1 / 4 := by
      dsimp [β₀]
      have hne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show 2 ^ (m + 2) = 4 * 2 ^ m by ring]
      push_cast
      field_simp
      ring
    have h1 : θ 1 - (((ξ'' + 2 ^ m * 1 : ℕ) : ℝ)) / ((2 ^ (m + 1) : ℕ) : ℝ) = β₁ - 1 / 2 := by
      dsimp [β₁]
      have hne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show 2 ^ (m + 1) = 2 * 2 ^ m by ring]
      push_cast
      field_simp
      ring
    rw [h0, h1, abs_cos_pi_sub_half]
  have hq2 :
      |Real.cos (Real.pi * (θ 0 - (((ξ'' + 2 ^ m * 2 : ℕ) : ℝ)) / ((2 ^ (m + 2) : ℕ) : ℝ)))| *
      |Real.cos (Real.pi * (θ 1 - (((ξ'' + 2 ^ m * 2 : ℕ) : ℝ)) / ((2 ^ (m + 1) : ℕ) : ℝ)))| =
        |Real.sin (Real.pi * β₀)| * |Real.cos (Real.pi * β₁)| := by
    have h0 : θ 0 - (((ξ'' + 2 ^ m * 2 : ℕ) : ℝ)) / ((2 ^ (m + 2) : ℕ) : ℝ) = β₀ - 1 / 2 := by
      dsimp [β₀]
      have hne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show 2 ^ (m + 2) = 4 * 2 ^ m by ring]
      push_cast
      field_simp
      ring
    have h1 : θ 1 - (((ξ'' + 2 ^ m * 2 : ℕ) : ℝ)) / ((2 ^ (m + 1) : ℕ) : ℝ) = β₁ + (-1 : ℤ) := by
      dsimp [β₁]
      have hne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show 2 ^ (m + 1) = 2 * 2 ^ m by ring]
      push_cast
      field_simp
      ring
    rw [h0, h1, abs_cos_pi_sub_half, abs_cos_pi_add_int]
  have hq3 :
      |Real.cos (Real.pi * (θ 0 - (((ξ'' + 2 ^ m * 3 : ℕ) : ℝ)) / ((2 ^ (m + 2) : ℕ) : ℝ)))| *
      |Real.cos (Real.pi * (θ 1 - (((ξ'' + 2 ^ m * 3 : ℕ) : ℝ)) / ((2 ^ (m + 1) : ℕ) : ℝ)))| =
        |Real.sin (Real.pi * (β₀ - 1 / 4))| * |Real.sin (Real.pi * β₁)| := by
    have h0 : θ 0 - (((ξ'' + 2 ^ m * 3 : ℕ) : ℝ)) / ((2 ^ (m + 2) : ℕ) : ℝ) = (β₀ - 1 / 4) - 1 / 2 := by
      dsimp [β₀]
      have hne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show 2 ^ (m + 2) = 4 * 2 ^ m by ring]
      push_cast
      field_simp
      ring
    have h1 : θ 1 - (((ξ'' + 2 ^ m * 3 : ℕ) : ℝ)) / ((2 ^ (m + 1) : ℕ) : ℝ) = (β₁ - 1 / 2) + (-1 : ℤ) := by
      dsimp [β₁]
      have hne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show 2 ^ (m + 1) = 2 * 2 ^ m by ring]
      push_cast
      field_simp
      ring
    rw [h0, h1, abs_cos_pi_sub_half, abs_cos_pi_add_int, abs_cos_pi_sub_half]
  have hsum4 :
      ∑ q ∈ Finset.range 4,
          |Real.cos (Real.pi * (θ 0 - (((ξ'' + 2 ^ m * q : ℕ) : ℝ)) / ((2 ^ (m + 2) : ℕ) : ℝ)))| *
          |Real.cos (Real.pi * (θ 1 - (((ξ'' + 2 ^ m * q : ℕ) : ℝ)) / ((2 ^ (m + 1) : ℕ) : ℝ)))| =
        |Real.cos (Real.pi * β₁)| * twoStepW β₀ + |Real.sin (Real.pi * β₁)| * twoStepW (β₀ - 1 / 4) := by
    rw [show (4 : ℕ) = 1 + 1 + 1 + 1 by decide]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hq0, hq1, hq2, hq3]
    unfold twoStepW
    ring
  rw [hsum4]
  refine two_pair_cauchy_schwarz ?_ (twoStepW_sq_add_quarter_le β₀)
  rw [sq_abs, sq_abs]
  exact Real.cos_sq_add_sin_sq _

/-- Core inductive fourth-power bound for the `L¹` cosine-product sum over `range (2^m)`. -/
theorem cos_prod_sum_pow4_le :
    ∀ (m : ℕ) (θ : ℕ → ℝ),
      (∑ ξ ∈ Finset.range (2 ^ m),
          ∏ j ∈ Finset.range m,
            |Real.cos (Real.pi * (θ j - (ξ : ℝ) / ((2 ^ (m - j) : ℕ) : ℝ)))|) ^ 4 ≤
        4 * (2 + Real.sqrt 2) ^ m
  | 0, _ => by
    simp
  | 1, θ => by
    have hsum :
        ∑ ξ ∈ Finset.range 2,
            ∏ j ∈ Finset.range 1,
              |Real.cos (Real.pi * (θ j - (ξ : ℝ) / ((2 ^ (1 - j) : ℕ) : ℝ)))| =
          twoStepW (θ 0) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Finset.prod_range_one, Nat.sub_zero, pow_one, Nat.cast_zero, zero_div, sub_zero,
        Nat.cast_one]
      norm_num
      rw [abs_cos_pi_sub_half]
      rfl
    rw [pow_one, hsum]
    have hW : twoStepW (θ 0) ≤ Real.sqrt 2 := twoStepW_le_sqrt_two (θ 0)
    have hW0 : 0 ≤ twoStepW (θ 0) := by unfold twoStepW; positivity
    have hpow2 : (twoStepW (θ 0)) ^ 2 ≤ 2 := by
      have := pow_le_pow_left₀ hW0 hW 2
      simpa using this
    have hpow4 : (twoStepW (θ 0)) ^ 4 ≤ 4 := by
      calc (twoStepW (θ 0)) ^ 4 = ((twoStepW (θ 0)) ^ 2) ^ 2 := by ring
        _ ≤ 2 ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hpow2 2
        _ = 4 := by norm_num
    have h2sq : 1 ≤ 2 + Real.sqrt 2 := by linarith [Real.sqrt_nonneg 2]
    nlinarith [pow_one (2 + Real.sqrt 2)]
  | m + 2, θ => by
    have hstep := two_step_cos_prod_sum_le θ m
    have hIH := cos_prod_sum_pow4_le m (fun j => θ (j + 2))
    have hsum_nonneg :
        0 ≤ ∑ ξ ∈ Finset.range (2 ^ (m + 2)),
          ∏ j ∈ Finset.range (m + 2),
            |Real.cos (Real.pi * (θ j - (ξ : ℝ) / ((2 ^ (m + 2 - j) : ℕ) : ℝ)))| :=
      Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
    have hC_pos : 0 ≤ 2 + Real.sqrt 2 := by positivity
    have hsqrt_pow4 : (Real.sqrt (2 + Real.sqrt 2)) ^ 4 = (2 + Real.sqrt 2) ^ 2 := by
      calc (Real.sqrt (2 + Real.sqrt 2)) ^ 4
          = ((Real.sqrt (2 + Real.sqrt 2)) ^ 2) ^ 2 := by ring
        _ = (2 + Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt hC_pos]
    have hpow4 :
        (∑ ξ ∈ Finset.range (2 ^ (m + 2)),
            ∏ j ∈ Finset.range (m + 2),
              |Real.cos (Real.pi * (θ j - (ξ : ℝ) / ((2 ^ (m + 2 - j) : ℕ) : ℝ)))|) ^ 4 ≤
          (Real.sqrt (2 + Real.sqrt 2) *
            ∑ ξ'' ∈ Finset.range (2 ^ m),
              ∏ j ∈ Finset.range m,
                |Real.cos (Real.pi * (θ (j + 2) - (ξ'' : ℝ) / ((2 ^ (m - j) : ℕ) : ℝ)))|) ^ 4 :=
      pow_le_pow_left₀ hsum_nonneg hstep 4
    calc
      (∑ ξ ∈ Finset.range (2 ^ (m + 2)),
          ∏ j ∈ Finset.range (m + 2),
            |Real.cos (Real.pi * (θ j - (ξ : ℝ) / ((2 ^ (m + 2 - j) : ℕ) : ℝ)))|) ^ 4
          ≤ (Real.sqrt (2 + Real.sqrt 2)) ^ 4 *
              (∑ ξ'' ∈ Finset.range (2 ^ m),
                ∏ j ∈ Finset.range m,
                  |Real.cos (Real.pi * (θ (j + 2) - (ξ'' : ℝ) / ((2 ^ (m - j) : ℕ) : ℝ)))|) ^ 4 := by
            simpa [mul_pow] using hpow4
      _ ≤ (2 + Real.sqrt 2) ^ 2 * (4 * (2 + Real.sqrt 2) ^ m) := by
            rw [hsqrt_pow4]
            exact mul_le_mul_of_nonneg_left hIH (by positivity)
      _ = 4 * (2 + Real.sqrt 2) ^ (m + 2) := by ring

/-- Fourth-power `L¹` Fourier bound for any `2`-multiplicative phase function on `ℤ / 2^m ℤ`. -/
theorem dyadicMult_dft_l1_pow4_le (θ : ℕ → ℝ) (m : ℕ) :
    (∑ ξ ∈ Finset.range (2 ^ m), ‖dyadicDFT θ m ξ‖) ^ 4 ≤ 4 * (2 + Real.sqrt 2) ^ m := by
  simp_rw [norm_dyadicDFT_eq_prod]
  exact cos_prod_sum_pow4_le m θ

/-- Unconditional sub-square-root exponential `L¹` Fourier saving:
`∑_{ξ < 2^m} ‖dyadicDFT θ m ξ‖ ≤ √2 * (2 + √2)^(m / 4)`. -/
theorem dyadicMult_dft_l1_le (θ : ℕ → ℝ) (m : ℕ) :
    ∑ ξ ∈ Finset.range (2 ^ m), ‖dyadicDFT θ m ξ‖ ≤
      Real.sqrt 2 * (2 + Real.sqrt 2) ^ ((m : ℝ) / 4) := by
  set S : ℝ := ∑ ξ ∈ Finset.range (2 ^ m), ‖dyadicDFT θ m ξ‖
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hpow4 : S ^ 4 ≤ 4 * (2 + Real.sqrt 2) ^ m := dyadicMult_dft_l1_pow4_le θ m
  have hC_pos : (0 : ℝ) < 2 + Real.sqrt 2 := by positivity
  set R : ℝ := Real.sqrt 2 * (2 + Real.sqrt 2) ^ ((m : ℝ) / 4)
  have hR_nonneg : 0 ≤ R := by dsimp [R]; positivity
  have hR_pow4 : R ^ 4 = 4 * (2 + Real.sqrt 2) ^ m := by
    dsimp [R]
    rw [mul_pow]
    have hs2 : (Real.sqrt 2) ^ 4 = 4 := by
      calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
        _ = 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 4 := by norm_num
    have hrpow : ((2 + Real.sqrt 2) ^ ((m : ℝ) / 4)) ^ 4 = (2 + Real.sqrt 2) ^ m := by
      rw [← Real.rpow_natCast ((2 + Real.sqrt 2) ^ ((m : ℝ) / 4)) 4,
        ← Real.rpow_mul hC_pos.le]
      have hexp : ((m : ℝ) / 4) * (4 : ℕ) = (m : ℝ) := by
        push_cast; ring
      rw [hexp, Real.rpow_natCast]
    rw [hs2, hrpow]
  rw [← hR_pow4] at hpow4
  by_contra hlt
  have hlt1 : R < S := lt_of_not_ge hlt
  have hlt2 : R ^ 2 < S ^ 2 := by nlinarith
  have hlt4 : R ^ 4 < S ^ 4 := by nlinarith
  linarith

end GoldbachCircleToolkit.DyadicMultiplicativeFourierL1
