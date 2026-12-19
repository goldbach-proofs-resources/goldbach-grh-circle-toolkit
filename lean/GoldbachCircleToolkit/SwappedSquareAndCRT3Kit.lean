/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import GoldbachCircleToolkit.NormalisedExpKit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic

/-!
# Swapped-Square Factorization, Weighted AM-GM Bound, and 3-Term CRT Reciprocity

Finite algebraic and harmonic-analysis identities over `Fintype` and pairwise coprime moduli:

1. `am_gm_factorized_bound`: weighted AM-GM separation of `‖∑ i, W i * (Φ₁ i * Φ₂ i)‖`.
2. `swapped_square_factorization` and `swapped_square_factorization_re`: exact
   swapped-square identity turning
   `∑_{j₁, j₂} w(j₁) w(j₂) ‖∑_a c(a) e(θ(j₁, a) - θ(j₂, a))‖²` into
   `∑_{a, a'} c(a) conj(c(a')) ‖∑_j w(j) e(θ(j, a) - θ(j, a'))‖²`,
   reusing `GoldbachCircleToolkit.NormalisedExp.e`.
3. `swapped_square_diag_offdiag_split`: diagonal (`a = a'`) plus off-diagonal (`a ≠ a'`)
   upper bound for nonnegative weights `w ≥ 0`.
4. `three_term_reciprocity_mod_one` and `three_term_reciprocity_rat`: exact 3-term
   CRT reciprocity divisibility modulo `a * m₁ * m₂` and its rational `mod 1` form.

Pure Mathlib (`Lean 4.36.0`), zero `sorry`, standard axioms only.
-/

open Finset BigOperators
open GoldbachCircleToolkit.NormalisedExp (e e_zero e_add e_conj)

noncomputable section

namespace GoldbachCircleToolkit.SwappedSquareAndCRT3

private lemma e_sub_mul_star_e_sub (x₁ x₂ y₁ y₂ : ℝ) :
    e (x₁ - x₂) * star (e (y₁ - y₂)) = e (x₁ - y₁) * star (e (x₂ - y₂)) := by
  rw [Complex.star_def, e_conj, e_conj, ← e_add, ← e_add]
  congr 1
  ring

private lemma complex_mul_star_eq_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Weighted AM-GM separation.**
For any finite index type `ι`, nonnegative weights `W : ι → ℝ`, and `Φ₁ Φ₂ : ι → ℂ`,
`‖∑ i, (W i : ℂ) * (Φ₁ i * Φ₂ i)‖ ≤ (1 / 2) * (∑ i, W i * ‖Φ₁ i‖ ^ 2 + ∑ i, W i * ‖Φ₂ i‖ ^ 2)`. -/
theorem am_gm_factorized_bound
    {ι : Type*} [Fintype ι]
    (W : ι → ℝ) (hW : ∀ i, 0 ≤ W i) (Φ₁ Φ₂ : ι → ℂ) :
    ‖∑ i : ι, (W i : ℂ) * (Φ₁ i * Φ₂ i)‖ ≤
      (1 / 2 : ℝ) * (∑ i : ι, W i * ‖Φ₁ i‖ ^ 2 + ∑ i : ι, W i * ‖Φ₂ i‖ ^ 2) := by
  calc
    ‖∑ i : ι, (W i : ℂ) * (Φ₁ i * Φ₂ i)‖
      ≤ ∑ i : ι, ‖(W i : ℂ) * (Φ₁ i * Φ₂ i)‖ := norm_sum_le _ _
    _ = ∑ i : ι, W i * (‖Φ₁ i‖ * ‖Φ₂ i‖) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW i)]
    _ ≤ ∑ i : ι, (1 / 2 : ℝ) * (W i * ‖Φ₁ i‖ ^ 2 + W i * ‖Φ₂ i‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hsq : 0 ≤ (‖Φ₁ i‖ - ‖Φ₂ i‖) ^ 2 := sq_nonneg _
      have hWi : 0 ≤ W i := hW i
      nlinarith
    _ = (1 / 2 : ℝ) * (∑ i : ι, W i * ‖Φ₁ i‖ ^ 2 + ∑ i : ι, W i * ‖Φ₂ i‖ ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]

/-- **Exact swapped-square factorization (complex form).**
Expanding `‖∑ a, c a * e(θ j₁ a - θ j₂ a)‖²` and summing over `(j₁, j₂)` with product weights
`w j₁ * w j₂` factors the inner `(j₁, j₂)`-sum into the nonnegative real square
`‖∑ j, (w j : ℂ) * e(θ j a - θ j a')‖²`. -/
theorem swapped_square_factorization
    {J A : Type*} [Fintype J] [Fintype A]
    (w : J → ℝ) (c : A → ℂ) (θ : J → A → ℝ) :
    ((∑ j₁ : J, ∑ j₂ : J, (w j₁ * w j₂) * ‖∑ a : A, c a * e (θ j₁ a - θ j₂ a)‖ ^ 2 : ℝ) : ℂ) =
      ∑ a : A, ∑ a' : A,
        (c a * star (c a')) * ((‖∑ j : J, (w j : ℂ) * e (θ j a - θ j a')‖ ^ 2 : ℝ) : ℂ) := by
  have hinner :
      ∀ j₁ j₂ : J,
        ((‖∑ a : A, c a * e (θ j₁ a - θ j₂ a)‖ ^ 2 : ℝ) : ℂ) =
          ∑ a : A, ∑ a' : A,
            (c a * star (c a')) * (e (θ j₁ a - θ j₁ a') * star (e (θ j₂ a - θ j₂ a'))) := by
    intro j₁ j₂
    rw [← complex_mul_star_eq_norm_sq, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [star_mul']
    calc
      c a * e (θ j₁ a - θ j₂ a) * (star (c a') * star (e (θ j₁ a' - θ j₂ a')))
        = (c a * star (c a')) * (e (θ j₁ a - θ j₂ a) * star (e (θ j₁ a' - θ j₂ a'))) := by ring
      _ = (c a * star (c a')) * (e (θ j₁ a - θ j₁ a') * star (e (θ j₂ a - θ j₂ a'))) := by
        rw [e_sub_mul_star_e_sub]
  have hfactor :
      ∀ a a' : A,
        ∑ j₁ : J, ∑ j₂ : J,
          (w j₁ : ℂ) * (w j₂ : ℂ) *
            ((c a * star (c a')) * (e (θ j₁ a - θ j₁ a') * star (e (θ j₂ a - θ j₂ a')))) =
        (c a * star (c a')) * ((‖∑ j : J, (w j : ℂ) * e (θ j a - θ j a')‖ ^ 2 : ℝ) : ℂ) := by
    intro a a'
    rw [← complex_mul_star_eq_norm_sq, star_sum]
    calc
      ∑ j₁ : J, ∑ j₂ : J,
          (w j₁ : ℂ) * (w j₂ : ℂ) *
            ((c a * star (c a')) * (e (θ j₁ a - θ j₁ a') * star (e (θ j₂ a - θ j₂ a'))))
        = ∑ j₁ : J, ∑ j₂ : J,
            (c a * star (c a')) *
              (((w j₁ : ℂ) * e (θ j₁ a - θ j₁ a')) *
                star ((w j₂ : ℂ) * e (θ j₂ a - θ j₂ a'))) := by
          refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
          rw [star_mul', Complex.star_def, Complex.conj_ofReal]
          ring
      _ = (c a * star (c a')) *
            ∑ j₁ : J, ∑ j₂ : J,
              ((w j₁ : ℂ) * e (θ j₁ a - θ j₁ a')) *
                star ((w j₂ : ℂ) * e (θ j₂ a - θ j₂ a')) := by
          simp_rw [← Finset.mul_sum]
      _ = (c a * star (c a')) *
            ((∑ j₁ : J, (w j₁ : ℂ) * e (θ j₁ a - θ j₁ a')) *
              ∑ j₂ : J, star ((w j₂ : ℂ) * e (θ j₂ a - θ j₂ a'))) := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [← Finset.mul_sum]
  let F : J → J → A → A → ℂ := fun j₁ j₂ a a' =>
    (w j₁ : ℂ) * (w j₂ : ℂ) *
      ((c a * star (c a')) * (e (θ j₁ a - θ j₁ a') * star (e (θ j₂ a - θ j₂ a'))))
  have hswap :
      ∑ j₁ : J, ∑ j₂ : J, ∑ a : A, ∑ a' : A, F j₁ j₂ a a' =
        ∑ a : A, ∑ a' : A, ∑ j₁ : J, ∑ j₂ : J, F j₁ j₂ a a' := by
    calc
      ∑ j₁ : J, ∑ j₂ : J, ∑ a : A, ∑ a' : A, F j₁ j₂ a a'
        = ∑ j₁ : J, ∑ a : A, ∑ j₂ : J, ∑ a' : A, F j₁ j₂ a a' := by
          refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
      _ = ∑ a : A, ∑ j₁ : J, ∑ j₂ : J, ∑ a' : A, F j₁ j₂ a a' := Finset.sum_comm
      _ = ∑ a : A, ∑ j₁ : J, ∑ a' : A, ∑ j₂ : J, F j₁ j₂ a a' := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
      _ = ∑ a : A, ∑ a' : A, ∑ j₁ : J, ∑ j₂ : J, F j₁ j₂ a a' := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  calc
    ((∑ j₁ : J, ∑ j₂ : J, (w j₁ * w j₂) * ‖∑ a : A, c a * e (θ j₁ a - θ j₂ a)‖ ^ 2 : ℝ) : ℂ)
      = ∑ j₁ : J, ∑ j₂ : J,
          (w j₁ : ℂ) * (w j₂ : ℂ) *
            ((‖∑ a : A, c a * e (θ j₁ a - θ j₂ a)‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        rfl
    _ = ∑ j₁ : J, ∑ j₂ : J, ∑ a : A, ∑ a' : A, F j₁ j₂ a a' := by
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
        rw [hinner j₁ j₂]
        simp_rw [Finset.mul_sum]
        rfl
    _ = ∑ a : A, ∑ a' : A, ∑ j₁ : J, ∑ j₂ : J, F j₁ j₂ a a' := hswap
    _ = ∑ a : A, ∑ a' : A,
          (c a * star (c a')) * ((‖∑ j : J, (w j : ℂ) * e (θ j a - θ j a')‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => hfactor a a'

/-- **Exact swapped-square factorization (real form).** -/
theorem swapped_square_factorization_re
    {J A : Type*} [Fintype J] [Fintype A]
    (w : J → ℝ) (c : A → ℂ) (θ : J → A → ℝ) :
    ∑ j₁ : J, ∑ j₂ : J, (w j₁ * w j₂) * ‖∑ a : A, c a * e (θ j₁ a - θ j₂ a)‖ ^ 2 =
      ∑ a : A, ∑ a' : A,
        (c a * star (c a')).re * ‖∑ j : J, (w j : ℂ) * e (θ j a - θ j a')‖ ^ 2 := by
  have h := congrArg Complex.re (swapped_square_factorization w c θ)
  rw [Complex.ofReal_re] at h
  rw [h, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- **Diagonal + off-diagonal split of the swapped-square identity.**
Splitting `a = a'` (diagonal) and `a ≠ a'` (off-diagonal) yields an exact diagonal main term
`(∑ a, ‖c a‖²) * (∑ j, w j)²` plus an off-diagonal sum bounded by
`∑_{a ≠ a'} ‖c a‖ * ‖c a'‖ * ‖∑ j, w j * e(θ j a - θ j a')‖²`. -/
theorem swapped_square_diag_offdiag_split
    {J A : Type*} [Fintype J] [Fintype A] [DecidableEq A]
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (c : A → ℂ) (θ : J → A → ℝ) :
    ∑ j₁ : J, ∑ j₂ : J, (w j₁ * w j₂) * ‖∑ a : A, c a * e (θ j₁ a - θ j₂ a)‖ ^ 2 ≤
      (∑ a : A, ‖c a‖ ^ 2) * (∑ j : J, w j) ^ 2 +
        ∑ a : A, ∑ a' ∈ Finset.univ.filter (· ≠ a),
          ‖c a‖ * ‖c a'‖ * ‖∑ j : J, (w j : ℂ) * e (θ j a - θ j a')‖ ^ 2 := by
  rw [swapped_square_factorization_re w c θ]
  have hsum_w_nonneg : 0 ≤ ∑ j : J, w j := Finset.sum_nonneg fun j _ => hw j
  have hdiag_norm : ∀ a : A,
      ‖∑ j : J, (w j : ℂ) * e (θ j a - θ j a)‖ ^ 2 = (∑ j : J, w j) ^ 2 := by
    intro a
    have hsum_eq : (∑ j : J, (w j : ℂ) * e (θ j a - θ j a)) = ((∑ j : J, w j : ℝ) : ℂ) := by
      simp [e_zero]
    rw [hsum_eq, Complex.norm_real, Real.norm_of_nonneg hsum_w_nonneg]
  have hdiag_c : ∀ a : A, (c a * star (c a)).re = ‖c a‖ ^ 2 := by
    intro a
    rw [complex_mul_star_eq_norm_sq, Complex.ofReal_re]
  have hfilter_eq : ∀ a : A, Finset.univ.erase a = Finset.univ.filter (· ≠ a) := by
    intro a
    ext a'
    simp
  have hsplit :
      ∑ a : A, ∑ a' : A,
        (c a * star (c a')).re * ‖∑ j : J, (w j : ℂ) * e (θ j a - θ j a')‖ ^ 2 =
      (∑ a : A, ‖c a‖ ^ 2) * (∑ j : J, w j) ^ 2 +
        ∑ a : A, ∑ a' ∈ Finset.univ.filter (· ≠ a),
          (c a * star (c a')).re * ‖∑ j : J, (w j : ℂ) * e (θ j a - θ j a')‖ ^ 2 := by
    calc
      ∑ a : A, ∑ a' : A,
          (c a * star (c a')).re * ‖∑ j : J, (w j : ℂ) * e (θ j a - θ j a')‖ ^ 2
        = ∑ a : A,
            ((c a * star (c a)).re * ‖∑ j : J, (w j : ℂ) * e (θ j a - θ j a)‖ ^ 2 +
              ∑ a' ∈ Finset.univ.erase a,
                (c a * star (c a')).re * ‖∑ j : J, (w j : ℂ) * e (θ j a - θ j a')‖ ^ 2) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      _ = ∑ a : A,
            (‖c a‖ ^ 2 * (∑ j : J, w j) ^ 2 +
              ∑ a' ∈ Finset.univ.filter (· ≠ a),
                (c a * star (c a')).re * ‖∑ j : J, (w j : ℂ) * e (θ j a - θ j a')‖ ^ 2) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hdiag_c a, hdiag_norm a, hfilter_eq a]
      _ = (∑ a : A, ‖c a‖ ^ 2 * (∑ j : J, w j) ^ 2) +
            ∑ a : A, ∑ a' ∈ Finset.univ.filter (· ≠ a),
              (c a * star (c a')).re * ‖∑ j : J, (w j : ℂ) * e (θ j a - θ j a')‖ ^ 2 :=
          Finset.sum_add_distrib
      _ = (∑ a : A, ‖c a‖ ^ 2) * (∑ j : J, w j) ^ 2 +
            ∑ a : A, ∑ a' ∈ Finset.univ.filter (· ≠ a),
              (c a * star (c a')).re * ‖∑ j : J, (w j : ℂ) * e (θ j a - θ j a')‖ ^ 2 := by
          rw [Finset.sum_mul]
  rw [hsplit]
  gcongr with a _ a' _
  calc
    (c a * star (c a')).re ≤ ‖c a * star (c a')‖ := Complex.re_le_norm _
    _ = ‖c a‖ * ‖star (c a')‖ := norm_mul _ _
    _ = ‖c a‖ * ‖c a'‖ := by rw [norm_star]

/-- **Exact 3-term CRT reciprocity divisibility.**
For pairwise coprime `a m₁ m₂ : ℕ` and modular inverses `u₁ * (a * m₂) ≡ 1 [MOD m₁]`,
`u₂ * (a * m₁) ≡ 1 [MOD m₂]`, and `u₃ * (m₁ * m₂) ≡ 1 [MOD a]`, the product
`a * m₁ * m₂` divides `u₁ * (a * m₂) + u₂ * (a * m₁) + u₃ * (m₁ * m₂) - 1` in `ℤ`. -/
theorem three_term_reciprocity_mod_one
    (a m₁ m₂ u₁ u₂ u₃ : ℕ)
    (ham₁ : a.Coprime m₁) (ham₂ : a.Coprime m₂) (hm₁₂ : m₁.Coprime m₂)
    (hu₁ : u₁ * (a * m₂) ≡ 1 [MOD m₁])
    (hu₂ : u₂ * (a * m₁) ≡ 1 [MOD m₂])
    (hu₃ : u₃ * (m₁ * m₂) ≡ 1 [MOD a]) :
    ((a : ℤ) * (m₁ : ℤ) * (m₂ : ℤ)) ∣
      ((u₁ : ℤ) * ((a : ℤ) * (m₂ : ℤ)) +
        (u₂ : ℤ) * ((a : ℤ) * (m₁ : ℤ)) +
        (u₃ : ℤ) * ((m₁ : ℤ) * (m₂ : ℤ)) - 1) := by
  set S : ℤ :=
    (u₁ : ℤ) * ((a : ℤ) * (m₂ : ℤ)) +
      (u₂ : ℤ) * ((a : ℤ) * (m₁ : ℤ)) +
      (u₃ : ℤ) * ((m₁ : ℤ) * (m₂ : ℤ)) - 1
  have hdvd_m₁ : (m₁ : ℤ) ∣ S := by
    have h1 : (m₁ : ℤ) ∣ (u₁ : ℤ) * ((a : ℤ) * (m₂ : ℤ)) - 1 := by
      have hz := Int.natCast_modEq_iff.mpr hu₁.symm
      rw [Int.modEq_iff_dvd] at hz
      simpa [Nat.cast_mul, Nat.cast_one] using hz
    have h2 : (m₁ : ℤ) ∣ (u₂ : ℤ) * ((a : ℤ) * (m₁ : ℤ)) :=
      ⟨(u₂ : ℤ) * (a : ℤ), by ring⟩
    have h3 : (m₁ : ℤ) ∣ (u₃ : ℤ) * ((m₁ : ℤ) * (m₂ : ℤ)) :=
      ⟨(u₃ : ℤ) * (m₂ : ℤ), by ring⟩
    have hS : S = ((u₁ : ℤ) * ((a : ℤ) * (m₂ : ℤ)) - 1) +
        (u₂ : ℤ) * ((a : ℤ) * (m₁ : ℤ)) +
        (u₃ : ℤ) * ((m₁ : ℤ) * (m₂ : ℤ)) := by
      dsimp [S]; ring
    rw [hS]
    exact dvd_add (dvd_add h1 h2) h3
  have hdvd_m₂ : (m₂ : ℤ) ∣ S := by
    have h1 : (m₂ : ℤ) ∣ (u₁ : ℤ) * ((a : ℤ) * (m₂ : ℤ)) :=
      ⟨(u₁ : ℤ) * (a : ℤ), by ring⟩
    have h2 : (m₂ : ℤ) ∣ (u₂ : ℤ) * ((a : ℤ) * (m₁ : ℤ)) - 1 := by
      have hz := Int.natCast_modEq_iff.mpr hu₂.symm
      rw [Int.modEq_iff_dvd] at hz
      simpa [Nat.cast_mul, Nat.cast_one] using hz
    have h3 : (m₂ : ℤ) ∣ (u₃ : ℤ) * ((m₁ : ℤ) * (m₂ : ℤ)) :=
      ⟨(u₃ : ℤ) * (m₁ : ℤ), by ring⟩
    have hS : S = (u₁ : ℤ) * ((a : ℤ) * (m₂ : ℤ)) +
        ((u₂ : ℤ) * ((a : ℤ) * (m₁ : ℤ)) - 1) +
        (u₃ : ℤ) * ((m₁ : ℤ) * (m₂ : ℤ)) := by
      dsimp [S]; ring
    rw [hS]
    exact dvd_add (dvd_add h1 h2) h3
  have hdvd_a : (a : ℤ) ∣ S := by
    have h1 : (a : ℤ) ∣ (u₁ : ℤ) * ((a : ℤ) * (m₂ : ℤ)) :=
      ⟨(u₁ : ℤ) * (m₂ : ℤ), by ring⟩
    have h2 : (a : ℤ) ∣ (u₂ : ℤ) * ((a : ℤ) * (m₁ : ℤ)) :=
      ⟨(u₂ : ℤ) * (m₁ : ℤ), by ring⟩
    have h3 : (a : ℤ) ∣ (u₃ : ℤ) * ((m₁ : ℤ) * (m₂ : ℤ)) - 1 := by
      have hz := Int.natCast_modEq_iff.mpr hu₃.symm
      rw [Int.modEq_iff_dvd] at hz
      simpa [Nat.cast_mul, Nat.cast_one] using hz
    have hS : S = (u₁ : ℤ) * ((a : ℤ) * (m₂ : ℤ)) +
        (u₂ : ℤ) * ((a : ℤ) * (m₁ : ℤ)) +
        ((u₃ : ℤ) * ((m₁ : ℤ) * (m₂ : ℤ)) - 1) := by
      dsimp [S]; ring
    rw [hS]
    exact dvd_add (dvd_add h1 h2) h3
  have hcam₁ : IsCoprime (a : ℤ) (m₁ : ℤ) := ham₁.isCoprime
  have hcam₂ : IsCoprime (a : ℤ) (m₂ : ℤ) := ham₂.isCoprime
  have hcm₁₂ : IsCoprime (m₁ : ℤ) (m₂ : ℤ) := hm₁₂.isCoprime
  have hdvd_am₁ : ((a : ℤ) * (m₁ : ℤ)) ∣ S := hcam₁.mul_dvd hdvd_a hdvd_m₁
  have hcam₁_m₂ : IsCoprime ((a : ℤ) * (m₁ : ℤ)) (m₂ : ℤ) := hcam₂.mul_left hcm₁₂
  exact hcam₁_m₂.mul_dvd hdvd_am₁ hdvd_m₂

/-- **Rational `mod 1` form of 3-term CRT reciprocity.**
For positive pairwise coprime `a m₁ m₂`, `u₁ / m₁ + u₂ / m₂ + u₃ / a - 1 / (a * m₁ * m₂) ∈ ℤ`. -/
theorem three_term_reciprocity_rat
    (a m₁ m₂ u₁ u₂ u₃ : ℕ)
    (ha : 0 < a) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ham₁ : a.Coprime m₁) (ham₂ : a.Coprime m₂) (hm₁₂ : m₁.Coprime m₂)
    (hu₁ : u₁ * (a * m₂) ≡ 1 [MOD m₁])
    (hu₂ : u₂ * (a * m₁) ≡ 1 [MOD m₂])
    (hu₃ : u₃ * (m₁ * m₂) ≡ 1 [MOD a]) :
    ∃ k : ℤ,
      (u₁ : ℚ) / (m₁ : ℚ) + (u₂ : ℚ) / (m₂ : ℚ) + (u₃ : ℚ) / (a : ℚ) -
        1 / ((a : ℚ) * (m₁ : ℚ) * (m₂ : ℚ)) = (k : ℚ) := by
  obtain ⟨k, hk⟩ := three_term_reciprocity_mod_one a m₁ m₂ u₁ u₂ u₃ ham₁ ham₂ hm₁₂ hu₁ hu₂ hu₃
  refine ⟨k, ?_⟩
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hm₁0 : (m₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm₁.ne'
  have hm₂0 : (m₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm₂.ne'
  have hkQ :
      (u₁ : ℚ) * ((a : ℚ) * (m₂ : ℚ)) + (u₂ : ℚ) * ((a : ℚ) * (m₁ : ℚ)) +
        (u₃ : ℚ) * ((m₁ : ℚ) * (m₂ : ℚ)) - 1 =
        (a : ℚ) * (m₁ : ℚ) * (m₂ : ℚ) * (k : ℚ) := by
    exact_mod_cast hk
  field_simp [ha0, hm₁0, hm₂0]
  linarith

end GoldbachCircleToolkit.SwappedSquareAndCRT3
