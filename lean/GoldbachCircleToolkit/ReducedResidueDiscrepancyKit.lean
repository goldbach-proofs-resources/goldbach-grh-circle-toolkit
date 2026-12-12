/-
Copyright (c) 2026 lmhy006. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import GoldbachCircleToolkit.FiberGaussCircleKit

/-! # Discrepancy on a set of reduced residue classes

A centered sum over a subset is controlled by its size, the size of its
complement, and the energy of the nonprincipal Dirichlet coefficients.
The bounds have no denominators and also apply to an empty or full subset.
-/

namespace GoldbachCircleToolkit.ReducedResidueDiscrepancy

open Finset
open scoped BigOperators Classical

private theorem sum_norm_bound {ι : Type*} (T : Finset ι) (g : ι → ℂ) :
    ‖∑ i ∈ T, g i‖ ^ 2 ≤ (T.card : ℝ) * ∑ i ∈ T, ‖g i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := T) (f := fun i => ‖g i‖))

/-- A finite mean-zero population has subset variance factor
`T.card * Tᶜ.card`. -/
theorem centered_subset_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (g : ι → ℂ) (hg : ∑ i, g i = 0) :
    (Fintype.card ι : ℝ) * ‖∑ i ∈ T, g i‖ ^ 2 ≤
      (T.card : ℝ) * (Tᶜ.card : ℝ) * ∑ i, ‖g i‖ ^ 2 := by
  have hneg : ∑ i ∈ Tᶜ, g i = -(∑ i ∈ T, g i) := by
    apply eq_neg_of_add_eq_zero_right
    rw [sum_add_sum_compl, hg]
  have hT := sum_norm_bound T g
  have hC := sum_norm_bound Tᶜ g
  rw [hneg, norm_neg] at hC
  have hcard : (T.card : ℝ) + (Tᶜ.card : ℝ) = Fintype.card ι := by
    exact_mod_cast card_add_card_compl T
  rw [← hcard, ← T.sum_add_sum_compl (fun i => ‖g i‖ ^ 2)]
  nlinarith only [mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) Tᶜ.card),
    mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg (α := ℝ) T.card)]

variable {q : ℕ} [NeZero q]

/-- Mean of the weights on the units modulo `q`. -/
noncomputable def mean (f : (ZMod q)ˣ → ℂ) : ℂ :=
  (∑ u, f u) / (q.totient : ℂ)

/-- Unnormalized Fourier coefficient with conjugation on the character. -/
noncomputable def coefficient (f : (ZMod q)ˣ → ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ u : (ZMod q)ˣ, star (χ (u : ZMod q)) * f u

private theorem centered_sum (f : (ZMod q)ˣ → ℂ) : ∑ u, (f u - mean f) = 0 := by
  have h : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [sum_sub_distrib, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mean]
  field_simp
  simp

/-- Plancherel for centered weights. Only nonprincipal coefficients contribute. -/
theorem nonprincipal_energy (f : (ZMod q)ˣ → ℂ) :
    (∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ‖coefficient f χ‖ ^ 2) =
      (q.totient : ℝ) * ∑ u, ‖f u - mean f‖ ^ 2 := by
  let g := fun u => f u - mean f
  have hprincipal : coefficient g (1 : DirichletCharacter ℂ q) = 0 := by
    simpa [coefficient, MulChar.one_apply_coe, g] using centered_sum f
  have hsame (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : coefficient g χ = coefficient f χ := by
    have hzero : (∑ u : (ZMod q)ˣ, star (χ (u : ZMod q))) = 0 := by
      simpa [MulChar.one_apply_coe, hχ] using sum_units_star_mul_dirichletChar χ 1
    simp only [coefficient, g, mul_sub, sum_sub_distrib, ← sum_mul, hzero, zero_mul, sub_zero]
  calc
    _ = ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ‖coefficient g χ‖ ^ 2 := by
      exact sum_congr rfl fun χ hχ => by rw [hsame χ (ne_of_mem_erase hχ)]
    _ = ∑ χ : DirichletCharacter ℂ q, ‖coefficient g χ‖ ^ 2 := by
      simp [hprincipal]
    _ = _ := dirichletChar_plancherel univ g

/-- Squared discrepancy on a set of reduced residues is bounded by the energy
away from the principal character, with the finite population factor. -/
theorem subset_discrepancy (T : Finset (ZMod q)ˣ) (f : (ZMod q)ˣ → ℂ) :
    (q.totient : ℝ) ^ 2 * ‖∑ u ∈ T, (f u - mean f)‖ ^ 2 ≤
      (T.card : ℝ) * (Tᶜ.card : ℝ) *
        ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ‖coefficient f χ‖ ^ 2 := by
  have h := centered_subset_bound T (fun u => f u - mean f) (centered_sum f)
  rw [ZMod.card_units_eq_totient] at h
  rw [nonprincipal_energy]
  calc
    _ = (q.totient : ℝ) * (q.totient * ‖∑ u ∈ T, (f u - mean f)‖ ^ 2) := by ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) q.totient) using 1
      ring

/-- A common bound on the nonprincipal coefficients yields an explicit
discrepancy bound in terms of the totient and the two subset sizes. -/
theorem subset_discrepancy_of_uniform_bound (T : Finset (ZMod q)ˣ)
    (f : (ZMod q)ˣ → ℂ) (B : ℝ)
    (hB : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖coefficient f χ‖ ≤ B) :
    (q.totient : ℝ) ^ 2 * ‖∑ u ∈ T, (f u - mean f)‖ ^ 2 ≤
      (T.card : ℝ) * (Tᶜ.card : ℝ) * ((q.totient - 1 : ℕ) : ℝ) * B ^ 2 := by
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have he : (∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ‖coefficient f χ‖ ^ 2) ≤
      ((q.totient - 1 : ℕ) : ℝ) * B ^ 2 := by
    calc
      _ ≤ ∑ _χ ∈ univ.erase (1 : DirichletCharacter ℂ q), B ^ 2 := by
        exact sum_le_sum fun χ hχ =>
          pow_le_pow_left₀ (norm_nonneg _) (hB χ (ne_of_mem_erase hχ)) 2
      _ = _ := by simp [card_erase_of_mem, hc]
  exact (subset_discrepancy T f).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he
          (mul_nonneg (Nat.cast_nonneg (α := ℝ) T.card) (Nat.cast_nonneg Tᶜ.card)))

end GoldbachCircleToolkit.ReducedResidueDiscrepancy
