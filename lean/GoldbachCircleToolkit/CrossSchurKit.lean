/-
Copyright (c) 2026 AstrumNya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

cross_pairing and cross_gram bound a weighted bilinear sum by a symmetric majorant
of the absolute Gram entries. The two squared weights occur at different indices.
The motivating estimates are due to A. D. Droll (2611.01394v1, Section 4) and
Y. Wang (2612.00686v1, Fejer-Schur estimates).
Original formalization by AstrumNya. Only the standard axioms are used.
-/
import Mathlib

namespace GoldbachCircleToolkit.CrossSchurKit

open Finset
open scoped ComplexConjugate

variable {ι κ : Type*}

/-- Cross the two weights using the symmetry of a nonnegative kernel. -/
theorem cross_nonneg (s : Finset ι) (C : ι → ι → ℝ)
    (hn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ C i j) (hs : ∀ i ∈ s, ∀ j ∈ s, C i j = C j i)
    (f g : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, f i * g i * (f j * g j) * C i j) ≤
      ∑ i ∈ s, f i ^ 2 * ∑ j ∈ s, C i j * g j ^ 2 := by
  have hit : ∀ i ∈ s, ∀ j ∈ s, 2 * (f i * g i * (f j * g j) * C i j) ≤
      f i ^ 2 * (C i j * g j ^ 2) + f j ^ 2 * (C j i * g i ^ 2) := by
    intro i hi j hj
    rw [← hs i hi j hj]
    nlinarith only [mul_nonneg (sq_nonneg (f i * g j - f j * g i)) (hn i hi j hj)]
  have hpair : (∑ i ∈ s, ∑ j ∈ s, f j ^ 2 * (C j i * g i ^ 2)) =
      ∑ i ∈ s, ∑ j ∈ s, f i ^ 2 * (C i j * g j ^ 2) := sum_comm
  have h := sum_le_sum (s := s) (fun i hi => sum_le_sum (s := s) (hit i hi))
  simp only [sum_add_distrib, ← Finset.mul_sum] at h hpair
  linarith

private theorem gram_expansion (s : Finset ι) (t : Finset κ) (B : κ → ι → ℂ) (v : ι → ℂ) :
    ((∑ h ∈ t, ‖∑ i ∈ s, v i * B h i‖ ^ 2 : ℝ) : ℂ) =
    ∑ i ∈ s, ∑ j ∈ s, v i * conj (v j) * ∑ h ∈ t, B h i * conj (B h j) := by
  calc
    _ = ∑ h ∈ t, ∑ i ∈ s, ∑ j ∈ s, v i * conj (v j) * (B h i * conj (B h j)) := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun h _ => ?_
      rw [Complex.sq_norm, ← Complex.mul_conj]
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      simp only [Finset.mul_sum]

/-- Control the energy of a pointwise product using an entrywise Gram bound. -/
theorem cross_gram (s : Finset ι) (t : Finset κ) (B : κ → ι → ℂ) (f g : ι → ℂ)
    (C : ι → ι → ℝ) (hs : ∀ i ∈ s, ∀ j ∈ s, C i j = C j i)
    (hC : ∀ i ∈ s, ∀ j ∈ s, ‖∑ h ∈ t, B h i * conj (B h j)‖ ≤ C i j) :
    (∑ h ∈ t, ‖∑ i ∈ s, f i * g i * B h i‖ ^ 2) ≤
      ∑ i ∈ s, ‖f i‖ ^ 2 * ∑ j ∈ s, C i j * ‖g j‖ ^ 2 := by
  have hn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ C i j :=
    fun i hi j hj => (norm_nonneg _).trans (hC i hi j hj)
  let v := fun i => f i * g i
  let K := fun i j => ∑ h ∈ t, B h i * conj (B h j)
  apply le_trans _ (cross_nonneg s C hn hs (fun i => ‖f i‖) (fun i => ‖g i‖))
  calc
    _ = ‖∑ i ∈ s, ∑ j ∈ s, v i * conj (v j) * K i j‖ := by
      dsimp only [K]
      rw [← gram_expansion, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖v i * conj (v j) * K i j‖ := by
      exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ _ := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      simp only [v, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (hC i hi j hj) (by positivity)

/-- Pair the two weighted factors with a third coefficient vector. -/
theorem cross_pairing (s : Finset ι) (t : Finset κ) (B : κ → ι → ℂ) (a : κ → ℂ)
    (f g : ι → ℂ) (C : ι → ι → ℝ)
    (hs : ∀ i ∈ s, ∀ j ∈ s, C i j = C j i)
    (hC : ∀ i ∈ s, ∀ j ∈ s, ‖∑ h ∈ t, B h i * conj (B h j)‖ ≤ C i j) :
    ‖∑ i ∈ s, f i * g i * ∑ h ∈ t, a h * B h i‖ ^ 2 ≤
      (∑ h ∈ t, ‖a h‖ ^ 2) * ∑ i ∈ s, ‖f i‖ ^ 2 * ∑ j ∈ s, C i j * ‖g j‖ ^ 2 := by
  let v := fun h => ∑ i ∈ s, f i * g i * B h i
  have he : (∑ i ∈ s, f i * g i * ∑ h ∈ t, a h * B h i) = ∑ h ∈ t, a h * v h := by
    simp only [v, Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun h _ => sum_congr rfl fun i _ => by ring
  have hnorm : ‖∑ h ∈ t, a h * v h‖ ≤ ∑ h ∈ t, ‖a h‖ * ‖v h‖ := by
    simpa only [norm_mul] using norm_sum_le t (fun h => a h * v h)
  rw [he]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    ((sum_mul_sq_le_sq_mul_sq t (fun h => ‖a h‖) (fun h => ‖v h‖)).trans
      (mul_le_mul_of_nonneg_left (cross_gram s t B f g C hs hC) (by positivity)))

end GoldbachCircleToolkit.CrossSchurKit
