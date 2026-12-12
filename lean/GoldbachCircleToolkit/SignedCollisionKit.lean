/-
Copyright (c) 2026 @Asaiuta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Signed collisions and positive spacings, refactored from the author's own
finite-sum arguments. `collision_variance` and `spacing_variance` give exact
gaps. `collision_delete` and `spacing_delete` charge only the positive part
of the total signed weight discarded.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GoldbachCircleToolkit.SignedCollisionKit

open Finset

variable {ι ρ : Type*}

/-- Two-sided perturbation bound. Only edges in both sets contribute. -/
theorem abs_delete [DecidableEq ι] (E D : Finset ι) (w : ι → ℝ) :
    |(∑ e ∈ E, w e) - ∑ e ∈ E \ D, w e| ≤ ∑ e ∈ E ∩ D, |w e| := by
  rw [← sum_inter_add_sum_sdiff E D w, add_sub_cancel_right]
  exact abs_sum_le_sum_abs _ _

/-- For a one-sided bound, allow cancellation before taking the positive part.
The deletion set need not be contained in the original set. -/
theorem sum_le_sdiff_add_max [DecidableEq ι] (E D : Finset ι) (w : ι → ℝ) :
    (∑ e ∈ E, w e) ≤ (∑ e ∈ E \ D, w e) + max (∑ e ∈ E ∩ D, w e) 0 := by
  rw [← sum_inter_add_sum_sdiff E D w, add_comm]
  exact add_le_add le_rfl (le_max_left _ _)

/-- Pairwise form of the variance, valid even for an empty palette. -/
theorem pairwise_variance (R : Finset ρ) (a : ρ → ℝ) :
    2 * ((R.card : ℝ) * (∑ r ∈ R, a r ^ 2) - (∑ r ∈ R, a r) ^ 2) =
      ∑ r ∈ R, ∑ s ∈ R, (a r - a s) ^ 2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul]
  ring

section Colours

variable [DecidableEq ρ] (I : Finset ι) (c : ι → ρ) (g : ι → ℝ)

/-- Ordered pairs of the same colour, including the diagonal. -/
def collisions : Finset (ι × ι) := (I ×ˢ I).filter fun e => c e.2 = c e.1

/-- Total signed weight in a single colour class. -/
noncomputable def mass (r : ρ) : ℝ := ∑ i ∈ I with c i = r, g i

/-- The colour set may contain unused colours. -/
theorem collision_energy (R : Finset ρ) (hc : ∀ i ∈ I, c i ∈ R) :
    (∑ e ∈ collisions I c, g e.1 * g e.2) = ∑ r ∈ R, mass I c g r ^ 2 := by
  calc
    _ = ∑ i ∈ I, g i * mass I c g (c i) := by
      rw [collisions, sum_filter, sum_product]
      refine sum_congr rfl fun i _ => ?_
      rw [mass, mul_sum, sum_filter]
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to hc]
      refine sum_congr rfl fun r _ => ?_
      rw [sq, mass, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [(mem_filter.mp hi).2, mass]

/-- Exact Cauchy gap without dividing by the number of colours. -/
theorem collision_variance (R : Finset ρ) (hc : ∀ i ∈ I, c i ∈ R) :
    2 * ((R.card : ℝ) * (∑ e ∈ collisions I c, g e.1 * g e.2) - (∑ i ∈ I, g i) ^ 2) =
      ∑ r ∈ R, ∑ s ∈ R, (mass I c g r - mass I c g s) ^ 2 := by
  rw [collision_energy I c g R hc, ← sum_fiberwise_of_maps_to hc g]
  exact pairwise_variance R (mass I c g)

theorem collision_cauchy (R : Finset ρ) (hc : ∀ i ∈ I, c i ∈ R) :
    (∑ i ∈ I, g i) ^ 2 ≤ (R.card : ℝ) * (∑ e ∈ collisions I c, g e.1 * g e.2) := by
  have h := collision_variance I c g R hc
  have hgap := h.ge.trans' (sum_nonneg fun r _ => sum_nonneg fun s _ => sq_nonneg _)
  linarith only [hgap]

variable [DecidableEq ι]

/-- Ordered collisions between distinct indices. -/
def offDiag : Finset (ι × ι) := (collisions I c).filter fun e => e.1 ≠ e.2

theorem split_diagonal :
    (∑ e ∈ collisions I c, g e.1 * g e.2) =
      (∑ i ∈ I, g i ^ 2) + ∑ e ∈ offDiag I c, g e.1 * g e.2 := by
  rw [← sum_filter_add_sum_filter_not (collisions I c) (fun e => e.1 = e.2)]
  refine congrArg (· + ∑ e ∈ offDiag I c, g e.1 * g e.2) ?_
  symm
  refine sum_bij (fun i _ => (i, i)) ?_ ?_ ?_ ?_
  · intro i hi
    simp [collisions, hi]
  · intro i _ j _ h
    exact (Prod.mk.inj h).1
  · rintro ⟨i, j⟩ he
    obtain ⟨h, hij⟩ := mem_filter.mp he
    exact ⟨i, (mem_product.mp (mem_filter.mp h).1).1, Prod.ext rfl hij⟩
  · exact fun _ _ => sq _

/-- Delete any ordered off-diagonal edges, without requiring symmetry of `D`. -/
theorem collision_delete (R : Finset ρ) (hc : ∀ i ∈ I, c i ∈ R) (D : Finset (ι × ι)) :
    (∑ i ∈ I, g i) ^ 2 ≤ (R.card : ℝ) * ((∑ i ∈ I, g i ^ 2) +
      ((∑ e ∈ offDiag I c \ D, g e.1 * g e.2) + max (∑ e ∈ offDiag I c ∩ D, g e.1 * g e.2) 0)) := by
  refine (collision_cauchy I c g R hc).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [split_diagonal]
  exact add_le_add le_rfl (sum_le_sdiff_add_max (offDiag I c) D (fun e => g e.1 * g e.2))

end Colours

section Residues

variable (I : Finset ℕ) (g : ℕ → ℝ) {p : ℕ}

/-- The residue partition for any positive modulus. -/
theorem residue_cauchy (hp : 0 < p) :
    (∑ i ∈ I, g i) ^ 2 ≤ (p : ℝ) * (∑ e ∈ collisions I (fun i => Nat.mod i p), g e.1 * g e.2) := by
  simpa only [card_range] using collision_cauchy I (fun i => Nat.mod i p) g (range p)
    (fun i _ => mem_range.mpr (Nat.mod_lt i hp))

/-- Choose the increasing orientation of each pair in the same residue class. -/
def forward (p : ℕ) : Finset (ℕ × ℕ) :=
  (offDiag I (fun i => Nat.mod i p)).filter fun e => e.1 < e.2

theorem mem_forward {i j : ℕ} :
    (i, j) ∈ forward I p ↔ i ∈ I ∧ j ∈ I ∧ i < j ∧ p ∣ j - i := by
  simp only [forward, offDiag, collisions, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨⟨hi, hj⟩, hmod⟩, _⟩, hlt⟩
    exact ⟨hi, hj, hlt, (Nat.modEq_iff_dvd' hlt.le).mp hmod.symm⟩
  · rintro ⟨hi, hj, hlt, hd⟩
    exact ⟨⟨⟨⟨hi, hj⟩, ((Nat.modEq_iff_dvd' hlt.le).mpr hd).symm⟩, hlt.ne⟩, hlt⟩

/-- Pair opposite orientations before deleting positive spacings. -/
theorem offDiag_eq_twice_forward (p : ℕ) :
    (∑ e ∈ offDiag I (fun i => Nat.mod i p), g e.1 * g e.2) =
      2 * ∑ e ∈ forward I p, g e.1 * g e.2 := by
  rw [two_mul, ← sum_filter_add_sum_filter_not (offDiag I (fun i => Nat.mod i p))
    (fun e => e.1 < e.2)]
  refine congrArg ((∑ e ∈ forward I p, g e.1 * g e.2) + ·) ?_
  refine sum_equiv (Equiv.prodComm ℕ ℕ) ?_ (fun _ _ => mul_comm _ _)
  rintro ⟨i, j⟩
  simp only [forward, offDiag, collisions, mem_filter, mem_product, Equiv.prodComm_apply,
    Prod.fst_swap, Prod.snd_swap]
  constructor
  · rintro ⟨⟨⟨⟨hi, hj⟩, hm⟩, hne⟩, h⟩
    exact ⟨⟨⟨⟨hj, hi⟩, hm.symm⟩, hne.symm⟩, lt_of_le_of_ne (le_of_not_gt h) hne.symm⟩
  · rintro ⟨⟨⟨⟨hj, hi⟩, hm⟩, hne⟩, h⟩
    exact ⟨⟨⟨⟨hi, hj⟩, hm.symm⟩, hne.symm⟩, not_lt.mpr h.le⟩

/-- Exact positive-spacing identity with the full residue variance. -/
theorem spacing_variance (hp : 0 < p) :
    2 * ((p : ℝ) * ((∑ i ∈ I, g i ^ 2) + 2 * (∑ e ∈ forward I p, g e.1 * g e.2)) -
      (∑ i ∈ I, g i) ^ 2) = ∑ r ∈ range p, ∑ s ∈ range p,
        (mass I (fun i => Nat.mod i p) g r - mass I (fun i => Nat.mod i p) g s) ^ 2 := by
  have h := collision_variance I (fun i => Nat.mod i p) g (range p)
    (fun i _ => mem_range.mpr (Nat.mod_lt i hp))
  rw [card_range, split_diagonal, offDiag_eq_twice_forward] at h
  exact h

/-- Removing positive spacings with nonpositive total weight incurs no penalty. -/
theorem spacing_delete (hp : 0 < p) (D : Finset (ℕ × ℕ)) :
    (∑ i ∈ I, g i) ^ 2 ≤ (p : ℝ) * ((∑ i ∈ I, g i ^ 2) +
      2 * ((∑ e ∈ forward I p \ D, g e.1 * g e.2) + max (∑ e ∈ forward I p ∩ D, g e.1 * g e.2) 0)) := by
  refine (residue_cauchy I g hp).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [split_diagonal, offDiag_eq_twice_forward]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sdiff_add_max (forward I p) D (fun e => g e.1 * g e.2)) zero_le_two)

end Residues

end GoldbachCircleToolkit.SignedCollisionKit
