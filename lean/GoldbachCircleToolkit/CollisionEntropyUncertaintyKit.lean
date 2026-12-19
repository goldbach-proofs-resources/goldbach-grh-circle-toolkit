/-
Copyright (c) 2026 zhaojianqing93. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rényi-2 Collision Entropy Multiplicative Lock

Pure-Mathlib formalization of Cauchy-Schwarz Rényi-2 collision energy and
collision entropy bounds under multiplicative convolution:
1. `renyi2_collision_mul_le_on` & `renyi2_collision_mul_le`: upper bounds on
   `∑ z, (pXY z)^2` in terms of fiber multiplicity ceiling `d_max` and
   `(∑ x, pX x^2) * (∑ y, pY y^2)`.
2. `renyi2_diagonal_lower`: multiplicative folding never decreases collision energy
   for nonnegative weights.
3. `renyi2_entropy_mul_bounds`: two-sided Rényi-2 collision entropy inequality
   `H₂(X) + H₂(Y) - log d_max ≤ H₂(XY) ≤ H₂(X) + H₂(Y)`.
-/

open scoped BigOperators
open Finset

namespace GoldbachCircleToolkit.CollisionEntropyUncertainty

/-- Multiplicative convolution weight `pXY z = ∑_{x ∈ A, y ∈ B, x * y = z} pX x * pY y`. -/
def mulConv (A B : Finset ℕ) (pX pY : ℕ → ℝ) (z : ℕ) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, if x * y = z then pX x * pY y else 0

/-- Multiplicative support image `{x * y | x ∈ A, y ∈ B}`. -/
def mulSupport (A B : Finset ℕ) : Finset ℕ :=
  (A ×ˢ B).image (fun p => p.1 * p.2)

/-- Fiber multiplicity `#{ (x, y) ∈ A × B | x * y = z }`. -/
def mulRepCount (A B : Finset ℕ) (z : ℕ) : ℕ :=
  ((A ×ˢ B).filter (fun p => p.1 * p.2 = z)).card

private lemma mulConv_eq_sum_fiber (A B : Finset ℕ) (pX pY : ℕ → ℝ) (z : ℕ) :
    mulConv A B pX pY z =
      ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 * p.2 = z), pX p.1 * pY p.2 := by
  classical
  unfold mulConv
  rw [← Finset.sum_product']
  rw [Finset.sum_filter]

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_nonneg : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs_nonneg : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hs_nonneg
    have hih := ih hs_nonneg
    nlinarith [mul_nonneg ha_nonneg hsum_nonneg]

/-- General Cauchy-Schwarz collision energy bound over any finite target set `Z : Finset ℕ`
whose elements have fiber multiplicity at most `d_max`. -/
theorem renyi2_collision_mul_le_on (A B Z : Finset ℕ) (pX pY : ℕ → ℝ) (d_max : ℕ)
    (hd : ∀ z ∈ Z, mulRepCount A B z ≤ d_max) :
    ∑ z ∈ Z, (mulConv A B pX pY z) ^ 2 ≤
      (d_max : ℝ) * (∑ x ∈ A, (pX x) ^ 2) * (∑ y ∈ B, (pY y) ^ 2) := by
  classical
  have hpoint :
      ∀ z ∈ Z, (mulConv A B pX pY z) ^ 2 ≤
        (d_max : ℝ) * ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 * p.2 = z),
          (pX p.1) ^ 2 * (pY p.2) ^ 2 := by
    intro z hz
    rw [mulConv_eq_sum_fiber]
    set Fz := (A ×ˢ B).filter (fun p => p.1 * p.2 = z)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Fz (fun _ => (1 : ℝ)) (fun p => pX p.1 * pY p.2)
    have h1 : (∑ _p ∈ Fz, (1 : ℝ) ^ 2) = (Fz.card : ℝ) := by simp
    have hcard : (Fz.card : ℝ) ≤ (d_max : ℝ) := by
      exact_mod_cast hd z hz
    have h2 : ∑ p ∈ Fz, (pX p.1 * pY p.2) ^ 2 = ∑ p ∈ Fz, (pX p.1) ^ 2 * (pY p.2) ^ 2 := by
      refine Finset.sum_congr rfl fun p _ => by ring
    have hsum_nonneg : 0 ≤ ∑ p ∈ Fz, (pX p.1) ^ 2 * (pY p.2) ^ 2 :=
      Finset.sum_nonneg fun p _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    calc
      (∑ p ∈ Fz, pX p.1 * pY p.2) ^ 2
          = (∑ p ∈ Fz, (1 : ℝ) * (pX p.1 * pY p.2)) ^ 2 := by simp
      _ ≤ (∑ _p ∈ Fz, (1 : ℝ) ^ 2) * ∑ p ∈ Fz, (pX p.1 * pY p.2) ^ 2 := hcs
      _ = (Fz.card : ℝ) * ∑ p ∈ Fz, (pX p.1) ^ 2 * (pY p.2) ^ 2 := by rw [h1, h2]
      _ ≤ (d_max : ℝ) * ∑ p ∈ Fz, (pX p.1) ^ 2 * (pY p.2) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard hsum_nonneg
  have hsum_z :
      ∑ z ∈ Z, (mulConv A B pX pY z) ^ 2 ≤
        (d_max : ℝ) * ∑ z ∈ Z, ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 * p.2 = z),
          (pX p.1) ^ 2 * (pY p.2) ^ 2 := by
    calc
      ∑ z ∈ Z, (mulConv A B pX pY z) ^ 2
          ≤ ∑ z ∈ Z, (d_max : ℝ) * ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 * p.2 = z),
              (pX p.1) ^ 2 * (pY p.2) ^ 2 := Finset.sum_le_sum hpoint
      _ = (d_max : ℝ) * ∑ z ∈ Z, ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 * p.2 = z),
              (pX p.1) ^ 2 * (pY p.2) ^ 2 := by rw [← Finset.mul_sum]
  have hfiber_le_prod :
      ∑ z ∈ Z, ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 * p.2 = z),
          (pX p.1) ^ 2 * (pY p.2) ^ 2 ≤
        ∑ p ∈ A ×ˢ B, (pX p.1) ^ 2 * (pY p.2) ^ 2 := by
    have hrew :
        ∑ z ∈ Z, ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 * p.2 = z),
            (pX p.1) ^ 2 * (pY p.2) ^ 2 =
          ∑ p ∈ A ×ˢ B,
            ((pX p.1) ^ 2 * (pY p.2) ^ 2) * ∑ z ∈ Z, if p.1 * p.2 = z then (1 : ℝ) else 0 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hpz : p.1 * p.2 = z
      · simp [hpz]
      · simp [hpz]
    rw [hrew]
    refine Finset.sum_le_sum fun p _ => ?_
    have hnonneg : 0 ≤ (pX p.1) ^ 2 * (pY p.2) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hcount_le : (∑ z ∈ Z, if p.1 * p.2 = z then (1 : ℝ) else 0) ≤ 1 := by
      by_cases hpZ : p.1 * p.2 ∈ Z
      · have hsum_ite : (∑ z ∈ Z, if p.1 * p.2 = z then (1 : ℝ) else 0) = 1 := by
          have : (∑ z ∈ Z, if z = p.1 * p.2 then (1 : ℝ) else 0) = 1 := by simp [hpZ]
          simpa [eq_comm] using this
        exact hsum_ite.le
      · have hsum_ite : (∑ z ∈ Z, if p.1 * p.2 = z then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun z hz => ?_
          have hne : p.1 * p.2 ≠ z := fun h => hpZ (h ▸ hz)
          simp [hne]
        linarith
    calc
      ((pX p.1) ^ 2 * (pY p.2) ^ 2) * ∑ z ∈ Z, (if p.1 * p.2 = z then (1 : ℝ) else 0)
          ≤ ((pX p.1) ^ 2 * (pY p.2) ^ 2) * 1 := mul_le_mul_of_nonneg_left hcount_le hnonneg
      _ = (pX p.1) ^ 2 * (pY p.2) ^ 2 := mul_one _
  have hprod_eq :
      ∑ p ∈ A ×ˢ B, (pX p.1) ^ 2 * (pY p.2) ^ 2 =
        (∑ x ∈ A, (pX x) ^ 2) * (∑ y ∈ B, (pY y) ^ 2) := by
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  calc
    ∑ z ∈ Z, (mulConv A B pX pY z) ^ 2
        ≤ (d_max : ℝ) * ∑ z ∈ Z, ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 * p.2 = z),
            (pX p.1) ^ 2 * (pY p.2) ^ 2 := hsum_z
    _ ≤ (d_max : ℝ) * ∑ p ∈ A ×ˢ B, (pX p.1) ^ 2 * (pY p.2) ^ 2 :=
          mul_le_mul_of_nonneg_left hfiber_le_prod (Nat.cast_nonneg d_max)
    _ = (d_max : ℝ) * ((∑ x ∈ A, (pX x) ^ 2) * (∑ y ∈ B, (pY y) ^ 2)) := by rw [hprod_eq]
    _ = (d_max : ℝ) * (∑ x ∈ A, (pX x) ^ 2) * (∑ y ∈ B, (pY y) ^ 2) := by ring

/-- Rényi-2 collision energy multiplicative lock on positive integers `A, B ⊂ ℕ_{>0}`:
if every nonzero product `z` has representation multiplicity `mulRepCount A B z ≤ d_max`,
then `∑ z ∈ mulSupport A B, (mulConv A B pX pY z)^2 ≤ d_max * (∑ x ∈ A, pX x^2) * (∑ y ∈ B, pY y^2)`. -/
theorem renyi2_collision_mul_le (A B : Finset ℕ) (pX pY : ℕ → ℝ) (d_max : ℕ)
    (hA : ∀ x ∈ A, 0 < x) (hB : ∀ y ∈ B, 0 < y)
    (hd : ∀ z : ℕ, z ≠ 0 → mulRepCount A B z ≤ d_max) :
    ∑ z ∈ mulSupport A B, (mulConv A B pX pY z) ^ 2 ≤
      (d_max : ℝ) * (∑ x ∈ A, (pX x) ^ 2) * (∑ y ∈ B, (pY y) ^ 2) := by
  refine renyi2_collision_mul_le_on A B (mulSupport A B) pX pY d_max ?_
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
  have hxy_mem := Finset.mem_product.mp hxy
  have hpos : 0 < x * y := Nat.mul_pos (hA x hxy_mem.1) (hB y hxy_mem.2)
  exact hd (x * y) hpos.ne'

/-- Diagonal lower bound for nonnegative weights: multiplicative folding never decreases
collision energy, `(∑ x ∈ A, pX x ^ 2) * (∑ y ∈ B, pY y ^ 2) ≤ ∑ z ∈ mulSupport A B, pXY z ^ 2`. -/
theorem renyi2_diagonal_lower (A B : Finset ℕ) (pX pY : ℕ → ℝ)
    (hpX : ∀ x ∈ A, 0 ≤ pX x) (hpY : ∀ y ∈ B, 0 ≤ pY y) :
    (∑ x ∈ A, (pX x) ^ 2) * (∑ y ∈ B, (pY y) ^ 2) ≤
      ∑ z ∈ mulSupport A B, (mulConv A B pX pY z) ^ 2 := by
  classical
  have hpoint :
      ∀ z ∈ mulSupport A B,
        ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 * p.2 = z), (pX p.1) ^ 2 * (pY p.2) ^ 2 ≤
          (mulConv A B pX pY z) ^ 2 := by
    intro z _
    rw [mulConv_eq_sum_fiber]
    have hsq_eq :
        ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 * p.2 = z), (pX p.1) ^ 2 * (pY p.2) ^ 2 =
          ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 * p.2 = z), (pX p.1 * pY p.2) ^ 2 := by
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hsq_eq]
    refine sum_sq_le_sq_sum_of_nonneg _ _ fun p hp => ?_
    have hpAB := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact mul_nonneg (hpX p.1 hpAB.1) (hpY p.2 hpAB.2)
  have hsum_z := Finset.sum_le_sum hpoint
  have hfiber_eq :
      ∑ z ∈ mulSupport A B, ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 * p.2 = z),
          (pX p.1) ^ 2 * (pY p.2) ^ 2 =
        ∑ p ∈ A ×ˢ B, (pX p.1) ^ 2 * (pY p.2) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := A ×ˢ B) (t := mulSupport A B)
      (g := fun p => p.1 * p.2) (f := fun p => (pX p.1) ^ 2 * (pY p.2) ^ 2)]
    intro p hp
    exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hprod_eq :
      ∑ p ∈ A ×ˢ B, (pX p.1) ^ 2 * (pY p.2) ^ 2 =
        (∑ x ∈ A, (pX x) ^ 2) * (∑ y ∈ B, (pY y) ^ 2) := by
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  exact (hprod_eq.symm.trans hfiber_eq.symm).trans_le hsum_z

/-- Two-sided Rényi-2 collision entropy inequality `H₂(S, p) = -Real.log (∑ x ∈ S, p x ^ 2)`:
for positive-energy nonnegative weights on `A, B ⊂ ℕ_{>0}` with multiplicity ceiling `d_max > 0`,
`H₂(A, pX) + H₂(B, pY) - Real.log d_max ≤ H₂(mulSupport A B, pXY) ≤ H₂(A, pX) + H₂(B, pY)`. -/
theorem renyi2_entropy_mul_bounds (A B : Finset ℕ) (pX pY : ℕ → ℝ) (d_max : ℕ)
    (hd_pos : 0 < d_max)
    (hA : ∀ x ∈ A, 0 < x) (hB : ∀ y ∈ B, 0 < y)
    (hpX : ∀ x ∈ A, 0 ≤ pX x) (hpY : ∀ y ∈ B, 0 ≤ pY y)
    (hEX : 0 < ∑ x ∈ A, (pX x) ^ 2) (hEY : 0 < ∑ y ∈ B, (pY y) ^ 2)
    (hd : ∀ z : ℕ, z ≠ 0 → mulRepCount A B z ≤ d_max) :
    let EX := ∑ x ∈ A, (pX x) ^ 2
    let EY := ∑ y ∈ B, (pY y) ^ 2
    let EXY := ∑ z ∈ mulSupport A B, (mulConv A B pX pY z) ^ 2
    (-Real.log EX) + (-Real.log EY) - Real.log (d_max : ℝ) ≤ -Real.log EXY ∧
      -Real.log EXY ≤ (-Real.log EX) + (-Real.log EY) := by
  intro EX EY EXY
  have hlow : EX * EY ≤ EXY := renyi2_diagonal_lower A B pX pY hpX hpY
  have hupp : EXY ≤ (d_max : ℝ) * EX * EY :=
    renyi2_collision_mul_le A B pX pY d_max hA hB hd
  have hprod_pos : 0 < EX * EY := mul_pos hEX hEY
  have hEXY_pos : 0 < EXY := lt_of_lt_of_le hprod_pos hlow
  have hdR_pos : (0 : ℝ) < (d_max : ℝ) := by exact_mod_cast hd_pos
  have hlog_low : Real.log (EX * EY) ≤ Real.log EXY :=
    Real.log_le_log hprod_pos hlow
  have hlog_upp : Real.log EXY ≤ Real.log ((d_max : ℝ) * EX * EY) :=
    Real.log_le_log hEXY_pos hupp
  have hlog_prod : Real.log (EX * EY) = Real.log EX + Real.log EY :=
    Real.log_mul hEX.ne' hEY.ne'
  have hlog_mul3 : Real.log ((d_max : ℝ) * EX * EY) =
      Real.log (d_max : ℝ) + Real.log EX + Real.log EY := by
    rw [mul_assoc, Real.log_mul hdR_pos.ne' hprod_pos.ne', hlog_prod]
    ring
  constructor
  · linarith
  · linarith

end GoldbachCircleToolkit.CollisionEntropyUncertainty
