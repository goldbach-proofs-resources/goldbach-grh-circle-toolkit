/-
Copyright (c) 2026 AstrumNya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

short_divisor_energy bounds the second moment of short reciprocal residue sums.
Original contribution by AstrumNya.
-/
import Mathlib

open Finset

noncomputable section

namespace GoldbachCircleToolkit.ShortDivisorEnergyKit

def reciprocalMass (q : ℕ) : ℝ :=
  ∑ r ∈ Ioo 0 q, (r : ℝ)⁻¹

/-- Reciprocal distance to the nearest integer, defined as zero at an integer. -/
def residueWeight (q a : ℕ) : ℝ :=
  (q : ℝ) / (min (a % q) (q - a % q) : ℕ)

theorem residueWeight_nonneg (q a : ℕ) : 0 ≤ residueWeight q a := by
  unfold residueWeight
  positivity

private theorem reflection_mass {q : ℕ} :
    (∑ r ∈ Ioo 0 q, ((q - r : ℕ) : ℝ)⁻¹) = reciprocalMass q := by
  classical
  unfold reciprocalMass
  refine Finset.sum_bij (fun r _ => q - r) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    have h := mem_Ioo.mp hr
    exact mem_Ioo.mpr ⟨by omega, by omega⟩
  · intro a ha b hb he
    obtain ⟨_, hab⟩ := mem_Ioo.mp ha
    obtain ⟨_, hbb⟩ := mem_Ioo.mp hb
    omega
  · intro r hr
    obtain ⟨hpos, hlt⟩ := mem_Ioo.mp hr
    exact ⟨q - r, mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩

theorem full_residue_bound {q : ℕ} (hq : 0 < q) :
    (∑ r ∈ range q, residueWeight q r) ≤ 2 * q * reciprocalMass q := by
  classical
  have split : range q = insert 0 (Ioo 0 q) := by
    ext r
    simp only [mem_range, mem_insert, mem_Ioo]
    omega
  rw [split, Finset.sum_insert (by simp), show residueWeight q 0 = 0 by simp [residueWeight],
    zero_add]
  calc
    _ ≤ ∑ r ∈ Ioo 0 q, (q : ℝ) * ((r : ℝ)⁻¹ + ((q - r : ℕ) : ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro r hr
      have h := mem_Ioo.mp hr
      rw [residueWeight, Nat.mod_eq_of_lt h.2, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
      rcases le_total r (q - r) with hh | hh
      · rw [min_eq_left hh]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right hh]
        exact le_add_of_nonneg_left (by positivity)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, reflection_mass, ← reciprocalMass]
      ring

private theorem sum_mod_coprime (q a : ℕ) (f : ℕ → ℝ) (ha : q.Coprime a) :
    (∑ r ∈ range q, f (a * r % q)) = ∑ r ∈ range q, f r := by
  classical
  by_cases hq : 0 < q
  · refine Finset.sum_bij (fun r _ => a * r % q) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r _
      exact mem_range.mpr (Nat.mod_lt _ hq)
    · intro r hr s hs he
      have heq := Nat.ModEq.cancel_left_of_coprime ha (show a * r ≡ a * s [MOD q] from he)
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hr),
        Nat.mod_eq_of_lt (mem_range.mp hs)] using heq
    · have hinj : Set.InjOn (fun r => a * r % q) (range q : Set ℕ) := by
        intro r hr s hs he
        have h := Nat.ModEq.cancel_left_of_coprime ha (show a * r ≡ a * s [MOD q] from he)
        change r ∈ range q at hr
        change s ∈ range q at hs
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hr),
          Nat.mod_eq_of_lt (mem_range.mp hs)] using h
      have himage : (range q).image (fun r => a * r % q) = range q := by
        apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_image_of_injOn hinj])
        intro r hr
        obtain ⟨s, _, rfl⟩ := mem_image.mp hr
        exact mem_range.mpr (Nat.mod_lt _ hq)
      intro r hr
      obtain ⟨s, hs, hsr⟩ := mem_image.mp (himage ▸ hr)
      exact ⟨s, hs, hsr⟩
  · have : q = 0 := by omega
    subst q
    simp

theorem row_bound {q a D : ℕ} (ha : q.Coprime a) (hD : D < q) :
    (∑ d ∈ Icc 1 D, residueWeight q (a * d)) ≤ 2 * q * reciprocalMass q := by
  calc
    _ ≤ ∑ d ∈ range q, residueWeight q (a * d) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact mem_range.mpr ((mem_Icc.mp hd).2.trans_lt hD)
      · intro d _ _
        exact residueWeight_nonneg q (a * d)
    _ = ∑ d ∈ range q, residueWeight q d := by
      have h (d : ℕ) : residueWeight q (a * d) = residueWeight q (a * d % q) := by
        simp only [residueWeight, Nat.mod_mod]
      simp_rw [h]
      exact sum_mod_coprime q a (residueWeight q) ha
    _ ≤ _ := full_residue_bound (by omega)

private theorem periodic_sum (g r : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ range (g * r), f (a % r)) = (g : ℝ) * ∑ a ∈ range r, f a := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    rw [mul_comm g r, Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp ha)]

theorem column_bound {q d : ℕ} (hq : 0 < q) :
    (∑ a ∈ (range q).filter (fun a => q.Coprime a), residueWeight q (a * d)) ≤
      2 * q * reciprocalMass q := by
  classical
  let g := q.gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hq
  let r := q / g
  let t := d / g
  have hqr : g * r = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q d)
  have hdt : g * t = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right q d)
  have hcop : r.Coprime t := Nat.coprime_div_gcd_div_gcd hg
  have hr : 0 < r := Nat.pos_of_mul_pos_left (show 0 < g * r by simpa only [hqr] using hq)
  have hrq : r ≤ q := Nat.div_le_self _ _
  have hw (a : ℕ) : residueWeight q (a * d) = residueWeight r (a * t % r) := by
    have hdq : (a * d) % q = g * (a * t % r) := by
      rw [← hqr, ← hdt, mul_left_comm a g, Nat.mul_mod_mul_left]
    simp only [residueWeight, hdq, Nat.mod_mod]
    rw [← hqr, ← Nat.mul_sub, Nat.mul_min_mul_left, Nat.cast_mul, Nat.cast_mul]
    exact mul_div_mul_left _ _ (by exact_mod_cast (Nat.ne_of_gt hg))
  calc
    _ ≤ ∑ a ∈ range q, residueWeight q (a * d) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro a _ _
      exact residueWeight_nonneg q (a * d)
    _ = ∑ a ∈ range q, residueWeight r (t * (a % r) % r) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hw, mul_comm a t, Nat.mul_mod_mod]
    _ = (g : ℝ) * ∑ a ∈ range r, residueWeight r (t * a % r) := by
      rw [← hqr]
      exact periodic_sum g r (fun n => residueWeight r (t * n % r))
    _ = (g : ℝ) * ∑ a ∈ range r, residueWeight r a := by
      rw [sum_mod_coprime r t (residueWeight r) hcop]
    _ ≤ (g : ℝ) * (2 * r * reciprocalMass r) := by gcongr; exact full_residue_bound hr
    _ = 2 * q * reciprocalMass r := by
      have hh : (g : ℝ) * r = q := by exact_mod_cast hqr
      calc
        _ = 2 * ((g : ℝ) * r) * reciprocalMass r := by ring
        _ = _ := by rw [hh]
    _ ≤ _ := by
      gcongr
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun a ha => mem_Ioo.mpr ⟨(mem_Ioo.mp ha).1, (mem_Ioo.mp ha).2.trans_le hrq⟩)
        (fun a _ _ => by positivity)

/-- Sum the squared short divisor sums over the reduced residues. -/
theorem short_divisor_energy {q D : ℕ} (hD : D < q) :
    (∑ a ∈ (range q).filter (fun a => q.Coprime a),
      (∑ d ∈ Icc 1 D, residueWeight q (a * d)) ^ 2) ≤
      (D : ℝ) * (2 * q * reciprocalMass q) ^ 2 := by
  classical
  let A := (range q).filter (fun a => q.Coprime a)
  let C := 2 * (q : ℝ) * reciprocalMass q
  change (∑ a ∈ A, (∑ d ∈ Icc 1 D, residueWeight q (a * d)) ^ 2) ≤ (D : ℝ) * C ^ 2
  have hMass : 0 ≤ reciprocalMass q := by
    unfold reciprocalMass
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hC : 0 ≤ C := mul_nonneg (by positivity) hMass
  have hcount : (Icc 1 D).card = D := by rw [Nat.card_Icc]; omega
  calc
    _ ≤ ∑ a ∈ A, C * ∑ d ∈ Icc 1 D, residueWeight q (a * d) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (row_bound (mem_filter.mp ha).2 hD)
        (Finset.sum_nonneg fun d _ => residueWeight_nonneg q (a * d))
    _ = C * ∑ d ∈ Icc 1 D, ∑ a ∈ A, residueWeight q (a * d) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ C * ∑ _ ∈ Icc 1 D, C := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact Finset.sum_le_sum fun _ _ => column_bound (by omega)
    _ = _ := by
      simp only [Finset.sum_const, hcount, nsmul_eq_mul]
      ring

end GoldbachCircleToolkit.ShortDivisorEnergyKit
