import GoldbachCircleToolkit.PrimeProductRatioFibersKit
import GoldbachCircleToolkit.SumBiUnionBoundKit

/-!
# Weighted rational bands from local mass bounds

SPDX-License-Identifier: Apache-2.0

A band `|center a - n*t| ≤ W` is contained in a window about
`center a / n` with radius `W / n + 1`. Summing local mass bounds over
the centers and positive denominators therefore charges the widths by
the sum of the reciprocal denominators. The additive error in the local
bound is charged once per center and denominator.
-/

open Finset
open scoped BigOperators Classical

namespace GoldbachCircleToolkit.WeightedRationalBand

open PrimeProductRatioFibers

/-- A point in a scaled band lies in a window about the divided center. -/
theorem gap_div_le (s n t W : ℕ) (hn : 0 < n)
    (h : max s (n*t)-min s (n*t) ≤ W) : max (s/n) t-min (s/n) t ≤ W/n+1 := by
  have hs : s ≤ n*t+W := by omega
  have ht : n*t ≤ s+W := by omega
  have hl := Nat.div_le_div_right (c := n) hs
  rw [Nat.add_comm (n*t) W,Nat.add_div_of_dvd_left (dvd_mul_right n t),Nat.mul_div_cancel_left t hn] at hl
  have hu := Nat.div_le_div_right (c := n) ht
  rw [Nat.mul_div_cancel_left t hn] at hu
  have hu' := hu.trans (Nat.add_div_le_div_add_div_add_one s W n)
  omega

/-- A union of bands with arbitrary centers and with denominators from `D`.
An affine offset can be included in `center`. -/
def affineBand (A D : Finset ℕ) (center : ℕ → ℕ) (W t : ℕ) : Prop :=
  ∃ a ∈ A, ∃ n ∈ D, max (center a) (n*t)-min (center a) (n*t) ≤ W

/-- Local bounds of the form `C*(2*H+1)+E` imply a weighted bound over the union
of scaled bands. The width term is weighted by `∑ n ∈ D, 1/n`. -/
theorem sum_affineBand_le (S A D : Finset ℕ) (center : ℕ → ℕ) (W : ℕ)
    (w : ℕ → ℝ) (C E : ℝ) (hC : 0 ≤ C) (hw : ∀ t, 0 ≤ w t)
    (hD : ∀ n ∈ D, 0 < n)
    (hlocal : ∀ c H : ℕ,
      (∑ t ∈ S.filter (fun t => max c t-min c t ≤ H), w t) ≤ C*(2*(H : ℝ)+1)+E) :
    (∑ t ∈ S.filter (affineBand A D center W), w t) ≤
      (A.card : ℝ)*(2*C*W*(∑ n ∈ D, 1/(n : ℝ))+(D.card : ℝ)*(3*C+E)) := by
  let I := A ×ˢ D
  let F := fun (i : ℕ × ℕ) => S.filter (fun t =>
    max (center i.1/i.2) t-min (center i.1/i.2) t ≤ W/i.2+1)
  have hsub : S.filter (affineBand A D center W) ⊆ I.biUnion F := by
    intro t ht
    obtain ⟨htS,a,ha,n,hn,h⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨(a,n),mem_product.mpr ⟨ha,hn⟩,
      mem_filter.mpr ⟨htS,gap_div_le (center a) n t W (hD n hn) h⟩⟩
  have hblock (i : ℕ × ℕ) (hi : i ∈ I) :
      (∑ t ∈ F i, w t) ≤ 2*C*W*(1/(i.2 : ℝ))+(3*C+E) := by
    have hn : (0 : ℝ) < i.2 := by exact_mod_cast hD i.2 (mem_product.mp hi).2
    have hd : ((W/i.2 : ℕ) : ℝ) ≤ (W : ℝ)/(i.2 : ℝ) := by
      apply (le_div_iff₀ hn).mpr
      exact_mod_cast Nat.div_mul_le_self W i.2
    refine (hlocal (center i.1/i.2) (W/i.2+1)).trans ?_
    push_cast
    calc
      _ ≤ C*(2*((W : ℝ)/(i.2 : ℝ)+1)+1)+E := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ∑ i ∈ I, ∑ t ∈ F i, w t := (sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hw t)).trans
      (GoldbachCircleToolkit.SumBiUnionBound.sum_biUnion_le_of_nonneg I F w hw)
    _ ≤ ∑ i ∈ I, (2*C*W*(1/(i.2 : ℝ))+(3*C+E)) := sum_le_sum hblock
    _ = _ := by
      rw [sum_product]
      simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
      ring

/-- The special case with positive multipliers at most `M` and center `m*q`. -/
theorem sum_ratioBand_le (S : Finset ℕ) (q M W : ℕ) (w : ℕ → ℝ) (C E : ℝ)
    (hC : 0 ≤ C) (hw : ∀ t, 0 ≤ w t)
    (hlocal : ∀ c H : ℕ,
      (∑ t ∈ S.filter (fun t => max c t-min c t ≤ H), w t) ≤ C*(2*(H : ℝ)+1)+E) :
    (∑ t ∈ S.filter (ratioBand M W q), w t) ≤
      (M : ℝ)*(2*C*W*(∑ n ∈ Icc 1 M, 1/(n : ℝ))+(M : ℝ)*(3*C+E)) := by
  have h := sum_affineBand_le S (Icc 1 M) (Icc 1 M) (fun m => m*q) W w C E hC hw
    (fun _ hn => (mem_Icc.mp hn).1) hlocal
  have hset : S.filter (affineBand (Icc 1 M) (Icc 1 M) (fun m => m*q) W) =
      S.filter (ratioBand M W q) := by
    ext t
    simp only [mem_filter,affineBand,ratioBand]
  rw [hset] at h
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using h

/-- A left mass bound lifts the single-fiber estimate to a bilinear sum.
The two weight functions and the two support sets may differ. -/
theorem sum_pair_ratioBand_le (S T : Finset ℕ) (M W : ℕ) (u w : ℕ → ℝ) (A C E : ℝ)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hu : ∀ q ∈ S, 0 ≤ u q) (hw : ∀ t, 0 ≤ w t)
    (hA : (∑ q ∈ S, u q) ≤ A)
    (hlocal : ∀ c H : ℕ,
      (∑ t ∈ T.filter (fun t => max c t-min c t ≤ H), w t) ≤ C*(2*(H : ℝ)+1)+E) :
    (∑ q ∈ S, ∑ t ∈ T.filter (ratioBand M W q), u q*w t) ≤
      A*((M : ℝ)*(2*C*W*(∑ n ∈ Icc 1 M, 1/(n : ℝ))+(M : ℝ)*(3*C+E))) := by
  let B := (M : ℝ)*(2*C*W*(∑ n ∈ Icc 1 M, 1/(n : ℝ))+(M : ℝ)*(3*C+E))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  calc
    _ ≤ ∑ q ∈ S, u q*B := by
      apply sum_le_sum
      intro q hq
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_ratioBand_le T q M W w C E hC hw hlocal) (hu q hq)
    _ = (∑ q ∈ S, u q)*B := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hA hB

end GoldbachCircleToolkit.WeightedRationalBand
