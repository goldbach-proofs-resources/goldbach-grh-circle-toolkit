/-
Copyright (c) 2026 TBBnozomi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.PrimeRowCutoffKit

namespace GoldbachCircleToolkit.PrimeRowCutoff
open Finset

/-- Fixed estimates for sums of characters over primes give a bound with
independent cutoffs and independently chosen coprimality restrictions.
Unit norm bounds suffice for the trailing intervals. -/
theorem characterRowsDemo {ι : Type*} {q : ℕ} (χ : ι → DirichletCharacter ℂ q)
    (s : Finset ι) (Y D w : ℕ) (X b : ι → ℕ)
    (hy : 1 ≤ Y) (hw : 0 < w)
    (hx : ∀ i ∈ s, Y ≤ X i ∧ X i ≤ Y + D) (hb : ∀ i ∈ s, 0 < b i)
    {B : ℝ} (fixed : ∀ j ∈ Icc 1 (D / w),
      ∑ i ∈ s, ‖∑ p ∈ (Ioc Y (Y + w * j)).filter Nat.Prime, χ i (p : ZMod q)‖ ≤ B) :
    (∑ i ∈ s, ‖∑ p ∈ ((Ioc Y (X i)).filter Nat.Prime).filter
          (fun p => p.Coprime (b i)), χ i (p : ZMod q)‖) ≤
      (D / w : ℕ) * B + (s.card : ℝ) * (w - 1 : ℕ) +
        ∑ i ∈ s, Real.log (b i) / Real.log ((Y : ℝ) + 1) := by
  let f (i : ι) (p : ℕ) := χ i (p : ZMod q)
  have hgrid (j : ℕ) (hj : j ∈ Icc 1 (D / w)) :
      ∑ i ∈ s.filter (fun i => Y + w * j ≤ X i),
        ‖row Nat.Prime Y (Y + w * j) (f i)‖ ≤ B :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => norm_nonneg _)).trans (fixed j hj)
  have htail (t : Finset (ι × ℕ)) (_ : t ⊆ s ×ˢ ((Ioc Y (Y + D)).filter Nat.Prime))
      (ht : t.card ≤ s.card * (w - 1)) :
      ∑ z ∈ t, ‖f z.1 z.2‖ ≤ (s.card : ℝ) * (w - 1 : ℕ) := by
    calc
      _ ≤ ∑ _z ∈ t, (1 : ℝ) := sum_le_sum fun z _ => DirichletCharacter.norm_le_one (χ z.1) _
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast ht
  have h := moving_coprime_primes_le s Y D w X b f (fun _ => 1) hw hx hb
    (fun _ _ => zero_le_one) (fun i _ p _ => DirichletCharacter.norm_le_one (χ i) _)
    hgrid htail
  simpa only [f, max_eq_right (show 2 ≤ Y + 1 by omega), Nat.cast_add, Nat.cast_one, mul_one] using h

end GoldbachCircleToolkit.PrimeRowCutoff
