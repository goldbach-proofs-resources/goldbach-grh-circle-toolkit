/-
Copyright (c) 2026 AstrumNya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

log_den_lcm_mul_reciprocals computes the log of a reduced denominator
as the exact von Mangoldt mass of a finite subset of (M, 2*M + 1].
The proof uses prime powers in the least common multiple and coprime denominators.
Original formalization by AstrumNya. Only the standard axioms are used.
-/
import Mathlib

namespace GoldbachCircleToolkit.ReciprocalMangoldtKit

open Finset ArithmeticFunction
open scoped ArithmeticFunction

def entry (M n : ℕ) : ℚ := (M.lcmUpto : ℚ) / n

/-- Every prime divisor of n clears the reduced denominator in this range. -/
theorem den_dvd_prime {M n p : ℕ} (hn : 0 < n) (hu : n ≤ 2 * M + 1)
    (hp : p.Prime) (hd : p ∣ n) : (entry M n).den ∣ p := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have h2 : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp.two_le
  have hkm : k ∣ M.lcmUpto := by
    exact Finset.dvd_lcm (f := id) (mem_Icc.mpr (show 1 ≤ k ∧ k ≤ M by omega))
  obtain ⟨b, hb⟩ := hkm
  have hq : entry M (p * k) = (b : ℚ) / p := by
    have : (0 : ℚ) < k := by exact_mod_cast hk
    have : (0 : ℚ) < p := by exact_mod_cast hp.pos
    rw [entry, hb, Nat.cast_mul, Nat.cast_mul]
    field_simp
  rw [hq]
  have h := Rat.den_dvd (b : ℤ) p
  simpa only [Rat.divInt_eq_div, Int.cast_natCast, Int.natCast_dvd_natCast] using h

/-- A prime power just beyond the cutoff contributes exactly its base prime. -/
theorem value_pow {M p : ℕ} (hM : 0 < M) (hp : p.Prime) (k : ℕ)
    (hl : M < p ^ (k + 1)) (hu : p ^ (k + 1) ≤ 2 * M + 1) :
    (entry M (p ^ (k + 1))).den = p := by
  have hn := pow_pos hp.pos (k + 1)
  refine (hp.eq_one_or_self_of_dvd _ (den_dvd_prime hn hu hp (dvd_pow_self _ (by omega)))).resolve_left ?_
  rw [entry, Rat.den_div_natCast_eq_one_iff _ _ hn.ne',
      hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _), Nat.factorization_lcmUpto M hp]
  exact not_le.mpr (Nat.log_lt_of_lt_pow hM.ne' hl)

/-- Two distinct prime factors force the reduced denominator to be one. -/
theorem value_other {M n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 2 * M + 1) (h : ¬ IsPrimePow n) :
    (entry M n).den = 1 := by
  obtain ⟨p,hp,q,hq,hpq⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hn).mp h
  have h1 := Nat.prime_of_mem_primeFactors hp
  have h2 := Nat.prime_of_mem_primeFactors hq
  have h3 := den_dvd_prime (by omega : 0 < n) hu h1 (Nat.dvd_of_mem_primeFactors hp)
  have h4 := den_dvd_prime (by omega : 0 < n) hu h2 (Nat.dvd_of_mem_primeFactors hq)
  exact (h1.eq_one_or_self_of_dvd _ h3).resolve_right (fun he =>
    hpq ((Nat.prime_dvd_prime_iff_eq h1 h2).mp (he ▸ h4)))

/-- One term contributes exactly its von Mangoldt value. -/
theorem entry_log {M n : ℕ} (hM : 0 < M) (hl : M < n) (hu : n ≤ 2 * M + 1) :
    Real.log ((entry M n).den : ℝ) = Λ n := by
  by_cases h : IsPrimePow n
  · obtain ⟨p,k,hp,rfl⟩ := (isPrimePow_iff_pow_succ _).mp h
    have hp' := Nat.prime_iff.mpr hp
    rw [value_pow hM hp' k hl hu, vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp']
  · rw [value_other (by omega) hu h, Nat.cast_one, Real.log_one, vonMangoldt_apply, ite_eq_right (fun h' => (h h').elim)]

/-- The interval cannot contain two different powers of the same prime. -/
theorem disjoint {M n m : ℕ} (hM : 0 < M)
    (hn : M < n ∧ n ≤ 2 * M + 1) (hm : M < m ∧ m ≤ 2 * M + 1) (hne : n ≠ m) :
    Nat.Coprime (entry M n).den (entry M m).den := by
  by_cases h1 : IsPrimePow n
  case neg => rw [value_other (by omega) hn.2 h1]; exact Nat.coprime_one_left _
  by_cases h2 : IsPrimePow m
  case neg => rw [value_other (by omega) hm.2 h2]; exact Nat.coprime_one_right _
  obtain ⟨p,k,hp,rfl⟩ := (isPrimePow_iff_pow_succ _).mp h1
  obtain ⟨q,l,hq,rfl⟩ := (isPrimePow_iff_pow_succ _).mp h2
  have hp' := Nat.prime_iff.mpr hp
  have hq' := Nat.prime_iff.mpr hq
  rw [value_pow hM hp' k hn.1 hn.2, value_pow hM hq' l hm.1 hm.2,
      Nat.coprime_primes hp' hq']
  rintro rfl
  rcases le_total k l with h|h
  · have hd : p ^ (k + 1) ∣ p ^ (l + 1) := pow_dvd_pow p (by omega)
    exact hne (Nat.eq_of_dvd_of_lt_two_mul (by omega : p ^ (l + 1) ≠ 0) hd (by omega)).symm
  · have hd : p ^ (l + 1) ∣ p ^ (k + 1) := pow_dvd_pow p (by omega)
    exact hne (Nat.eq_of_dvd_of_lt_two_mul (by omega : p ^ (k + 1) ≠ 0) hd (by omega))

/-- Adding rationals with coprime denominators multiplies their denominators. -/
theorem add_reduced {x y : ℚ} (h : x.den.Coprime y.den) :
    (x + y).den = x.den * y.den := by
  refine Nat.dvd_antisymm (Rat.add_den_dvd _ _) (h.mul_dvd_of_dvd_of_dvd ?_ ?_)
  · apply h.dvd_of_dvd_mul_right
    simpa only [add_sub_cancel_right] using Rat.sub_den_dvd (x + y) y
  · apply h.symm.dvd_of_dvd_mul_right
    simpa only [add_sub_cancel_left] using Rat.sub_den_dvd (x + y) x

/-- No cancellation of denominators occurs in the sum over the given subset. -/
theorem sum_reduced {M : ℕ} (hM : 0 < M) (s : Finset ℕ)
    (hs : ∀ n ∈ s, M < n ∧ n ≤ 2 * M + 1) :
    (∑ n ∈ s, entry M n).den = ∏ n ∈ s, (entry M n).den := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h0 : ∀ n ∈ s, M < n ∧ n ≤ 2 * M + 1 := fun n hn => hs n (mem_insert_of_mem hn)
    have h1 := ih h0
    rw [sum_insert ha, prod_insert ha, add_reduced, h1]
    rw [h1, Nat.coprime_prod_right_iff]
    exact fun n hn => disjoint hM (hs a (mem_insert_self a s)) (h0 n hn)
      (fun h => ha (h.symm ▸ hn))

/-- Recover the exact von Mangoldt sum from the reduced denominator. -/
theorem log_den_lcm_mul_reciprocals {M : ℕ} (hM : 0 < M) (s : Finset ℕ)
    (hs : ∀ n ∈ s, M < n ∧ n ≤ 2 * M + 1) :
    Real.log (((∑ n ∈ s, (M.lcmUpto : ℚ) / n).den : ℕ) : ℝ) =
      ∑ n ∈ s, Λ n := by
  change Real.log ((∑ n ∈ s, entry M n).den : ℝ) = _
  rw [sum_reduced hM s hs, Nat.cast_prod, Real.log_prod]
  · exact sum_congr rfl fun n hn => entry_log hM (hs n hn).1 (hs n hn).2
  · exact fun n _ => by exact_mod_cast (entry M n).den_ne_zero

end GoldbachCircleToolkit.ReciprocalMangoldtKit
