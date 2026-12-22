/-
Copyright (c) 2026 hongwei-2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.MobiusDivisorBlockKit

/-! Exact prime-pair profiles inside a truncated logarithmic divisor block.
The intermediate interval has weight log(p), rather than log(n). -/
open Finset
open scoped Classical

namespace GoldbachCircleToolkit.MobiusPrimePairBlock
open MobiusDivisorBlock

theorem partialBlock_factor (Z s t b : ℕ)
    (hc : s.Coprime t) (hb : b ∈ t.divisors) :
    partialBlock Z s t b = (ArithmeticFunction.moebius b : ℝ) *
      ∑ u ∈ s.divisors, if u*b ≤ Z then
        (ArithmeticFunction.moebius u : ℝ) *
          Real.log (((s/u)*(t/b) : ℕ) : ℝ) else 0 := by
  unfold partialBlock
  rw [mul_sum]
  apply sum_congr rfl
  intro u hu
  have hus := Nat.dvd_of_mem_divisors hu
  have hbt := Nat.dvd_of_mem_divisors hb
  have hmu : (ArithmeticFunction.moebius (u*b) : ℝ) =
      (ArithmeticFunction.moebius u : ℝ) * (ArithmeticFunction.moebius b : ℝ) := by
    exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      ((hc.coprime_dvd_left hus).coprime_dvd_right hbt)
  rw [quotient_product s t u b hus hbt
    (Nat.pos_of_mem_divisors hu) (Nat.pos_of_mem_divisors hb), hmu]
  split_ifs <;> ring

theorem prime_pair_four_terms (Z p q t b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p.Coprime q) (hc : (p*q).Coprime t) (hb : b ∈ t.divisors) :
    partialBlock Z (p*q) t b = (ArithmeticFunction.moebius b : ℝ) *
      ((if b ≤ Z then Real.log (((p*q)*(t/b) : ℕ) : ℝ) else 0) -
       (if p*b ≤ Z then Real.log ((q*(t/b) : ℕ) : ℝ) else 0) -
       (if q*b ≤ Z then Real.log ((p*(t/b) : ℕ) : ℝ) else 0) +
       (if (p*q)*b ≤ Z then Real.log ((t/b : ℕ) : ℝ) else 0)) := by
  rw [partialBlock_factor Z (p*q) t b hc hb,
    sum_divisors_coprime p q hpq, hp.divisors, hq.divisors]
  have hmu : ArithmeticFunction.moebius (p*q) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hpq,
      ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_prime hq]
    norm_num
  have hpd : (p*q)/p = q := Nat.mul_div_cancel_left q hp.pos
  have hqd : (p*q)/q = p := Nat.mul_div_cancel p hq.pos
  have hpqd : (p*q)/(p*q) = 1 := Nat.div_self (Nat.mul_pos hp.pos hq.pos)
  simp only [sum_insert, mem_singleton, hp.ne_one.symm, hq.ne_one.symm,
    not_false_eq_true, sum_singleton, one_mul, mul_one, Nat.div_one, hpd, hqd, hpqd,
    ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
    ArithmeticFunction.moebius_apply_prime hq, hmu, Int.cast_one, Int.cast_neg, neg_mul]
  split_ifs <;> ring

theorem partialBlock_lower (Z p q t b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p.Coprime q) (hle : p ≤ q)
    (hc : (p*q).Coprime t) (hb : b ∈ t.divisors) (hbZ : b ≤ Z) (hZp : Z < p*b) :
    partialBlock Z (p*q) t b = (ArithmeticFunction.moebius b : ℝ) *
      Real.log (((p*q)*(t/b) : ℕ) : ℝ) := by
  have hZq : Z < q*b := hZp.trans_le (Nat.mul_le_mul_right b hle)
  have hZpq : Z < (p*q)*b := by nlinarith [hq.two_le]
  rw [prime_pair_four_terms Z p q t b hp hq hpq hc hb]
  simp only [hbZ, not_le.mpr hZp, not_le.mpr hZq, not_le.mpr hZpq,
    ite_true, ite_false, sub_zero, add_zero]

theorem partialBlock_middle (Z p q t b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p.Coprime q) (ht : 0 < t) (hc : (p*q).Coprime t)
    (hb : b ∈ t.divisors) (hpZ : p*b ≤ Z) (hZq : Z < q*b) :
    partialBlock Z (p*q) t b = (ArithmeticFunction.moebius b : ℝ) * Real.log (p : ℝ) := by
  have hbp := Nat.pos_of_mem_divisors hb
  have hbZ : b ≤ Z := by nlinarith [hp.two_le]
  have hZpq : Z < (p*q)*b := by nlinarith [hp.two_le]
  have hm : 0 < t/b := Nat.div_pos (Nat.le_of_dvd ht (Nat.dvd_of_mem_divisors hb)) hbp
  rw [prime_pair_four_terms Z p q t b hp hq hpq hc hb]
  simp only [hbZ, hpZ, not_le.mpr hZq, not_le.mpr hZpq, ite_true, ite_false,
    sub_zero, add_zero]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast (Nat.mul_pos hp.pos hq.pos).ne') (by positivity),
    Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hq.ne_zero),
    Real.log_mul (by exact_mod_cast hq.ne_zero) (by positivity)]
  ring

theorem partialBlock_upper (Z p q t b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p.Coprime q) (hle : p ≤ q) (ht : 0 < t)
    (hc : (p*q).Coprime t) (hb : b ∈ t.divisors)
    (hqZ : q*b ≤ Z) (hZpq : Z < (p*q)*b) :
    partialBlock Z (p*q) t b = -(ArithmeticFunction.moebius b : ℝ) *
      Real.log ((t/b : ℕ) : ℝ) := by
  have hbp := Nat.pos_of_mem_divisors hb
  have hbZ : b ≤ Z := by nlinarith [hq.two_le]
  have hpZ : p*b ≤ Z := (Nat.mul_le_mul_right b hle).trans hqZ
  have hm : 0 < t/b := Nat.div_pos (Nat.le_of_dvd ht (Nat.dvd_of_mem_divisors hb)) hbp
  rw [prime_pair_four_terms Z p q t b hp hq hpq hc hb]
  simp only [hbZ, hpZ, hqZ, not_le.mpr hZpq, ite_true, ite_false, add_zero]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast (Nat.mul_pos hp.pos hq.pos).ne') (by positivity),
    Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hq.ne_zero),
    Real.log_mul (by exact_mod_cast hq.ne_zero) (by positivity),
    Real.log_mul (by exact_mod_cast hp.ne_zero) (by positivity)]
  ring

/-- The complete block vanishes for two distinct prime factors. -/
theorem prime_pair_mangoldt_zero (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p.Coprime q) : ArithmeticFunction.vonMangoldt (p*q) = 0 := by
  exact vonMangoldt_zero_of_squarefree_nonprime (p*q)
    (Nat.squarefree_mul_iff.mpr ⟨hpq, hp.squarefree, hq.squarefree⟩)
    (Nat.not_prime_mul hp.ne_one hq.ne_one)

/-- All cutoff regions, including both zero regions and their endpoints. -/
noncomputable def profile (Z p q t b : ℕ) : ℝ :=
  if Z < b then 0 else
  if Z < p*b then Real.log (((p*q)*(t/b) : ℕ) : ℝ) else
  if Z < q*b then Real.log (p : ℝ) else
  if Z < (p*q)*b then -Real.log ((t/b : ℕ) : ℝ) else 0

/-- The exact absolute value of the real profile. -/
noncomputable def profileWeight (Z p q t b : ℕ) : ℝ :=
  if Z < b then 0 else
  if Z < p*b then Real.log (((p*q)*(t/b) : ℕ) : ℝ) else
  if Z < q*b then Real.log (p : ℝ) else
  if Z < (p*q)*b then Real.log ((t/b : ℕ) : ℝ) else 0

theorem profileWeight_nonneg (Z p q t b : ℕ) : 0 ≤ profileWeight Z p q t b := by
  unfold profileWeight
  split_ifs <;> first | exact le_rfl | exact Real.log_natCast_nonneg _

theorem abs_profile (Z p q t b : ℕ) :
    |profile Z p q t b| = profileWeight Z p q t b := by
  unfold profile profileWeight
  split_ifs <;> simp only [abs_zero, abs_neg,
    abs_of_nonneg (Real.log_natCast_nonneg _)]

theorem partialBlock_eq_profile (Z p q t b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p.Coprime q) (hle : p ≤ q) (ht : 0 < t)
    (hc : (p*q).Coprime t) (hb : b ∈ t.divisors) :
    partialBlock Z (p*q) t b =
      (ArithmeticFunction.moebius b : ℝ) * profile Z p q t b := by
  unfold profile
  split_ifs with h0 h1 h2 h3
  · rw [partialBlock_zero_above Z (p*q) t b h0, mul_zero]
  · exact partialBlock_lower Z p q t b hp hq hpq hle hc hb (le_of_not_gt h0) h1
  · exact partialBlock_middle Z p q t b hp hq hpq ht hc hb (le_of_not_gt h1) h2
  · rw [partialBlock_upper Z p q t b hp hq hpq hle ht hc hb (le_of_not_gt h2) h3]
    ring
  · rw [complete_partialBlock Z (p*q) t b (by nlinarith [hp.two_le, hq.two_le]) ht
      hc hb (le_of_not_gt h3), prime_pair_mangoldt_zero p q hp hq hpq, mul_zero]

theorem partialBlock_abs_le_profileWeight (Z p q t b : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q) (hle : p ≤ q)
    (ht : 0 < t) (hc : (p*q).Coprime t) (hb : b ∈ t.divisors) :
    |partialBlock Z (p*q) t b| ≤ profileWeight Z p q t b := by
  rw [partialBlock_eq_profile Z p q t b hp hq hpq hle ht hc hb, abs_mul, abs_profile]
  have hmu : |(ArithmeticFunction.moebius b : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := b)
  exact (mul_le_mul_of_nonneg_right hmu (profileWeight_nonneg Z p q t b)).trans_eq
    (one_mul _)

/-- An exact identity over all divisors; no cutoff region is discarded. -/
theorem truncatedLog_eq_sum_profile (Z p q t : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p.Coprime q) (hle : p ≤ q) (ht : 0 < t) (hc : (p*q).Coprime t) :
    truncatedLog Z ((p*q)*t) = ∑ b ∈ t.divisors,
      (ArithmeticFunction.moebius b : ℝ) * profile Z p q t b := by
  have hblocks : truncatedLog Z ((p*q)*t) =
      ∑ b ∈ t.divisors, partialBlock Z (p*q) t b := by
    unfold truncatedLog partialBlock
    rw [sum_filter, sum_divisors_coprime (p*q) t hc, sum_comm]
  rw [hblocks]
  exact sum_congr rfl (fun b hb => partialBlock_eq_profile Z p q t b hp hq hpq hle ht hc hb)

theorem logTail_eq_neg_sum_profile (Z p q t : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hle : p ≤ q) (hsf : Squarefree ((p*q)*t)) :
    logTail Z ((p*q)*t) = -∑ b ∈ t.divisors,
      (ArithmeticFunction.moebius b : ℝ) * profile Z p q t b := by
  have hparts := Nat.squarefree_mul_iff.mp hsf
  have hpq := (Nat.squarefree_mul_iff.mp hparts.2.1).1
  have hh := truncatedLog_add_logTail Z ((p*q)*t)
  have hnp : ¬((p*q)*t).Prime := by
    rw [mul_assoc]
    exact Nat.not_prime_mul hp.ne_one (by nlinarith [hq.two_le, hparts.2.2.ne_zero.bot_lt])
  rw [truncatedLog_eq_sum_profile Z p q t hp hq hpq hle hparts.2.2.ne_zero.bot_lt hparts.1,
    vonMangoldt_zero_of_squarefree_nonprime _ hsf hnp] at hh
  linarith

noncomputable def profileMass (Z p q t : ℕ) : ℝ :=
  ∑ b ∈ t.divisors, profileWeight Z p q t b

theorem profileMass_nonneg (Z p q t : ℕ) : 0 ≤ profileMass Z p q t :=
  sum_nonneg (fun b _ => profileWeight_nonneg Z p q t b)

theorem logTail_abs_le_profileMass (Z p q t : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hle : p ≤ q) (hsf : Squarefree ((p*q)*t)) :
    |logTail Z ((p*q)*t)| ≤ profileMass Z p q t := by
  have hparts := Nat.squarefree_mul_iff.mp hsf
  have hpq := (Nat.squarefree_mul_iff.mp hparts.2.1).1
  rw [logTail_eq_neg_sum_profile Z p q t hp hq hle hsf, abs_neg]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro b hb
  rw [←partialBlock_eq_profile Z p q t b hp hq hpq hle hparts.2.2.ne_zero.bot_lt hparts.1 hb]
  exact partialBlock_abs_le_profileWeight Z p q t b hp hq hpq hle
    hparts.2.2.ne_zero.bot_lt hparts.1 hb

/-- For a squarefree cofactor, the profile majorant is exactly the block norm. -/
theorem partialBlock_abs_eq_profileWeight (Z p q t b : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q) (hle : p ≤ q)
    (ht : 0 < t) (hc : (p*q).Coprime t) (hb : b ∈ t.divisors)
    (hsf : Squarefree t) :
    |partialBlock Z (p*q) t b| = profileWeight Z p q t b := by
  have hmu : |(ArithmeticFunction.moebius b : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
      (hsf.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb))
  rw [partialBlock_eq_profile Z p q t b hp hq hpq hle ht hc hb, abs_mul,
    hmu, one_mul, abs_profile]

/-- The full profile mass never exceeds the previous smaller-side majorant. -/
theorem profileMass_le_smallerSide (Z p q t : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hle : p ≤ q) (hsf : Squarefree ((p*q)*t)) :
    profileMass Z p q t ≤
      (∑ b ∈ boundary Z (p*q) t, (smallerSide Z (p*q) b : ℝ)) *
        Real.log (((p*q)*t : ℕ) : ℝ) := by
  have hparts := Nat.squarefree_mul_iff.mp hsf
  have hpq := (Nat.squarefree_mul_iff.mp hparts.2.1).1
  have ht := hparts.2.2.ne_zero.bot_lt
  have hs : 1 < p*q := by nlinarith [hp.two_le, hq.two_le]
  unfold profileMass boundary
  rw [sum_mul, sum_filter]
  apply sum_le_sum
  intro b hb
  rw [←partialBlock_abs_eq_profileWeight Z p q t b hp hq hpq hle ht hparts.1 hb hparts.2.2]
  by_cases hbd : b ≤ Z ∧ Z < (p*q)*b
  · rw [ite_eq_left hbd]
    exact partialBlock_abs_le_smallerSide Z (p*q) t b hs ht hparts.1 hb
      (prime_pair_mangoldt_zero p q hp hq hpq)
  · rw [ite_eq_right hbd]
    by_cases hbZ : b ≤ Z
    · have hcut : (p*q)*b ≤ Z := by omega
      rw [complete_partialBlock Z (p*q) t b hs ht hparts.1 hb hcut,
        prime_pair_mangoldt_zero p q hp hq hpq, mul_zero, abs_zero]
    · rw [partialBlock_zero_above Z (p*q) t b (lt_of_not_ge hbZ), abs_zero]

/-- Every composite natural number greater than one has a prime-pair factorization.
Squarefreeness, when available, supplies all required coprimality conditions. -/
theorem exists_prime_pair_factor (n : ℕ) (hn : 2 ≤ n) (hnp : ¬n.Prime) :
    ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ n = (p*q)*t := by
  obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hm : m ≠ 1 := by
    intro hh
    exact hnp (by simpa only [hh, mul_one] using hp)
  obtain ⟨q, hq, t, rfl⟩ := Nat.exists_prime_and_dvd hm
  rcases le_total p q with hle | hle
  · exact ⟨p, q, t, hp, hq, hle, by ring⟩
  · exact ⟨q, p, t, hq, hp, hle, by ring⟩

/-- Canonical factors obtained by taking the least prime factor twice. -/
theorem least_prime_pair_factor (n : ℕ) (hn : 2 ≤ n) (hnp : ¬n.Prime) :
    n.minFac.Prime ∧ (n/n.minFac).minFac.Prime ∧
      n.minFac ≤ (n/n.minFac).minFac ∧
      n = (n.minFac * (n/n.minFac).minFac) *
        ((n/n.minFac)/(n/n.minFac).minFac) := by
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hpm := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hm : n/n.minFac ≠ 1 := by
    intro hh
    apply hnp
    have heq : n = n.minFac := by simpa only [hh, mul_one] using hpm.symm
    exact heq.symm ▸ hp
  have hq := Nat.minFac_prime hm
  have hqd : (n/n.minFac).minFac ∣ n :=
    (Nat.minFac_dvd (n/n.minFac)).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd n))
  refine ⟨hp, hq, Nat.minFac_le_of_dvd hq.two_le hqd, ?_⟩
  calc
    n = n.minFac * (n/n.minFac) := hpm.symm
    _ = n.minFac * ((n/n.minFac).minFac *
        ((n/n.minFac)/(n/n.minFac).minFac)) := by
      rw [Nat.mul_div_cancel' (Nat.minFac_dvd (n/n.minFac))]
    _ = _ := by ring

theorem logTail_eq_canonical_profile (Z n : ℕ) (hn : 2 ≤ n)
    (hsf : Squarefree n) (hnp : ¬n.Prime) :
    logTail Z n = -∑ b ∈ ((n/n.minFac)/(n/n.minFac).minFac).divisors,
      (ArithmeticFunction.moebius b : ℝ) * profile Z n.minFac (n/n.minFac).minFac
        ((n/n.minFac)/(n/n.minFac).minFac) b := by
  obtain ⟨hp, hq, hle, hprod⟩ := least_prime_pair_factor n hn hnp
  have hh := logTail_eq_neg_sum_profile Z n.minFac (n/n.minFac).minFac
    ((n/n.minFac)/(n/n.minFac).minFac) hp hq hle (hprod ▸ hsf)
  exact (congrArg (logTail Z) hprod).trans hh

end GoldbachCircleToolkit.MobiusPrimePairBlock
