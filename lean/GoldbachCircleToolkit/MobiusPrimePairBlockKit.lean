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
  rw [← Nat.div_mul_div_comm hus hbt, hmu]
  split_ifs <;> ring

theorem prime_pair_four_terms (Z p q t b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p.Coprime q) (hc : (p*q).Coprime t) (hb : b ∈ t.divisors) :
    partialBlock Z (p*q) t b = (ArithmeticFunction.moebius b : ℝ) *
      ((if b ≤ Z then Real.log (((p*q)*(t/b) : ℕ) : ℝ) else 0) -
       (if p*b ≤ Z then Real.log ((q*(t/b) : ℕ) : ℝ) else 0) -
       (if q*b ≤ Z then Real.log ((p*(t/b) : ℕ) : ℝ) else 0) +
       (if (p*q)*b ≤ Z then Real.log ((t/b : ℕ) : ℝ) else 0)) := by
  rw [partialBlock_factor Z (p*q) t b hc hb,
    DivisorFilterReindexKit.sum_divisors_mul_of_coprime hpq, hp.divisors, hq.divisors]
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
    rw [sum_filter, DivisorFilterReindexKit.sum_divisors_mul_of_coprime hc, sum_comm]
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

/-- Coarsen a coprime product of core factors without changing any term. -/
theorem partialBlock_mul_core (Z a c t b : ℕ) (hac : a.Coprime c) :
    partialBlock Z (a*c) t b =
      ∑ v ∈ c.divisors, partialBlock Z a (c*t) (v*b) := by
  unfold partialBlock
  rw [DivisorFilterReindexKit.sum_divisors_mul_of_coprime hac, sum_comm]
  simp only [Nat.mul_assoc]

/-- The exact integer quotient cutoff retains the block coefficient. -/
theorem partialBlock_scale (Z s t b : ℕ) (hc : s.Coprime t)
    (hb : b ∈ t.divisors) :
    partialBlock Z s t b = (ArithmeticFunction.moebius b : ℝ) *
      partialBlock (Z/b) s (t/b) 1 := by
  have hbp := Nat.pos_of_mem_divisors hb
  have hbt := Nat.dvd_of_mem_divisors hb
  have htp := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hb).2
  have htb := Nat.div_pos (Nat.le_of_dvd htp hbt) hbp
  have hcd := hc.coprime_dvd_right (Nat.div_dvd_of_dvd hbt)
  rw [partialBlock_factor Z s t b hc hb,
    partialBlock_factor (Z/b) s (t/b) 1 hcd (Nat.one_mem_divisors.mpr htb.ne')]
  simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul,
    mul_one, Nat.div_one, Nat.le_div_iff_mul_le hbp]

private theorem lifted_crossing_profiles (Z p q r s m : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r)
    (hqrZ : q*r ≤ Z) (hsZ : s ≤ Z)
    (hZpqr : Z < (p*q)*r) (hZps : Z < p*s) :
    profile Z p q ((r*s)*m) 1 = 0 ∧
      profile Z p q ((r*s)*m) r = -Real.log ((s*m : ℕ) : ℝ) ∧
      profile Z p q ((r*s)*m) s = Real.log ((((p*q)*r)*m : ℕ) : ℝ) ∧
      profile Z p q ((r*s)*m) (r*s) = 0 := by
  have hpqZ : p*q ≤ Z := by nlinarith [Nat.mul_le_mul_left q (hpq.trans hqr)]
  have hpZ : p ≤ Z := (by nlinarith [hq.two_le] : p ≤ p*q).trans hpqZ
  have hqZ : q ≤ Z := (by nlinarith [hp.two_le] : q ≤ p*q).trans hpqZ
  have hrZ : r ≤ Z := (by nlinarith [hq.two_le] : r ≤ q*r).trans hqrZ
  have hprZ : p*r ≤ Z := (Nat.mul_le_mul_right r hpq).trans hqrZ
  have hZqs : Z < q*s := hZps.trans_le (Nat.mul_le_mul_right s hpq)
  have hZrs : Z < r*s := hZqs.trans_le (Nat.mul_le_mul_right s hqr)
  have hs0 : 0 < s := Nat.pos_of_ne_zero (by intro h; simp [h] at hZps)
  have hdr : ((r*s)*m)/r = s*m := by
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ hr.pos]
  have hds : ((r*s)*m)/s = r*m := by
    rw [show (r*s)*m = s*(r*m) by ring, Nat.mul_div_cancel_left _ hs0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [profile, not_lt.mpr (show 1 ≤ Z by nlinarith [hp.two_le]),
      not_lt.mpr hpZ, not_lt.mpr hqZ, not_lt.mpr hpqZ]
  · simp [profile, not_lt.mpr hrZ, not_lt.mpr hprZ, not_lt.mpr hqrZ, hZpqr, hdr]
  · simp only [profile, ite_eq_right (not_lt.mpr hsZ), ite_eq_left hZps, hds]
    simp only [Nat.mul_assoc]
  · simp [profile, hZrs]

/-- The complementary logarithmic scale cancels in a four-prime crossing block. -/
theorem partialBlock_four_prime_unit (Z p q r s m : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r)
    (hsf : Squarefree ((p*q)*(r*s))) (hm : 0 < m)
    (hc : ((p*q)*(r*s)).Coprime m)
    (hqrZ : q*r ≤ Z) (hsZ : s ≤ Z)
    (hZpqr : Z < (p*q)*r) (hZps : Z < p*s) :
    partialBlock Z ((p*q)*(r*s)) m 1 =
      Real.log (s : ℝ) - Real.log (((p*q)*r : ℕ) : ℝ) := by
  have hparts := Nat.squarefree_mul_iff.mp hsf
  have hpqc := (Nat.squarefree_mul_iff.mp hparts.2.1).1
  have hrsc := (Nat.squarefree_mul_iff.mp hparts.2.2).1
  have hpqm := hc.coprime_dvd_left (dvd_mul_right (p*q) (r*s))
  have hcop : (p*q).Coprime ((r*s)*m) := hparts.1.mul_right hpqm
  have hrsm : 0 < (r*s)*m := Nat.mul_pos (Nat.mul_pos hr.pos hs.pos) hm
  obtain ⟨h1, hrp, hsp, hrsp⟩ :=
    lifted_crossing_profiles Z p q r s m hp hq hr hpq hqr hqrZ hsZ hZpqr hZps
  calc
    _ = ∑ c ∈ (r*s).divisors, (ArithmeticFunction.moebius c : ℝ) *
        profile Z p q ((r*s)*m) c := by
      rw [partialBlock_mul_core Z (p*q) (r*s) m 1 hparts.1]
      apply sum_congr rfl
      intro c hcd
      rw [mul_one]
      exact partialBlock_eq_profile Z p q ((r*s)*m) c hp hq hpqc hpq hrsm hcop
        (Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hcd) m, hrsm.ne'⟩)
    _ = Real.log ((s*m : ℕ) : ℝ) - Real.log ((((p*q)*r)*m : ℕ) : ℝ) := by
      rw [DivisorFilterReindexKit.sum_divisors_mul_of_coprime hrsc, hr.divisors, hs.divisors]
      simp only [sum_insert, mem_singleton, hr.ne_one.symm, hs.ne_one.symm,
        not_false_eq_true, sum_singleton, one_mul, mul_one, h1, hrp, hsp, hrsp,
        ArithmeticFunction.moebius_apply_prime hr, ArithmeticFunction.moebius_apply_prime hs,
        Int.cast_neg, Int.cast_one, mul_zero]
      ring
    _ = _ := by
      have hA : (0 : ℝ) < ((p*q)*r : ℕ) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hs.ne_zero) (by exact_mod_cast hm.ne'),
        Nat.cast_mul, Real.log_mul hA.ne' (by exact_mod_cast hm.ne')]
      ring

/-- A scaled crossing block is independent of the remaining cofactor quotient. -/
theorem partialBlock_four_primes_crossing (Z p q r s t b : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r)
    (hsf : Squarefree (((p*q)*(r*s))*t)) (hb : b ∈ t.divisors)
    (hqrZ : q*r ≤ Z/b) (hsZ : s ≤ Z/b)
    (hZpqr : Z/b < (p*q)*r) (hZps : Z/b < p*s) :
    partialBlock Z ((p*q)*(r*s)) t b = (ArithmeticFunction.moebius b : ℝ) *
      (Real.log (s : ℝ) - Real.log (((p*q)*r : ℕ) : ℝ)) := by
  have hf := Nat.squarefree_mul_iff.mp hsf
  have hbt := Nat.dvd_of_mem_divisors hb
  rw [partialBlock_scale Z ((p*q)*(r*s)) t b hf.1 hb]
  rw [partialBlock_four_prime_unit (Z/b) p q r s (t/b) hp hq hr hs hpq hqr hf.2.1
    (Nat.div_pos (Nat.le_of_dvd hf.2.2.ne_zero.bot_lt hbt) (Nat.pos_of_mem_divisors hb))
    (hf.1.coprime_dvd_right (Nat.div_dvd_of_dvd hbt)) hqrZ hsZ hZpqr hZps]

/-- All cofactor divisors lie in a common constant-profile band. Their full
Möbius sum cancels when the additional cofactor is greater than one. -/
theorem truncatedLog_lifted_crossing_zero (Z p q r s t : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r)
    (hsf : Squarefree (((p*q)*(r*s))*t)) (ht : 1 < t)
    (hqrZ : (q*r)*t ≤ Z) (hsZ : s*t ≤ Z)
    (hZpqr : Z < (p*q)*r) (hZps : Z < p*s) :
    truncatedLog Z (((p*q)*(r*s))*t) = 0 := by
  have hf := Nat.squarefree_mul_iff.mp hsf
  have hblock (b : ℕ) (hb : b ∈ t.divisors) :
      partialBlock Z ((p*q)*(r*s)) t b = (ArithmeticFunction.moebius b : ℝ) *
        (Real.log (s : ℝ) - Real.log (((p*q)*r : ℕ) : ℝ)) := by
    have hbp := Nat.pos_of_mem_divisors hb
    have hbt := Nat.le_of_dvd hf.2.2.ne_zero.bot_lt (Nat.dvd_of_mem_divisors hb)
    exact partialBlock_four_primes_crossing Z p q r s t b
      hp hq hr hs hpq hqr hsf hb
      ((Nat.le_div_iff_mul_le hbp).mpr ((Nat.mul_le_mul_left (q*r) hbt).trans hqrZ))
      ((Nat.le_div_iff_mul_le hbp).mpr ((Nat.mul_le_mul_left s hbt).trans hsZ))
      ((Nat.div_le_self Z b).trans_lt hZpqr) ((Nat.div_le_self Z b).trans_lt hZps)
  calc
    _ = ∑ b ∈ t.divisors, partialBlock Z ((p*q)*(r*s)) t b := by
      unfold truncatedLog partialBlock
      rw [sum_filter, DivisorFilterReindexKit.sum_divisors_mul_of_coprime hf.1, sum_comm]
    _ = ∑ b ∈ t.divisors, (ArithmeticFunction.moebius b : ℝ) *
        (Real.log (s : ℝ) - Real.log (((p*q)*r : ℕ) : ℝ)) := sum_congr rfl hblock
    _ = 0 := by
      rw [←sum_mul, sum_moebius_divisors, ite_eq_right (by omega : t ≠ 1), zero_mul]

theorem logTail_lifted_crossing_zero (Z p q r s t : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r)
    (hsf : Squarefree (((p*q)*(r*s))*t)) (ht : 1 < t)
    (hqrZ : (q*r)*t ≤ Z) (hsZ : s*t ≤ Z)
    (hZpqr : Z < (p*q)*r) (hZps : Z < p*s) :
    logTail Z (((p*q)*(r*s))*t) = 0 := by
  have hPQ : 1 < p*q := by nlinarith [hp.two_le, hq.two_le]
  have hRS : 0 < r*s := Nat.mul_pos hr.pos hs.pos
  have hS : 1 < (p*q)*(r*s) := hPQ.trans_le
    (by nlinarith [Nat.mul_le_mul_left (p*q) (show 1 ≤ r*s by omega)])
  have hh := truncatedLog_add_logTail Z (((p*q)*(r*s))*t)
  rw [truncatedLog_lifted_crossing_zero Z p q r s t
      hp hq hr hs hpq hqr hsf ht hqrZ hsZ hZpqr hZps,
    vonMangoldt_zero_of_squarefree_nonprime _ hsf
      (Nat.not_prime_mul (by omega : (p*q)*(r*s) ≠ 1) (by omega : t ≠ 1)), zero_add] at hh
  exact hh

/-- A full cofactor divisor family lies inside one constant crossing band. -/
def liftedCrossingRegion (Z n : ℕ) : Prop :=
  ∃ p q r s t : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
    p ≤ q ∧ q ≤ r ∧ n = ((p*q)*(r*s))*t ∧ 1 < t ∧
      (q*r)*t ≤ Z ∧ s*t ≤ Z ∧ Z < (p*q)*r ∧ Z < p*s

theorem logTail_zero_on_lifted_crossing_region (Z n : ℕ)
    (hsf : Squarefree n) (hc : liftedCrossingRegion Z n) : logTail Z n = 0 := by
  obtain ⟨p, q, r, s, t, hp, hq, hr, hs, hpq, hqr, rfl, ht, hqrZ, hsZ, hZpqr, hZps⟩ := hc
  exact logTail_lifted_crossing_zero Z p q r s t
    hp hq hr hs hpq hqr hsf ht hqrZ hsZ hZpqr hZps

/-- A lifted crossing core cancels inside an arbitrary coprime complementary
factor; the complementary logarithm is retained until the block cancels. -/
theorem partialBlock_lifted_crossing_unit (Z p q r s t m : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r)
    (hsf : Squarefree (((p*q)*(r*s))*t)) (ht : 1 < t)
    (hm : 0 < m) (hc : (((p*q)*(r*s))*t).Coprime m)
    (hqrZ : (q*r)*t ≤ Z) (hsZ : s*t ≤ Z)
    (hZpqr : Z < (p*q)*r) (hZps : Z < p*s) :
    partialBlock Z (((p*q)*(r*s))*t) m 1 = 0 := by
  have hf := Nat.squarefree_mul_iff.mp hsf
  have hcorem := hc.coprime_dvd_left (dvd_mul_right ((p*q)*(r*s)) t)
  have hcop := hf.1.mul_right hcorem
  have htm : 0 < t*m := Nat.mul_pos (by omega) hm
  have hblock (b : ℕ) (hb : b ∈ t.divisors) :
      partialBlock Z ((p*q)*(r*s)) (t*m) b =
        (ArithmeticFunction.moebius b : ℝ) *
          (Real.log (s : ℝ) - Real.log (((p*q)*r : ℕ) : ℝ)) := by
    have hbp := Nat.pos_of_mem_divisors hb
    have hbt := Nat.dvd_of_mem_divisors hb
    have hble := Nat.le_of_dvd (by omega : 0 < t) hbt
    have hbmem : b ∈ (t*m).divisors :=
      Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left hbt m, htm.ne'⟩
    rw [partialBlock_scale Z ((p*q)*(r*s)) (t*m) b hcop hbmem]
    rw [partialBlock_four_prime_unit (Z/b) p q r s ((t*m)/b)
      hp hq hr hs hpq hqr hf.2.1
      (Nat.div_pos (Nat.le_of_dvd htm (Nat.dvd_of_mem_divisors hbmem)) hbp)
      (hcop.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hbmem)))
      ((Nat.le_div_iff_mul_le hbp).mpr ((Nat.mul_le_mul_left (q*r) hble).trans hqrZ))
      ((Nat.le_div_iff_mul_le hbp).mpr ((Nat.mul_le_mul_left s hble).trans hsZ))
      ((Nat.div_le_self Z b).trans_lt hZpqr) ((Nat.div_le_self Z b).trans_lt hZps)]
  rw [partialBlock_mul_core Z ((p*q)*(r*s)) t m 1 hf.1]
  simp only [mul_one]
  calc
    _ = ∑ b ∈ t.divisors, (ArithmeticFunction.moebius b : ℝ) *
        (Real.log (s : ℝ) - Real.log (((p*q)*r : ℕ) : ℝ)) := sum_congr rfl hblock
    _ = 0 := by
      rw [←sum_mul, sum_moebius_divisors, ite_eq_right (by omega : t ≠ 1), zero_mul]

/-- The zero criterion applies to a local block at its exact quotient cutoff,
without imposing the crossing inequalities on the complete ambient integer. -/
theorem partialBlock_zero_on_lifted_crossing_region (Z k m b : ℕ)
    (hsf : Squarefree k) (hm : 0 < m) (hc : k.Coprime m)
    (hb : b ∈ m.divisors) (hcross : liftedCrossingRegion (Z/b) k) :
    partialBlock Z k m b = 0 := by
  rw [partialBlock_scale Z k m b hc hb]
  obtain ⟨p, q, r, s, t, hp, hq, hr, hs, hpq, hqr, rfl, ht,
    hqrZ, hsZ, hZpqr, hZps⟩ := hcross
  rw [partialBlock_lifted_crossing_unit (Z/b) p q r s t (m/b)
    hp hq hr hs hpq hqr hsf ht
    (Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hb)) (Nat.pos_of_mem_divisors hb))
    (hc.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hb)))
    hqrZ hsZ hZpqr hZps, mul_zero]

/-- Boundary blocks after removing every locally proved crossing zero. -/
noncomputable def crossingBoundary (Z k m : ℕ) : Finset ℕ :=
  (boundary Z k m).filter (fun b => ¬liftedCrossingRegion (Z/b) k)

theorem crossingBoundary_subset (Z k m : ℕ) :
    crossingBoundary Z k m ⊆ boundary Z k m := filter_subset _ _

/-- Exact localization for the complete signed tail, including all surviving
blocks. In particular the ambient tail need not vanish. -/
theorem logTail_eq_neg_crossingBoundary (Z k m : ℕ)
    (hsf : Squarefree (k*m)) (hnp : ¬(k*m).Prime) (hk : 1 < k) (hknp : ¬k.Prime) :
    logTail Z (k*m) = -∑ b ∈ crossingBoundary Z k m, partialBlock Z k m b := by
  rw [logTail_eq_neg_boundary Z k m hsf hnp hk hknp]
  congr 1
  symm
  apply sum_subset (crossingBoundary_subset Z k m)
  intro b hb hnot
  have hcross : liftedCrossingRegion (Z/b) k := by
    by_contra hh
    exact hnot (mem_filter.mpr ⟨hb, hh⟩)
  have hf := Nat.squarefree_mul_iff.mp hsf
  exact partialBlock_zero_on_lifted_crossing_region Z k m b hf.2.1
    hf.2.2.ne_zero.bot_lt hf.1 (mem_filter.mp hb).1 hcross

noncomputable def crossingMass (Z k m : ℕ) : ℝ :=
  ∑ b ∈ crossingBoundary Z k m, (smallerSide Z k b : ℝ)

theorem crossingMass_nonneg (Z k m : ℕ) : 0 ≤ crossingMass Z k m :=
  sum_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem crossingMass_le_boundaryMass (Z k m : ℕ) :
    crossingMass Z k m ≤ ∑ b ∈ boundary Z k m, (smallerSide Z k b : ℝ) := by
  apply sum_le_sum_of_subset_of_nonneg (crossingBoundary_subset Z k m)
  intro b _hb _hnot
  exact Nat.cast_nonneg _

theorem logTail_abs_le_crossingMass (Z k m : ℕ)
    (hsf : Squarefree (k*m)) (hnp : ¬(k*m).Prime) (hk : 1 < k) (hknp : ¬k.Prime) :
    |logTail Z (k*m)| ≤ crossingMass Z k m * Real.log ((k*m : ℕ) : ℝ) := by
  have hf := Nat.squarefree_mul_iff.mp hsf
  rw [logTail_eq_neg_crossingBoundary Z k m hsf hnp hk hknp, abs_neg, crossingMass, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro b hb
  exact partialBlock_abs_le_smallerSide Z k m b hk hf.2.2.ne_zero.bot_lt hf.1
    (mem_filter.mp (crossingBoundary_subset Z k m hb)).1
    (vonMangoldt_zero_of_squarefree_nonprime k hf.2.1 hknp)

private theorem four_prime_crossing_profiles (Z p q r s : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r)
    (hqrZ : q*r ≤ Z) (hsZ : s ≤ Z)
    (hZpqr : Z < (p*q)*r) (hZps : Z < p*s) :
    profile Z p q (r*s) 1 = 0 ∧
      profile Z p q (r*s) r = -Real.log (s : ℝ) ∧
      profile Z p q (r*s) s = Real.log (((p*q)*r : ℕ) : ℝ) ∧
      profile Z p q (r*s) (r*s) = 0 := by
  simpa only [mul_one] using
    lifted_crossing_profiles Z p q r s 1 hp hq hr hpq hqr hqrZ hsZ hZpqr hZps

/-- Two surviving blocks have opposite signs; this keeps their cancellation. -/
theorem logTail_four_primes_crossing (Z p q r s : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r)
    (hsf : Squarefree ((p*q)*(r*s)))
    (hqrZ : q*r ≤ Z) (hsZ : s ≤ Z)
    (hZpqr : Z < (p*q)*r) (hZps : Z < p*s) :
    logTail Z ((p*q)*(r*s)) =
      Real.log (((p*q)*r : ℕ) : ℝ) - Real.log (s : ℝ) := by
  have hrsc := (Nat.squarefree_mul_iff.mp (Nat.squarefree_mul_iff.mp hsf).2.2).1
  obtain ⟨h1, hrp, hsp, hrsp⟩ :=
    four_prime_crossing_profiles Z p q r s hp hq hr hpq hqr hqrZ hsZ hZpqr hZps
  rw [logTail_eq_neg_sum_profile Z p q (r*s) hp hq hpq hsf,
    DivisorFilterReindexKit.sum_divisors_mul_of_coprime hrsc, hr.divisors, hs.divisors]
  simp only [sum_insert, mem_singleton, hr.ne_one.symm, hs.ne_one.symm,
    not_false_eq_true, sum_singleton, one_mul, mul_one, h1, hrp, hsp, hrsp,
    ArithmeticFunction.moebius_apply_prime hr, ArithmeticFunction.moebius_apply_prime hs,
    Int.cast_neg, Int.cast_one, mul_zero]
  ring

/-- The old absolute profile sum keeps both logarithms instead of their difference. -/
theorem profileMass_four_primes_crossing (Z p q r s : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r)
    (hsf : Squarefree ((p*q)*(r*s)))
    (hqrZ : q*r ≤ Z) (hsZ : s ≤ Z)
    (hZpqr : Z < (p*q)*r) (hZps : Z < p*s) :
    profileMass Z p q (r*s) =
      Real.log (((p*q)*r : ℕ) : ℝ) + Real.log (s : ℝ) := by
  have hrsc := (Nat.squarefree_mul_iff.mp (Nat.squarefree_mul_iff.mp hsf).2.2).1
  obtain ⟨h1, hrp, hsp, hrsp⟩ :=
    four_prime_crossing_profiles Z p q r s hp hq hr hpq hqr hqrZ hsZ hZpqr hZps
  unfold profileMass
  simp_rw [←abs_profile]
  rw [DivisorFilterReindexKit.sum_divisors_mul_of_coprime hrsc, hr.divisors, hs.divisors]
  simp only [sum_insert, mem_singleton, hr.ne_one.symm, hs.ne_one.symm,
    not_false_eq_true, sum_singleton, one_mul, mul_one, h1, hrp, hsp, hrsp,
    abs_zero, abs_neg, abs_of_nonneg (Real.log_natCast_nonneg _), zero_add, add_zero]

/-- Exact positive loss from taking absolute values separately in this band. -/
theorem logTail_abs_add_four_primes_saving (Z p q r s : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r)
    (hsf : Squarefree ((p*q)*(r*s)))
    (hqrZ : q*r ≤ Z) (hsZ : s ≤ Z)
    (hZpqr : Z < (p*q)*r) (hZps : Z < p*s) :
    |logTail Z ((p*q)*(r*s))| + 2*Real.log (s : ℝ) = profileMass Z p q (r*s) := by
  have hlog : Real.log (s : ℝ) ≤ Real.log (((p*q)*r : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hs.pos) (by exact_mod_cast hsZ.trans hZpqr.le)
  rw [logTail_four_primes_crossing Z p q r s hp hq hr hs hpq hqr hsf hqrZ hsZ hZpqr hZps,
    profileMass_four_primes_crossing Z p q r s hp hq hr hs hpq hqr hsf hqrZ hsZ hZpqr hZps,
    abs_of_nonneg (sub_nonneg.mpr hlog)]
  ring

/-- The squared bound retains the explicit positive cross-term deficit. -/
theorem logTail_sq_add_four_primes_deficit (Z p q r s : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r)
    (hsf : Squarefree ((p*q)*(r*s)))
    (hqrZ : q*r ≤ Z) (hsZ : s ≤ Z)
    (hZpqr : Z < (p*q)*r) (hZps : Z < p*s) :
    (logTail Z ((p*q)*(r*s)))^2 +
        4*Real.log (((p*q)*r : ℕ) : ℝ)*Real.log (s : ℝ) =
      (profileMass Z p q (r*s))^2 := by
  rw [logTail_four_primes_crossing Z p q r s hp hq hr hs hpq hqr hsf hqrZ hsZ hZpqr hZps,
    profileMass_four_primes_crossing Z p q r s hp hq hr hs hpq hqr hsf hqrZ hsZ hZpqr hZps]
  ring

/-- This finite crossing band strictly improves the absolute profile majorant. -/
theorem logTail_abs_lt_profileMass_four_primes (Z p q r s : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r)
    (hsf : Squarefree ((p*q)*(r*s)))
    (hqrZ : q*r ≤ Z) (hsZ : s ≤ Z)
    (hZpqr : Z < (p*q)*r) (hZps : Z < p*s) :
    |logTail Z ((p*q)*(r*s))| < profileMass Z p q (r*s) := by
  have heq := logTail_abs_add_four_primes_saving Z p q r s
    hp hq hr hs hpq hqr hsf hqrZ hsZ hZpqr hZps
  have hlog : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast hs.one_lt)
  linarith

/-- A relative factor-gap bound, retaining the original arithmetic band conditions. -/
theorem logTail_four_primes_crossing_le_gap (Z p q r s : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r)
    (hsf : Squarefree ((p*q)*(r*s)))
    (hqrZ : q*r ≤ Z) (hsZ : s ≤ Z)
    (hZpqr : Z < (p*q)*r) (hZps : Z < p*s) :
    logTail Z ((p*q)*(r*s)) ≤
      ((((p*q)*r : ℕ) : ℝ) - (s : ℝ)) / (s : ℝ) := by
  have hA : (0 : ℝ) < ((p*q)*r : ℕ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs.pos
  rw [logTail_four_primes_crossing Z p q r s
    hp hq hr hs hpq hqr hsf hqrZ hsZ hZpqr hZps, ←Real.log_div hA.ne' hsR.ne']
  calc
    _ ≤ ((((p*q)*r : ℕ) : ℝ) / (s : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hA hsR)
    _ = _ := by field_simp

/-- Cofactor divisors in the common constant-profile crossing band. -/
def fourPrimeBand (Z p q r s t : ℕ) : Finset ℕ :=
  t.divisors.filter (fun b => (q*r)*b ≤ Z ∧ s*b ≤ Z ∧
    Z < ((p*q)*r)*b ∧ Z < (p*s)*b)

/-- The signed integer coefficient of the complete constant-profile band. -/
def bandMobius (Z p q r s t : ℕ) : ℤ :=
  ∑ b ∈ fourPrimeBand Z p q r s t, ArithmeticFunction.moebius b

theorem bandMobius_abs_le_card (Z p q r s t : ℕ) :
    |(bandMobius Z p q r s t : ℝ)| ≤ (fourPrimeBand Z p q r s t).card := by
  unfold bandMobius
  push_cast
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _b ∈ fourPrimeBand Z p q r s t, (1 : ℝ) := by
      exact sum_le_sum (fun b _ => by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := b))
    _ = _ := by simp

theorem fourPrimeBand_block (Z p q r s t b : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r) (hsf : Squarefree (((p*q)*(r*s))*t))
    (hb : b ∈ fourPrimeBand Z p q r s t) :
    partialBlock Z ((p*q)*(r*s)) t b = (ArithmeticFunction.moebius b : ℝ) *
      (Real.log (s : ℝ) - Real.log (((p*q)*r : ℕ) : ℝ)) := by
  obtain ⟨hbt, h1, h2, h3, h4⟩ := mem_filter.mp hb
  have hbp := Nat.pos_of_mem_divisors hbt
  exact partialBlock_four_primes_crossing Z p q r s t b hp hq hr hs hpq hqr hsf hbt
    ((Nat.le_div_iff_mul_le hbp).mpr h1) ((Nat.le_div_iff_mul_le hbp).mpr h2)
    ((Nat.div_lt_iff_lt_mul hbp).mpr h3) ((Nat.div_lt_iff_lt_mul hbp).mpr h4)

theorem fourPrimeBand_subset_crossingBoundary (Z p q r s t : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r) (hsf : Squarefree (((p*q)*(r*s))*t)) :
    fourPrimeBand Z p q r s t ⊆ crossingBoundary Z ((p*q)*(r*s)) t := by
  intro b hb
  obtain ⟨hbt, h1, h2, h3, h4⟩ := mem_filter.mp hb
  have hf := Nat.squarefree_mul_iff.mp hsf
  have hbp := Nat.pos_of_mem_divisors hbt
  have hlog : Real.log (s : ℝ) < Real.log (((p*q)*r : ℕ) : ℝ) := by
    apply Real.log_lt_log (by exact_mod_cast hs.pos)
    exact_mod_cast (show s < (p*q)*r by nlinarith)
  have hmu : |(ArithmeticFunction.moebius b : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
      (hf.2.2.squarefree_of_dvd (Nat.dvd_of_mem_divisors hbt))
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨hbt, ?_, ?_⟩, ?_⟩
  · nlinarith [hs.two_le]
  · have hcore : (p*q)*r ≤ (p*q)*(r*s) := by nlinarith [hs.two_le]
    exact h3.trans_le (Nat.mul_le_mul_right b hcore)
  · intro hc
    have hz := partialBlock_zero_on_lifted_crossing_region Z ((p*q)*(r*s)) t b
      hf.2.1 hf.2.2.ne_zero.bot_lt hf.1 hbt hc
    rw [fourPrimeBand_block Z p q r s t b hp hq hr hs hpq hqr hsf hb] at hz
    have hn : (ArithmeticFunction.moebius b : ℝ) ≠ 0 := by
      intro hh
      simp [hh] at hmu
    exact (mul_ne_zero hn (sub_ne_zero.mpr (ne_of_lt hlog))) hz

/-- The complete band is summed before taking absolute values. -/
theorem logTail_eq_crossingBand (Z p q r s t : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r) (hsf : Squarefree (((p*q)*(r*s))*t)) :
    logTail Z (((p*q)*(r*s))*t) =
      -(bandMobius Z p q r s t : ℝ) *
        (Real.log (s : ℝ) - Real.log (((p*q)*r : ℕ) : ℝ)) -
      ∑ b ∈ SDiff.sdiff (crossingBoundary Z ((p*q)*(r*s)) t) (fourPrimeBand Z p q r s t),
        partialBlock Z ((p*q)*(r*s)) t b := by
  have hsub := fourPrimeBand_subset_crossingBoundary Z p q r s t hp hq hr hs hpq hqr hsf
  have hpqgt : 1 < p*q := by nlinarith [hp.two_le, hq.two_le]
  have hk : 1 < (p*q)*(r*s) := hpqgt.trans_le (by
    simpa using Nat.mul_le_mul_left (p*q) (show 1 ≤ r*s by nlinarith [hr.two_le, hs.two_le]))
  have hknp : ¬((p*q)*(r*s)).Prime :=
    Nat.not_prime_mul (by nlinarith [hp.two_le, hq.two_le])
      (by nlinarith [hr.two_le, hs.two_le])
  have hnp : ¬(((p*q)*(r*s))*t).Prime := by
    intro hh
    rcases Nat.prime_mul_iff.mp hh with ⟨h, _⟩ | ⟨_, h⟩
    · exact hknp h
    · omega
  rw [logTail_eq_neg_crossingBoundary Z ((p*q)*(r*s)) t hsf hnp hk hknp,
    ← sum_sdiff hsub]
  have heq : (∑ b ∈ fourPrimeBand Z p q r s t, partialBlock Z ((p*q)*(r*s)) t b) =
      (bandMobius Z p q r s t : ℝ) *
        (Real.log (s : ℝ) - Real.log (((p*q)*r : ℕ) : ℝ)) := by
    simp only [bandMobius, Int.cast_sum, sum_mul]
    exact sum_congr rfl (fun b hb => fourPrimeBand_block Z p q r s t b hp hq hr hs hpq hqr hsf hb)
  rw [heq]
  ring

noncomputable def crossingBandBound (Z p q r s t : ℕ) : ℝ :=
  |(bandMobius Z p q r s t : ℝ)| *
      |Real.log (s : ℝ) - Real.log (((p*q)*r : ℕ) : ℝ)| +
    (∑ b ∈ SDiff.sdiff (crossingBoundary Z ((p*q)*(r*s)) t) (fourPrimeBand Z p q r s t),
      (smallerSide Z ((p*q)*(r*s)) b : ℝ)) * Real.log ((((p*q)*(r*s))*t : ℕ) : ℝ)

theorem crossingBandBound_nonneg (Z p q r s t : ℕ) :
    0 ≤ crossingBandBound Z p q r s t := by
  exact add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg (sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (Real.log_natCast_nonneg _))

theorem logTail_abs_le_crossingBandBound (Z p q r s t : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r) (hsf : Squarefree (((p*q)*(r*s))*t)) :
    |logTail Z (((p*q)*(r*s))*t)| ≤ crossingBandBound Z p q r s t := by
  have hf := Nat.squarefree_mul_iff.mp hsf
  have hpqgt : 1 < p*q := by nlinarith [hp.two_le, hq.two_le]
  have hk : 1 < (p*q)*(r*s) := hpqgt.trans_le (by
    simpa using Nat.mul_le_mul_left (p*q) (show 1 ≤ r*s by nlinarith [hr.two_le, hs.two_le]))
  have hknp : ¬((p*q)*(r*s)).Prime :=
    Nat.not_prime_mul (by nlinarith [hp.two_le, hq.two_le])
      (by nlinarith [hr.two_le, hs.two_le])
  rw [logTail_eq_crossingBand Z p q r s t hp hq hr hs hpq hqr hsf]
  apply (abs_sub _ _).trans
  unfold crossingBandBound
  rw [abs_mul, abs_neg]
  apply add_le_add le_rfl
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro b hb
  have hbt := (mem_filter.mp (crossingBoundary_subset Z ((p*q)*(r*s)) t (mem_sdiff.mp hb).1)).1
  exact partialBlock_abs_le_smallerSide Z ((p*q)*(r*s)) t b hk hf.2.2.ne_zero.bot_lt hf.1
    hbt (vonMangoldt_zero_of_squarefree_nonprime _ hf.2.1 hknp)

/-- The explicit saving is measured against the previous surviving-boundary
majorant for the same core. No estimate for an outer average is asserted. -/
theorem crossingBandBound_add_saving_le_crossingMass (Z p q r s t : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r) (hsf : Squarefree (((p*q)*(r*s))*t)) :
    crossingBandBound Z p q r s t +
      ((fourPrimeBand Z p q r s t).card - |(bandMobius Z p q r s t : ℝ)|) *
        |Real.log (s : ℝ) - Real.log (((p*q)*r : ℕ) : ℝ)| ≤
      crossingMass Z ((p*q)*(r*s)) t * Real.log ((((p*q)*(r*s))*t : ℕ) : ℝ) := by
  have hf := Nat.squarefree_mul_iff.mp hsf
  have hpqgt : 1 < p*q := by nlinarith [hp.two_le, hq.two_le]
  have hk : 1 < (p*q)*(r*s) := hpqgt.trans_le (by
    simpa using Nat.mul_le_mul_left (p*q) (show 1 ≤ r*s by nlinarith [hr.two_le, hs.two_le]))
  have hknp : ¬((p*q)*(r*s)).Prime :=
    Nat.not_prime_mul (by nlinarith [hp.two_le, hq.two_le])
      (by nlinarith [hr.two_le, hs.two_le])
  have hsub := fourPrimeBand_subset_crossingBoundary Z p q r s t hp hq hr hs hpq hqr hsf
  have hband : (fourPrimeBand Z p q r s t).card *
      |Real.log (s : ℝ) - Real.log (((p*q)*r : ℕ) : ℝ)| ≤
      (∑ b ∈ fourPrimeBand Z p q r s t, (smallerSide Z ((p*q)*(r*s)) b : ℝ)) *
        Real.log ((((p*q)*(r*s))*t : ℕ) : ℝ) := by
    rw [sum_mul, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro b hb
    have hbt := (mem_filter.mp hb).1
    have hmu : |(ArithmeticFunction.moebius b : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
        (hf.2.2.squarefree_of_dvd (Nat.dvd_of_mem_divisors hbt))
    have hh := partialBlock_abs_le_smallerSide Z ((p*q)*(r*s)) t b hk hf.2.2.ne_zero.bot_lt hf.1
      hbt (vonMangoldt_zero_of_squarefree_nonprime _ hf.2.1 hknp)
    rw [fourPrimeBand_block Z p q r s t b hp hq hr hs hpq hqr hsf hb, abs_mul, hmu, one_mul] at hh
    exact hh
  unfold crossingBandBound crossingMass
  rw [← sum_sdiff hsub, add_mul]
  nlinarith [hband]

theorem crossingBandBound_le_crossingMass (Z p q r s t : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r) (hsf : Squarefree (((p*q)*(r*s))*t)) :
    crossingBandBound Z p q r s t ≤
      crossingMass Z ((p*q)*(r*s)) t * Real.log ((((p*q)*(r*s))*t : ℕ) : ℝ) := by
  have hsave := mul_nonneg (sub_nonneg.mpr (bandMobius_abs_le_card Z p q r s t))
    (abs_nonneg (Real.log (s : ℝ) - Real.log (((p*q)*r : ℕ) : ℝ)))
  have hh := crossingBandBound_add_saving_le_crossingMass Z p q r s t hp hq hr hs hpq hqr hsf
  linarith

end GoldbachCircleToolkit.MobiusPrimePairBlock
