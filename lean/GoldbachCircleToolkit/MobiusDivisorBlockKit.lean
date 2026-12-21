/-
Copyright (c) 2026 hongwei-2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Mathlib.Data.Finset.NatDivisors

/-! Finite boundary identities for truncated Möbius logarithmic divisor sums.
Complete blocks with vanishing von Mangoldt value cancel exactly. These
pointwise statements do not assert cancellation in an outer average. -/
open Finset
open scoped Classical Pointwise

namespace GoldbachCircleToolkit.MobiusDivisorBlock

noncomputable def truncatedLog (Z n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => d ≤ Z),
    (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)

noncomputable def logTail (Z n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => Z < d),
    (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)

theorem sum_moebius_divisors (s : ℕ) :
    (∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℝ)) = if s = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℤ => F s)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply] at h
  exact_mod_cast h

theorem full_log_sum (s : ℕ) :
    (∑ k ∈ s.divisors, (ArithmeticFunction.moebius k : ℝ)*Real.log ((s/k : ℕ) : ℝ)) =
      ArithmeticFunction.vonMangoldt s := by
  have hh := congrArg (fun f : ArithmeticFunction ℝ => f s)
    ArithmeticFunction.moebius_mul_log_eq_vonMangoldt
  simp only [ArithmeticFunction.mul_apply,ArithmeticFunction.log_apply,
    ArithmeticFunction.intCoe_apply] at hh
  rw [Nat.sum_divisorsAntidiagonal (fun a b =>
    (ArithmeticFunction.moebius a : ℝ)*Real.log (b : ℝ))] at hh
  exact hh

theorem sum_divisors_coprime {α : Type*} [AddCommMonoid α]
    (A b : ℕ) (hc : A.Coprime b) (F : ℕ → α) :
    (∑ d ∈ (A*b).divisors, F d) = ∑ u ∈ A.divisors, ∑ v ∈ b.divisors, F (u*v) := by
  rw [Nat.divisors_mul,Finset.mul_def,sum_image hc.mul_injOn_divisors,sum_product]

theorem quotient_product (A b u v : ℕ) (hu : u ∣ A) (hv : v ∣ b) (hu0 : 0 < u) (hv0 : 0 < v) :
    (A*b)/(u*v) = (A/u)*(b/v) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hu0 hv0)
  calc
    _ = A*b := Nat.mul_div_cancel' (Nat.mul_dvd_mul hu hv)
    _ = (u*(A/u))*(v*(b/v)) := by rw [Nat.mul_div_cancel' hu,Nat.mul_div_cancel' hv]
    _ = _ := by ring

theorem complete_block (s m : ℕ) (hs : 1 < s) (hm : 0 < m) :
    (∑ u ∈ s.divisors, (ArithmeticFunction.moebius u : ℝ)*
      Real.log (((s/u)*m : ℕ) : ℝ)) = ArithmeticFunction.vonMangoldt s := by
  calc
    _ = (∑ u ∈ s.divisors, (ArithmeticFunction.moebius u : ℝ)*Real.log ((s/u : ℕ) : ℝ))+
        (∑ u ∈ s.divisors, (ArithmeticFunction.moebius u : ℝ))*Real.log (m : ℝ) := by
      rw [sum_mul,←sum_add_distrib]
      apply sum_congr rfl
      intro u hu
      have hup := Nat.pos_of_mem_divisors hu
      have hsu : 0 < s/u := Nat.div_pos
        (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hu)) hup
      rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
      ring
    _ = _ := by
      rw [full_log_sum,sum_moebius_divisors,
        ite_eq_right (by omega : s ≠ 1),zero_mul,add_zero]

noncomputable def partialBlock (Z s t b : ℕ) : ℝ :=
  ∑ u ∈ s.divisors, if u*b ≤ Z then
    (ArithmeticFunction.moebius (u*b) : ℝ)*Real.log (((s*t)/(u*b) : ℕ) : ℝ) else 0

def boundary (Z s t : ℕ) : Finset ℕ :=
  t.divisors.filter (fun b => b ≤ Z ∧ Z < s*b)

theorem complete_partialBlock (Z s t b : ℕ) (hs : 1 < s) (ht : 0 < t)
    (hc : s.Coprime t) (hb : b ∈ t.divisors) (hcut : s*b ≤ Z) :
    partialBlock Z s t b = (ArithmeticFunction.moebius b : ℝ)*
      ArithmeticFunction.vonMangoldt s := by
  have hbp := Nat.pos_of_mem_divisors hb
  have hbt := Nat.dvd_of_mem_divisors hb
  calc
    _ = (ArithmeticFunction.moebius b : ℝ)*
        ∑ u ∈ s.divisors, (ArithmeticFunction.moebius u : ℝ)*
          Real.log (((s/u)*(t/b) : ℕ) : ℝ) := by
      unfold partialBlock
      rw [mul_sum]
      apply sum_congr rfl
      intro u hu
      have hus := Nat.dvd_of_mem_divisors hu
      have hup := Nat.pos_of_mem_divisors hu
      have huZ := (Nat.mul_le_mul_right b (Nat.le_of_dvd (by omega) hus)).trans hcut
      have hmu : (ArithmeticFunction.moebius (u*b) : ℝ) =
          (ArithmeticFunction.moebius u : ℝ)*(ArithmeticFunction.moebius b : ℝ) := by
        exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
          ((hc.coprime_dvd_left hus).coprime_dvd_right hbt)
      rw [ite_eq_left huZ,hmu,
        quotient_product s t u b hus hbt hup hbp]
      ring
    _ = _ := by rw [complete_block s (t/b) hs
      (Nat.div_pos (Nat.le_of_dvd ht hbt) hbp)]

theorem partialBlock_zero_above (Z s t b : ℕ) (hb : Z < b) : partialBlock Z s t b = 0 := by
  unfold partialBlock
  apply sum_eq_zero
  intro u hu
  have hup := Nat.pos_of_mem_divisors hu
  have hbu : b ≤ u*b := by nlinarith
  exact ite_eq_right (fun hh => (not_lt_of_ge (hbu.trans hh)) hb)

theorem partialBlock_abs_le (Z s t b : ℕ) (hs : 0 < s) (ht : 0 < t)
    (hb : b ∈ t.divisors) :
    |partialBlock Z s t b| ≤ (s.divisors.card : ℝ)*Real.log ((s*t : ℕ) : ℝ) := by
  have hbp := Nat.pos_of_mem_divisors hb
  have hbt := Nat.dvd_of_mem_divisors hb
  have hst := Nat.mul_pos hs ht
  unfold partialBlock
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _u ∈ s.divisors, Real.log ((s*t : ℕ) : ℝ) := by
      apply sum_le_sum
      intro u hu
      by_cases hh : u*b ≤ Z
      · rw [ite_eq_left hh,abs_mul]
        have hup := Nat.pos_of_mem_divisors hu
        have hdiv := Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hu) hbt
        have hpos := Nat.div_pos (Nat.le_of_dvd hst hdiv) (Nat.mul_pos hup hbp)
        have hlog : |Real.log (((s*t)/(u*b) : ℕ) : ℝ)| ≤ Real.log ((s*t : ℕ) : ℝ) := by
          rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
          exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.div_le_self (s*t) (u*b))
        have hmu : |(ArithmeticFunction.moebius (u*b) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := u*b)
        exact (mul_le_mul hmu hlog (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
      · rw [ite_eq_right hh,abs_zero]
        exact Real.log_natCast_nonneg _
    _ = _ := by rw [sum_const,nsmul_eq_mul]

/-- The cutoff and its strict complement partition the full logarithmic sum. -/
theorem truncatedLog_add_logTail (Z n : ℕ) :
    truncatedLog Z n + logTail Z n = ArithmeticFunction.vonMangoldt n := by
  simpa only [truncatedLog, logTail, not_le] using
    (sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ Z)
      (fun d => (ArithmeticFunction.moebius d : ℝ) *
        Real.log ((n / d : ℕ) : ℝ))).trans (full_log_sum n)

/-- Only blocks crossing the cutoff survive when the complete block sum vanishes. -/
theorem truncatedLog_eq_boundary (Z s t : ℕ) (hs : 1 < s) (ht : 0 < t)
    (hc : s.Coprime t) (hΛ : ArithmeticFunction.vonMangoldt s = 0) :
    truncatedLog Z (s*t) = ∑ b ∈ boundary Z s t, partialBlock Z s t b := by
  have hshort : truncatedLog Z (s*t) =
      ∑ b ∈ t.divisors, partialBlock Z s t b := by
    unfold truncatedLog partialBlock
    rw [sum_filter, sum_divisors_coprime s t hc, sum_comm]
  rw [hshort]
  symm
  apply sum_subset (filter_subset _ _)
  intro b hb hnot
  have hnot' : ¬(b ≤ Z ∧ Z < s*b) := by
    simpa only [boundary, mem_filter, hb, true_and] using hnot
  by_cases hbZ : b ≤ Z
  · have hcut : s*b ≤ Z := le_of_not_gt (fun hh => hnot' ⟨hbZ, hh⟩)
    rw [complete_partialBlock Z s t b hs ht hc hb hcut, hΛ, mul_zero]
  · exact partialBlock_zero_above Z s t b (lt_of_not_ge hbZ)

theorem vonMangoldt_zero_of_squarefree_nonprime (n : ℕ) (hsf : Squarefree n)
    (hnp : ¬n.Prime) : ArithmeticFunction.vonMangoldt n = 0 := by
  by_contra hh
  exact hnp (Nat.squarefree_and_prime_pow_iff_prime.mp
    ⟨hsf, ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hh⟩)

/-- The complementary logarithmic tail has the opposite boundary sum. -/
theorem logTail_eq_neg_boundary (Z s t : ℕ) (hsf : Squarefree (s*t))
    (hnp : ¬(s*t).Prime) (hs : 1 < s) (hsnp : ¬s.Prime) :
    logTail Z (s*t) = -∑ b ∈ boundary Z s t, partialBlock Z s t b := by
  have hp := Nat.squarefree_mul_iff.mp hsf
  have hh := truncatedLog_add_logTail Z (s*t)
  rw [truncatedLog_eq_boundary Z s t hs hp.2.2.ne_zero.bot_lt hp.1
    (vonMangoldt_zero_of_squarefree_nonprime s hp.2.1 hsnp),
    vonMangoldt_zero_of_squarefree_nonprime (s*t) hsf hnp] at hh
  linarith

/-- The smaller of the two complementary divisor populations in one block. -/
def smallerSide (Z s b : ℕ) : ℕ :=
  min (s.divisors.filter (fun u => u*b ≤ Z)).card
      (s.divisors.filter (fun u => Z < u*b)).card

theorem partialBlock_complement (Z s t b : ℕ) (hs : 1 < s) (ht : 0 < t)
    (hc : s.Coprime t) (hb : b ∈ t.divisors)
    (hΛ : ArithmeticFunction.vonMangoldt s = 0) :
    partialBlock Z s t b = -∑ u ∈ s.divisors.filter (fun u => Z < u*b),
      (ArithmeticFunction.moebius (u*b) : ℝ) *
        Real.log (((s*t)/(u*b) : ℕ) : ℝ) := by
  have hfull := complete_partialBlock (s*b) s t b hs ht hc hb le_rfl
  rw [hΛ, mul_zero] at hfull
  have hsplit : partialBlock Z s t b +
      (∑ u ∈ s.divisors.filter (fun u => Z < u*b),
        (ArithmeticFunction.moebius (u*b) : ℝ) *
          Real.log (((s*t)/(u*b) : ℕ) : ℝ)) = 0 := by
    calc
      _ = ∑ u ∈ s.divisors, (ArithmeticFunction.moebius (u*b) : ℝ) *
            Real.log (((s*t)/(u*b) : ℕ) : ℝ) := by
        simpa only [partialBlock, sum_filter, not_le] using
          sum_filter_add_sum_filter_not s.divisors (fun u => u*b ≤ Z)
            (fun u => (ArithmeticFunction.moebius (u*b) : ℝ) *
              Real.log (((s*t)/(u*b) : ℕ) : ℝ))
      _ = partialBlock (s*b) s t b := by
        unfold partialBlock
        apply sum_congr rfl
        intro u hu
        rw [ite_eq_left (Nat.mul_le_mul_right b
          (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hu)))]
      _ = 0 := hfull
  linarith

/-- A termwise bound summed over any selected subset of a divisor block. -/
theorem block_subset_abs_le (s t b : ℕ) (hs : 0 < s) (ht : 0 < t)
    (hb : b ∈ t.divisors) (U : Finset ℕ) (hU : U ⊆ s.divisors) :
    |∑ u ∈ U, (ArithmeticFunction.moebius (u*b) : ℝ) *
      Real.log (((s*t)/(u*b) : ℕ) : ℝ)| ≤
      (U.card : ℝ) * Real.log ((s*t : ℕ) : ℝ) := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _u ∈ U, Real.log ((s*t : ℕ) : ℝ) := by
      apply sum_le_sum
      intro u hu
      rw [abs_mul]
      have hud := hU hu
      have hdiv := Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hud)
        (Nat.dvd_of_mem_divisors hb)
      have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hs ht) hdiv)
        (Nat.mul_pos (Nat.pos_of_mem_divisors hud) (Nat.pos_of_mem_divisors hb))
      have hlog : |Real.log (((s*t)/(u*b) : ℕ) : ℝ)| ≤
          Real.log ((s*t : ℕ) : ℝ) := by
        rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
        exact Real.log_le_log (by exact_mod_cast hpos)
          (by exact_mod_cast Nat.div_le_self (s*t) (u*b))
      have hmu : |(ArithmeticFunction.moebius (u*b) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := u*b)
      exact (mul_le_mul hmu hlog (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Use either side of the cutoff, selecting the smaller population. -/
theorem partialBlock_abs_le_smallerSide (Z s t b : ℕ) (hs : 1 < s) (ht : 0 < t)
    (hc : s.Coprime t) (hb : b ∈ t.divisors)
    (hΛ : ArithmeticFunction.vonMangoldt s = 0) :
    |partialBlock Z s t b| ≤
      (smallerSide Z s b : ℝ) * Real.log ((s*t : ℕ) : ℝ) := by
  have hlo : |partialBlock Z s t b| ≤
      ((s.divisors.filter (fun u => u*b ≤ Z)).card : ℝ) *
        Real.log ((s*t : ℕ) : ℝ) := by
    simpa only [partialBlock, sum_filter] using
      block_subset_abs_le s t b (by omega) ht hb
        (s.divisors.filter (fun u => u*b ≤ Z)) (filter_subset _ _)
  have hhi : |partialBlock Z s t b| ≤
      ((s.divisors.filter (fun u => Z < u*b)).card : ℝ) *
        Real.log ((s*t : ℕ) : ℝ) := by
    rw [partialBlock_complement Z s t b hs ht hc hb hΛ, abs_neg]
    exact block_subset_abs_le s t b (by omega) ht hb _ (filter_subset _ _)
  unfold smallerSide
  by_cases h : (s.divisors.filter (fun u => u*b ≤ Z)).card ≤
      (s.divisors.filter (fun u => Z < u*b)).card
  · simpa only [min_eq_left h] using hlo
  · simpa only [min_eq_right (le_of_not_ge h)] using hhi

/-- Boundary localization with the smaller-side population of every block retained. -/
theorem truncatedLog_abs_le_boundary_mass (Z s t : ℕ) (hs : 1 < s) (ht : 0 < t)
    (hc : s.Coprime t) (hΛ : ArithmeticFunction.vonMangoldt s = 0) :
    |truncatedLog Z (s*t)| ≤
      (∑ b ∈ boundary Z s t, (smallerSide Z s b : ℝ)) *
        Real.log ((s*t : ℕ) : ℝ) := by
  rw [truncatedLog_eq_boundary Z s t hs ht hc hΛ, sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun b hb =>
    partialBlock_abs_le_smallerSide Z s t b hs ht hc (mem_filter.mp hb).1 hΛ))

theorem two_mul_smallerSide_le (Z s b : ℕ) :
    2 * smallerSide Z s b ≤ s.divisors.card := by
  have hcard : (s.divisors.filter (fun u => u*b ≤ Z)).card +
      (s.divisors.filter (fun u => Z < u*b)).card = s.divisors.card := by
    simpa only [not_le] using
      card_filter_add_card_filter_not (s := s.divisors) (fun u => u*b ≤ Z)
  have hlo := min_le_left (s.divisors.filter (fun u => u*b ≤ Z)).card
    (s.divisors.filter (fun u => Z < u*b)).card
  have hhi := min_le_right (s.divisors.filter (fun u => u*b ≤ Z)).card
    (s.divisors.filter (fun u => Z < u*b)).card
  unfold smallerSide
  omega

theorem logTail_abs_le_boundary_mass (Z s t : ℕ) (hsf : Squarefree (s*t))
    (hnp : ¬(s*t).Prime) (hs : 1 < s) (hsnp : ¬s.Prime) :
    |logTail Z (s*t)| ≤
      (∑ b ∈ boundary Z s t, (smallerSide Z s b : ℝ)) *
        Real.log ((s*t : ℕ) : ℝ) := by
  have hp := Nat.squarefree_mul_iff.mp hsf
  rw [logTail_eq_neg_boundary Z s t hsf hnp hs hsnp, abs_neg]
  have hh := truncatedLog_abs_le_boundary_mass Z s t hs hp.2.2.ne_zero.bot_lt hp.1
    (vonMangoldt_zero_of_squarefree_nonprime s hp.2.1 hsnp)
  rwa [truncatedLog_eq_boundary Z s t hs hp.2.2.ne_zero.bot_lt hp.1
    (vonMangoldt_zero_of_squarefree_nonprime s hp.2.1 hsnp)] at hh

theorem truncatedLog_zero_of_block_gap (Z s t : ℕ) (hs : 1 < s) (ht : 0 < t)
    (hc : s.Coprime t) (hΛ : ArithmeticFunction.vonMangoldt s = 0)
    (hgap : ∀ b ∈ t.divisors, b ≤ Z → s*b ≤ Z) : truncatedLog Z (s*t) = 0 := by
  rw [truncatedLog_eq_boundary Z s t hs ht hc hΛ]
  apply sum_eq_zero
  intro b hb
  obtain ⟨hb, hbZ, hZ⟩ := mem_filter.mp hb
  exact ((not_lt_of_ge (hgap b hb hbZ)) hZ).elim

end GoldbachCircleToolkit.MobiusDivisorBlock
