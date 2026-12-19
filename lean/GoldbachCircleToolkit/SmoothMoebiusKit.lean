import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth numbers from Möbius sums over rough divisors

For a cutoff `s`, smooth integers have all prime factors at most `s` and rough
integers have all prime factors strictly above `s`. Both sets contain `1`.
In `smooth_count` the sum of `μ(d) ⌊Y/d⌋` over rough `d ≤ Y` counts the positive
smooth integers up to `Y`. The bounds in `smooth_error` separate the two signs of
the rounding error and omit all divisors of `Y`.

Original formalization by githubofhuo with OpenAI GPT-6 via Codex.
Released under the Apache License 2.0. See LICENSE.
-/

namespace GoldbachCircleToolkit.SmoothMoebius

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The indicator of positive integers whose prime factors all exceed `s`. -/
def roughWeight (s : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun d => if d ≠ 0 ∧ ∀ p ∈ d.primeFactors, s < p then 1 else 0, by simp⟩

/-- On positive inputs, only the prime factors need to be tested. -/
theorem roughWeight_pos (s : ℕ) {d : ℕ} (hd : d ≠ 0) :
    roughWeight s d = if ∀ p ∈ d.primeFactors, s < p then 1 else 0 := by
  change (if d ≠ 0 ∧ ∀ p ∈ d.primeFactors, s < p then (1 : ℤ) else 0) = _
  by_cases h : ∀ p ∈ d.primeFactors, s < p
  · rw [ite_eq_left ⟨hd, h⟩, ite_eq_left h]
  · rw [ite_eq_right (fun hh => h hh.2), ite_eq_right h]

/-- The unit is rough for every cutoff, independently of the value of `Nat.minFac 1`. -/
theorem roughWeight_minFac (s : ℕ) {d : ℕ} (hd : d ≠ 0) :
    roughWeight s d = if d = 1 ∨ s < d.minFac then 1 else 0 := by
  rw [roughWeight_pos s hd]
  have h : (∀ p ∈ d.primeFactors, s < p) ↔ d = 1 ∨ s < d.minFac := by
    constructor
    · intro h
      by_cases h1 : d = 1
      · exact Or.inl h1
      exact Or.inr (h _ (Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime h1, Nat.minFac_dvd d, hd⟩))
    · rintro (rfl | h) p hp
      · simp at hp
      obtain ⟨hp', hpd, _⟩ := Nat.mem_primeFactors.mp hp
      exact h.trans_le (Nat.minFac_le_of_dvd hp'.one_lt hpd)
  simp only [h]

/-- Roughness is multiplicative under coprime products. -/
theorem roughWeight_mult (s : ℕ) : IsMultiplicative (roughWeight s) := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [roughWeight], fun {a b} ha hb _ => ?_⟩
  rw [roughWeight_pos s (mul_ne_zero ha hb), roughWeight_pos s ha, roughWeight_pos s hb,
    Nat.primeFactors_mul ha hb]
  simp only [Finset.forall_mem_union]
  split_ifs <;> simp_all

/-- Summing Möbius over rough divisors detects integers with no prime factor above `s`. -/
theorem rough_divisor_sum (s : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors with d = 1 ∨ s < d.minFac, μ d) =
      if ∀ p ∈ n.primeFactors, p ≤ s then 1 else 0 := by
  have h := (roughWeight_mult s).prodPrimeFactors_one_sub (roughWeight s) hn
  rw [sum_filter]
  trans ∑ d ∈ n.divisors, (μ d : ℤ) * roughWeight s d
  · refine sum_congr rfl fun d hd => ?_
    rw [roughWeight_minFac s (Nat.pos_of_mem_divisors hd).ne']
    split_ifs <;> simp
  simp only [Int.cast_id] at h
  rw [← h]
  split_ifs with hsmall
  · apply prod_eq_one
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    rw [roughWeight_minFac s hp'.ne_zero, hp'.minFac_eq]
    simp [hp'.ne_one, not_lt.mpr (hsmall p hp)]
  obtain ⟨p, hp⟩ := not_forall.mp hsmall
  obtain ⟨hp, hps⟩ := not_forall.mp hp
  have hps := lt_of_not_ge hps
  apply prod_eq_zero hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  rw [roughWeight_minFac s hp'.ne_zero, hp'.minFac_eq]
  simp [hps]

/-- Double count the pairs `(d,n)` with `d` rough, `d ∣ n` and `1 ≤ n ≤ Y`, weighting each by `μ d`. -/
theorem smooth_count (s Y : ℕ) :
    (∑ d ∈ (Icc 1 Y).filter (fun d => d = 1 ∨ s < d.minFac), μ d * (↑(Y / d) : ℤ)) =
      (((Icc 1 Y).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ s)).card : ℤ) := by
  have hmul (d : ℕ) :
      μ d * (↑(Y / d) : ℤ) = ∑ n ∈ Icc 1 Y, if d ∣ n then μ d else 0 := by
    have hf : ((Icc 1 Y).filter (fun n => d ∣ n)) =
        (range Y.succ).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
      ext n
      simp only [mem_filter, mem_Icc, mem_range]
      omega
    rw [← sum_filter, sum_const, hf, Nat.card_multiples', nsmul_eq_mul, mul_comm]
  simp_rw [hmul]
  rw [sum_comm, ← sum_boole]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hn1, hnY⟩ := mem_Icc.mp hn
  have hn0 : 0 < n := hn1
  rw [← sum_filter, ← rough_divisor_sum s hn0.ne']
  refine sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, hr⟩, hd⟩
    exact ⟨⟨hd, hn0.ne'⟩, hr⟩
  rintro ⟨⟨hd, _⟩, hr⟩
  exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd hn0, (Nat.le_of_dvd hn0 hd).trans hnY⟩, hr⟩, hd⟩

/-- Removing one floor costs less than a unit in the direction given by the sign
of the Möbius value. Exact divisors have no rounding error. -/
theorem floor_error (Y : ℕ) {d : ℕ} (hd : 0 < d) :
    let e := (Y : ℝ) * ((μ d : ℝ) / d) - (μ d : ℝ) * (↑(Y / d) : ℝ)
    (-(if ¬ d ∣ Y ∧ μ d = -1 then (1 : ℝ) else 0)) ≤ e ∧
      e ≤ (if ¬ d ∣ Y ∧ μ d = 1 then (1 : ℝ) else 0) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have he : (Y : ℝ) * ((μ d : ℝ) / d) - (μ d : ℝ) * (↑(Y / d) : ℝ) =
      (μ d : ℝ) * ((Y : ℝ) / d - (↑(Y / d) : ℝ)) := by ring
  dsimp only
  rw [he]
  by_cases h : d ∣ Y
  · have hdiv : (Y : ℝ) / d = (↑(Y / d) : ℝ) := by
      rw [div_eq_iff hdr.ne']
      exact_mod_cast (Nat.div_mul_cancel h).symm
    simp [hdiv, h]
  have hlo : (↑(Y / d) : ℝ) ≤ (Y : ℝ) / d := by
    rw [le_div_iff₀ hdr]
    exact_mod_cast Nat.div_mul_le_self Y d
  have hhi : (Y : ℝ) / d < (↑(Y / d) : ℝ) + 1 := by
    rw [div_lt_iff₀ hdr, add_mul, one_mul]
    exact_mod_cast Nat.lt_div_mul_add hd
  rcases moebius_eq_or d with hm | hm | hm <;> simp [hm, h] <;> constructor <;> linarith

/-- Two-sided error for the reciprocal sum. Only nondivisors with the corresponding
Möbius sign contribute to each side. This includes the empty range at `Y = 0`. -/
theorem smooth_error (s Y : ℕ) :
    let R := (Icc 1 Y).filter (fun d => d = 1 ∨ s < d.minFac)
    let E := (Y : ℝ) * (∑ d ∈ R, (μ d : ℝ) / d) -
      (((Icc 1 Y).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ s)).card : ℝ)
    (-((R.filter (fun d => ¬ d ∣ Y ∧ μ d = -1)).card : ℝ)) ≤ E ∧
      E ≤ ((R.filter (fun d => ¬ d ∣ Y ∧ μ d = 1)).card : ℝ) := by
  intro R E
  have h := congrArg (fun z : ℤ => (z : ℝ)) (smooth_count s Y)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h
  have he : E = ∑ d ∈ R, ((Y : ℝ) * ((μ d : ℝ) / d) - (μ d : ℝ) * (↑(Y / d) : ℝ)) := by
    unfold E
    rw [← h, mul_sum, sum_sub_distrib]
  rw [he, ← sum_boole, ← sum_neg_distrib, ← sum_boole]
  have hd (d : ℕ) (h : d ∈ R) : 0 < d := (mem_Icc.mp (mem_filter.mp h).1).1
  exact ⟨sum_le_sum fun d h => (floor_error Y (hd d h)).1,
    sum_le_sum fun d h => (floor_error Y (hd d h)).2⟩

/-- A lower bound independent of the number of smooth integers. -/
theorem rough_reciprocal_lower (s Y : ℕ) (hY : 0 < Y) :
    let R := (Icc 1 Y).filter (fun d => d = 1 ∨ s < d.minFac)
    (-((R.filter (fun d => ¬ d ∣ Y ∧ μ d = -1)).card : ℝ)) / Y ≤
      ∑ d ∈ R, (μ d : ℝ) / d := by
  intro R
  rw [div_le_iff₀ (by exact_mod_cast hY : (0 : ℝ) < Y), mul_comm]
  exact le_trans (smooth_error s Y).1 (sub_le_self _ (Nat.cast_nonneg _))

end GoldbachCircleToolkit.SmoothMoebius
