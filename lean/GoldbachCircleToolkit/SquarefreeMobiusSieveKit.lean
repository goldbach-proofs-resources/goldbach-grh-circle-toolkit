/-
Copyright (c) 2026 LogTruSoul. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from the author's independent Goldbach release, commit
388a5f38310981e6fec4bacf7f70c546f02f2adf. See the attribution card.
-/
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-! Elementary squarefree tests, square-divisor inversion, and finite Möbius counts. -/

open Classical Finset
open scoped BigOperators

namespace GoldbachCircleToolkit.SquarefreeMobiusSieve

/-- In these two residue classes of the constant, doubling preserves
squarefreeness of the shifted square. -/
theorem squarefree_two_mul_square_add_iff (m c : ℤ)
    (hc : c % 4 = 0 ∨ c % 4 = 3) :
    Squarefree (2 * (m ^ 2 + c)) ↔ Squarefree (m ^ 2 + c) := by
  constructor
  · exact Squarefree.of_mul_right
  · intro hs
    have hfour := (Int.squarefree_iff_prime_sq_not_dvd.mp hs) 2 Nat.prime_two
    norm_num at hfour
    rw [Int.dvd_iff_emod_eq_zero] at hfour
    have hsquare := Int.sq_emod_four m
    have hadd := Int.add_emod (m ^ 2) c 4
    have hparity := Int.emod_two_eq_zero_or_one m
    refine squarefree_mul_iff.mpr ⟨?_, Int.prime_two.squarefree, hs⟩
    apply Int.prime_two.irreducible.isRelPrime_iff_not_dvd.mpr
    intro htwo
    have heven := Int.dvd_iff_emod_eq_zero.mp htwo
    omega

private def squareDivisorIndicator (n : ℕ) (hn : n ≠ 0) : ArithmeticFunction ℤ :=
  ⟨fun d => if d ^ 2 ∣ n then 1 else 0, by simp [hn]⟩

private theorem squareDivisorIndicator_mult (n : ℕ) (hn : n ≠ 0) :
    (squareDivisorIndicator n hn).IsMultiplicative := by
  constructor
  · simp [squareDivisorIndicator]
  · intro a b hab
    have hdiv : (a * b) ^ 2 ∣ n ↔ a ^ 2 ∣ n ∧ b ^ 2 ∣ n := by
      rw [mul_pow]
      constructor
      · intro h
        exact ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩
      · rintro ⟨ha, hb⟩
        exact (hab.pow 2 2).mul_dvd_of_dvd_of_dvd ha hb
    simp only [squareDivisorIndicator, ArithmeticFunction.coe_mk, hdiv]
    by_cases ha : a ^ 2 ∣ n <;> by_cases hb : b ^ 2 ∣ n <;> simp [ha, hb]

/-- Squarefree sieve inversion over the divisors of a positive integer. -/
theorem moebius_sq_eq_sum_sq_dvd {n : ℕ} (hn : n ≠ 0) :
    (ArithmeticFunction.moebius n) ^ 2 =
      ∑ d ∈ n.divisors, if d ^ 2 ∣ n then ArithmeticFunction.moebius d else 0 := by
  classical
  let f := squareDivisorIndicator n hn
  have hprod := (squareDivisorIndicator_mult n hn).prodPrimeFactors_one_sub f hn
  norm_cast at hprod
  have hsum :
      (∑ d ∈ n.divisors, ArithmeticFunction.moebius d * f d) =
        ∑ d ∈ n.divisors, if d ^ 2 ∣ n then ArithmeticFunction.moebius d else 0 := by
    apply sum_congr rfl
    intro d _
    dsimp [f, squareDivisorIndicator]
    split_ifs <;> simp
  rw [hsum] at hprod
  rw [← hprod, ArithmeticFunction.moebius_sq]
  by_cases hs : Squarefree n
  · rw [ite_eq_left hs]
    symm
    apply prod_eq_one
    intro p hp
    have hpn : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hnot : ¬ p ^ 2 ∣ n := by
      simpa only [pow_two] using Nat.squarefree_iff_prime_squarefree.mp hs p hpn
    simp [f, squareDivisorIndicator, hnot]
  · rw [ite_eq_right hs]
    have hnot : ¬ ∀ p, p.Prime → ¬ p * p ∣ n := by
      intro h
      exact hs (Nat.squarefree_iff_prime_squarefree.mpr h)
    push Not at hnot
    obtain ⟨p, hp, hps⟩ := hnot
    have hp2 : p ^ 2 ∣ n := by simpa only [pow_two] using hps
    have hpn : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2, hn⟩
    symm
    exact prod_eq_zero hpn (by simp [f, squareDivisorIndicator, hp2])

/-- The same sieve identity on the natural interval up to the integer square root. -/
theorem moebius_sq_eq_sum_sqrt {n : ℕ} (hn : n ≠ 0) :
    (ArithmeticFunction.moebius n) ^ 2 =
      ∑ d ∈ Icc 1 (Nat.sqrt n), if d ^ 2 ∣ n then ArithmeticFunction.moebius d else 0 := by
  classical
  rw [moebius_sq_eq_sum_sq_dvd hn]
  apply sum_bij_ne_zero (fun d _ _ => d)
  · intro d hd hval
    have hd2 : d ^ 2 ∣ n := by
      by_contra h
      simp [h] at hval
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
      Nat.le_sqrt'.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd2)⟩
  · intro a _ _ b _ _ hab
    exact hab
  · intro d _ hval
    have hd2 : d ^ 2 ∣ n := by
      by_contra h
      simp [h] at hval
    exact ⟨d, Nat.mem_divisors.mpr ⟨(dvd_pow_self d (by decide : 2 ≠ 0)).trans hd2, hn⟩,
      hval, rfl⟩
  · intro d _ _
    rfl

/-- Count indices giving a designated Möbius value, with multiplicity under the map. -/
noncomputable def mobiusCount {α : Type*} (s : Finset α) (f : α → ℕ) (a : ℤ) : ℕ :=
  (s.filter (fun x => ArithmeticFunction.moebius (f x) = a)).card

/-- Count indices whose image is squarefree. -/
noncomputable def squarefreeCount {α : Type*} (s : Finset α) (f : α → ℕ) : ℕ :=
  (s.filter (fun x => Squarefree (f x))).card

/-- Signed Möbius sum over the indices. -/
noncomputable def mobiusSum {α : Type*} (s : Finset α) (f : α → ℕ) : ℝ :=
  ∑ x ∈ s, (ArithmeticFunction.moebius (f x) : ℝ)

private theorem mobiusCount_eq_sum {α : Type*} (s : Finset α) (f : α → ℕ) (a : ℤ) :
    (mobiusCount s f a : ℝ) =
      ∑ x ∈ s, if ArithmeticFunction.moebius (f x) = a then (1 : ℝ) else 0 := by
  classical
  simp only [mobiusCount, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem squarefreeCount_eq_sum {α : Type*} (s : Finset α) (f : α → ℕ) :
    (squarefreeCount s f : ℝ) =
      ∑ x ∈ s, if ArithmeticFunction.moebius (f x) ≠ 0 then (1 : ℝ) else 0 := by
  classical
  simp only [squarefreeCount, ← ArithmeticFunction.moebius_ne_zero_iff_squarefree,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Exact positive, negative and zero counts on any finite family of natural numbers. -/
theorem mobius_counts {α : Type*} (s : Finset α) (f : α → ℕ) :
    (mobiusCount s f 1 : ℝ) = ((squarefreeCount s f : ℝ) + mobiusSum s f) / 2 ∧
    (mobiusCount s f (-1) : ℝ) = ((squarefreeCount s f : ℝ) - mobiusSum s f) / 2 ∧
    (mobiusCount s f 0 : ℝ) = (s.card : ℝ) - squarefreeCount s f := by
  classical
  have hvalues (x : α) : ArithmeticFunction.moebius (f x) = 0 ∨
      ArithmeticFunction.moebius (f x) = 1 ∨ ArithmeticFunction.moebius (f x) = -1 := by
    have h := abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n := f x))
    omega
  have hsq : (squarefreeCount s f : ℝ) = (mobiusCount s f 1 : ℝ) + mobiusCount s f (-1) := by
    rw [squarefreeCount_eq_sum, mobiusCount_eq_sum, mobiusCount_eq_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rcases hvalues x with h | h | h <;> simp [h]
  have hsign : mobiusSum s f = (mobiusCount s f 1 : ℝ) - mobiusCount s f (-1) := by
    rw [mobiusSum, mobiusCount_eq_sum, mobiusCount_eq_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rcases hvalues x with h | h | h <;> simp [h]
  have hz : (mobiusCount s f 0 : ℝ) + squarefreeCount s f = s.card := by
    rw [mobiusCount_eq_sum, squarefreeCount_eq_sum, ← sum_add_distrib]
    calc
      _ = ∑ _x ∈ s, (1 : ℝ) := by
        apply sum_congr rfl
        intro x _
        by_cases h : ArithmeticFunction.moebius (f x) = 0 <;> simp [h]
      _ = _ := by simp
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Transfer a squarefree count estimate and a signed Möbius estimate, retaining their
separate absolute errors. -/
theorem mobius_counts_error {α : Type*} (s : Finset α) (f : α → ℕ) (M eQ eU : ℝ)
    (hQ : |(squarefreeCount s f : ℝ) - M| ≤ eQ) (hU : |mobiusSum s f| ≤ eU) :
    |(mobiusCount s f 1 : ℝ) - M / 2| ≤ (eQ + eU) / 2 ∧
    |(mobiusCount s f (-1) : ℝ) - M / 2| ≤ (eQ + eU) / 2 ∧
    |(mobiusCount s f 0 : ℝ) - ((s.card : ℝ) - M)| ≤ eQ := by
  obtain ⟨hp, hn, hz⟩ := mobius_counts s f
  obtain ⟨hQl, hQu⟩ := abs_le.mp hQ
  obtain ⟨hUl, hUu⟩ := abs_le.mp hU
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end GoldbachCircleToolkit.SquarefreeMobiusSieve
