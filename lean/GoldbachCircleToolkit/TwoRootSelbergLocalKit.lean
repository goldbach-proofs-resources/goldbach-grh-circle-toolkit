/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import Mathlib

/-!
# Two-Linear-Form Local Root Counts, Local Selberg Comparisons, and Rankin–Markov Euler Truncation

Elementary sieve infrastructure for dimension-two linear forms and uniform truncated
Euler-product lower bounds:

1. `two_linear_form_root_count`: given two linear forms `p₀ + q * k` and `q₀ - m * k`
   with determinant relation `q * q₀ + m * p₀ = N` and a prime `ℓ` not dividing `q`,
   computes the exact number of roots `k ∈ ZMod ℓ` of `(p₀ + q * k) * (q₀ - m * k) = 0`:
   * `ℓ` if `ℓ ∣ m ∧ ℓ ∣ N`,
   * `1` if `(ℓ ∣ m ∧ ¬ ℓ ∣ N) ∨ (¬ ℓ ∣ m ∧ ℓ ∣ N)`,
   * `2` if `¬ ℓ ∣ m ∧ ¬ ℓ ∣ N`.
2. `replace_one_factor_lower`, `odd_prime_two_root_local_ratio`, and
   `iterate_local_replacements`: monotone local-factor replacement inequalities for
   comparing truncated sieve denominators with exceptional primes.
3. `powerset_prod_eq_prod_one_add`, `euler_truncation_tail_markov`,
   `euler_truncation_lower_bound`, and `euler_truncation_ratio_lower_bound`:
   exact powerset Euler-product identities and the uniform Rankin/Markov lower bound
   `G(D) ≥ (1 - D ^ (-σ) * ∏_{p ∈ P} (1 + h p * p ^ σ) / (1 + h p)) * ∏_{p ∈ P} (1 + h p)`
   for any finite set `P` of positive integers and nonnegative weights `h`.

Pure Mathlib (`Lean 4.36.0`), zero `sorry`, standard axioms only.
-/

open Finset BigOperators

noncomputable section

namespace GoldbachCircleToolkit.TwoRootSelbergLocal

/-! ### Part 1: Exact local root count for two linear forms modulo a prime -/

/-- **Exact local root count for a determinant-`N` pair of linear forms modulo a prime `ℓ`.**
If `q * q₀ + m * p₀ = N` in `ℤ` and `ℓ` is prime with `¬ (ℓ : ℤ) ∣ q`, then the number of
residues `k : ZMod ℓ` satisfying `((p₀ : ZMod ℓ) + q * k) * ((q₀ : ZMod ℓ) - m * k) = 0`
is `ℓ` when `ℓ ∣ m` and `ℓ ∣ N`, `1` when `ℓ` divides exactly one of `m` and `N`, and `2`
when `ℓ` divides neither. -/
theorem two_linear_form_root_count
    (ℓ : ℕ) [Fact ℓ.Prime] (N q m p₀ q₀ : ℤ)
    (hdet : q * q₀ + m * p₀ = N)
    (hq : ¬ ((ℓ : ℤ) ∣ q)) :
    (Finset.univ.filter fun k : ZMod ℓ =>
      ((p₀ : ZMod ℓ) + (q : ZMod ℓ) * k) * ((q₀ : ZMod ℓ) - (m : ZMod ℓ) * k) = 0).card =
      if (ℓ : ℤ) ∣ m then
        if (ℓ : ℤ) ∣ N then ℓ else 1
      else
        if (ℓ : ℤ) ∣ N then 1 else 2 := by
  have hq0 : (q : ZMod ℓ) ≠ 0 := by
    intro h
    exact hq ((ZMod.intCast_zmod_eq_zero_iff_dvd q ℓ).mp h)
  have hdetZ : (q : ZMod ℓ) * (q₀ : ZMod ℓ) + (m : ZMod ℓ) * (p₀ : ZMod ℓ) = (N : ZMod ℓ) := by
    simpa [Int.cast_add, Int.cast_mul] using congrArg (Int.cast (R := ZMod ℓ)) hdet
  set k₁ : ZMod ℓ := -((p₀ : ZMod ℓ) * (q : ZMod ℓ)⁻¹)
  have hk₁ : ∀ k : ZMod ℓ, (p₀ : ZMod ℓ) + (q : ZMod ℓ) * k = 0 ↔ k = k₁ := by
    intro k
    constructor
    · intro h
      have h1 : (q : ZMod ℓ) * k = -(p₀ : ZMod ℓ) := eq_neg_of_add_eq_zero_right h
      have h2 := congrArg (fun x => (q : ZMod ℓ)⁻¹ * x) h1
      simp only [inv_mul_cancel_left₀ hq0] at h2
      rw [h2]
      dsimp [k₁]
      ring
    · rintro rfl
      dsimp [k₁]
      calc
        (p₀ : ZMod ℓ) + (q : ZMod ℓ) * -((p₀ : ZMod ℓ) * (q : ZMod ℓ)⁻¹)
          = (p₀ : ZMod ℓ) - (p₀ : ZMod ℓ) * ((q : ZMod ℓ) * (q : ZMod ℓ)⁻¹) := by ring
        _ = (p₀ : ZMod ℓ) - (p₀ : ZMod ℓ) * 1 := by rw [mul_inv_cancel₀ hq0]
        _ = 0 := by ring
  by_cases hm : (ℓ : ℤ) ∣ m
  · have hm0 : (m : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m ℓ).mpr hm
    simp only [ite_eq_left hm]
    have hq0_eq : (q : ZMod ℓ) * (q₀ : ZMod ℓ) = (N : ZMod ℓ) := by
      simpa [hm0] using hdetZ
    by_cases hN : (ℓ : ℤ) ∣ N
    · have hN0 : (N : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd N ℓ).mpr hN
      have hq₀0 : (q₀ : ZMod ℓ) = 0 := by
        rcases mul_eq_zero.mp (hq0_eq.trans hN0) with hq' | hq₀'
        · exact (hq0 hq').elim
        · exact hq₀'
      simp only [ite_eq_left hN, hm0, hq₀0, zero_mul, sub_zero, mul_zero, Finset.filter_true,
        Finset.card_univ, ZMod.card]
    · have hN0 : (N : ZMod ℓ) ≠ 0 := by
        intro h
        exact hN ((ZMod.intCast_zmod_eq_zero_iff_dvd N ℓ).mp h)
      have hq₀0 : (q₀ : ZMod ℓ) ≠ 0 := by
        intro h
        apply hN0
        simpa [h] using hq0_eq.symm
      simp only [ite_eq_right hN]
      have hset :
          (Finset.univ.filter fun k : ZMod ℓ =>
            ((p₀ : ZMod ℓ) + (q : ZMod ℓ) * k) * ((q₀ : ZMod ℓ) - (m : ZMod ℓ) * k) = 0) =
          {k₁} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hm0,
          zero_mul, sub_zero, mul_eq_zero, or_iff_left hq₀0, hk₁]
      rw [hset, Finset.card_singleton]
  · have hm0 : (m : ZMod ℓ) ≠ 0 := by
      intro h
      exact hm ((ZMod.intCast_zmod_eq_zero_iff_dvd m ℓ).mp h)
    simp only [ite_eq_right hm]
    set k₂ : ZMod ℓ := (q₀ : ZMod ℓ) * (m : ZMod ℓ)⁻¹
    have hk₂ : ∀ k : ZMod ℓ, (q₀ : ZMod ℓ) - (m : ZMod ℓ) * k = 0 ↔ k = k₂ := by
      intro k
      constructor
      · intro h
        have h1 : (m : ZMod ℓ) * k = (q₀ : ZMod ℓ) := (sub_eq_zero.mp h).symm
        have h2 := congrArg (fun x => (m : ZMod ℓ)⁻¹ * x) h1
        simp only [inv_mul_cancel_left₀ hm0] at h2
        rw [h2]
        dsimp [k₂]
        ring
      · rintro rfl
        dsimp [k₂]
        calc
          (q₀ : ZMod ℓ) - (m : ZMod ℓ) * ((q₀ : ZMod ℓ) * (m : ZMod ℓ)⁻¹)
            = (q₀ : ZMod ℓ) - (q₀ : ZMod ℓ) * ((m : ZMod ℓ) * (m : ZMod ℓ)⁻¹) := by ring
          _ = (q₀ : ZMod ℓ) - (q₀ : ZMod ℓ) * 1 := by rw [mul_inv_cancel₀ hm0]
          _ = 0 := by ring
    have hset :
        (Finset.univ.filter fun k : ZMod ℓ =>
          ((p₀ : ZMod ℓ) + (q : ZMod ℓ) * k) * ((q₀ : ZMod ℓ) - (m : ZMod ℓ) * k) = 0) =
        {k₁, k₂} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, mul_eq_zero, hk₁, hk₂]
    have heq_iff : k₁ = k₂ ↔ (ℓ : ℤ) ∣ N := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd N ℓ, ← hdetZ]
      dsimp [k₁, k₂]
      constructor
      · intro h
        have h' := congrArg (fun x => (q : ZMod ℓ) * (m : ZMod ℓ) * x) h
        have hl : (q : ZMod ℓ) * (m : ZMod ℓ) * -((p₀ : ZMod ℓ) * (q : ZMod ℓ)⁻¹) =
            -((m : ZMod ℓ) * (p₀ : ZMod ℓ)) := by
          calc
            (q : ZMod ℓ) * (m : ZMod ℓ) * -((p₀ : ZMod ℓ) * (q : ZMod ℓ)⁻¹)
              = -((m : ZMod ℓ) * (p₀ : ZMod ℓ) * ((q : ZMod ℓ) * (q : ZMod ℓ)⁻¹)) := by ring
            _ = -((m : ZMod ℓ) * (p₀ : ZMod ℓ)) := by rw [mul_inv_cancel₀ hq0, mul_one]
        have hr : (q : ZMod ℓ) * (m : ZMod ℓ) * ((q₀ : ZMod ℓ) * (m : ZMod ℓ)⁻¹) =
            (q : ZMod ℓ) * (q₀ : ZMod ℓ) := by
          calc
            (q : ZMod ℓ) * (m : ZMod ℓ) * ((q₀ : ZMod ℓ) * (m : ZMod ℓ)⁻¹)
              = (q : ZMod ℓ) * (q₀ : ZMod ℓ) * ((m : ZMod ℓ) * (m : ZMod ℓ)⁻¹) := by ring
            _ = (q : ZMod ℓ) * (q₀ : ZMod ℓ) := by rw [mul_inv_cancel₀ hm0, mul_one]
        rw [hl, hr] at h'
        calc
          (q : ZMod ℓ) * (q₀ : ZMod ℓ) + (m : ZMod ℓ) * (p₀ : ZMod ℓ)
            = -((m : ZMod ℓ) * (p₀ : ZMod ℓ)) + (m : ZMod ℓ) * (p₀ : ZMod ℓ) := by rw [← h']
          _ = 0 := neg_add_cancel _
      · intro h
        have h1 : (q : ZMod ℓ) * (q₀ : ZMod ℓ) = -((m : ZMod ℓ) * (p₀ : ZMod ℓ)) :=
          eq_neg_of_add_eq_zero_left h
        have h2 := congrArg (fun x => (q : ZMod ℓ)⁻¹ * (m : ZMod ℓ)⁻¹ * x) h1
        have hl : (q : ZMod ℓ)⁻¹ * (m : ZMod ℓ)⁻¹ * ((q : ZMod ℓ) * (q₀ : ZMod ℓ)) =
            (q₀ : ZMod ℓ) * (m : ZMod ℓ)⁻¹ := by
          calc
            (q : ZMod ℓ)⁻¹ * (m : ZMod ℓ)⁻¹ * ((q : ZMod ℓ) * (q₀ : ZMod ℓ))
              = (q₀ : ZMod ℓ) * (m : ZMod ℓ)⁻¹ * ((q : ZMod ℓ)⁻¹ * (q : ZMod ℓ)) := by ring
            _ = (q₀ : ZMod ℓ) * (m : ZMod ℓ)⁻¹ := by rw [inv_mul_cancel₀ hq0, mul_one]
        have hr : (q : ZMod ℓ)⁻¹ * (m : ZMod ℓ)⁻¹ * -((m : ZMod ℓ) * (p₀ : ZMod ℓ)) =
            -((p₀ : ZMod ℓ) * (q : ZMod ℓ)⁻¹) := by
          calc
            (q : ZMod ℓ)⁻¹ * (m : ZMod ℓ)⁻¹ * -((m : ZMod ℓ) * (p₀ : ZMod ℓ))
              = -((p₀ : ZMod ℓ) * (q : ZMod ℓ)⁻¹ * ((m : ZMod ℓ)⁻¹ * (m : ZMod ℓ))) := by ring
            _ = -((p₀ : ZMod ℓ) * (q : ZMod ℓ)⁻¹) := by rw [inv_mul_cancel₀ hm0, mul_one]
        rw [hl, hr] at h2
        exact h2.symm
    rw [hset]
    by_cases hN : (ℓ : ℤ) ∣ N
    · have hk_eq : k₁ = k₂ := heq_iff.mpr hN
      simp [ite_eq_left hN, hk_eq]
    · have hk_ne : k₁ ≠ k₂ := fun h => hN (heq_iff.mp h)
      simp [ite_eq_right hN, Finset.card_pair hk_ne]

/-! ### Part 2: Monotone local-factor comparisons for truncated Selberg denominators -/

/-- Lowering one Euler weight from `a` to `b` preserves at least `(1 + b) / (1 + a)` of a
cutoff sum `T + a * U` whenever the terms containing the prime have smaller total mass `U ≤ T`. -/
theorem replace_one_factor_lower
    (T U a b : ℝ) (hTU : U ≤ T) (hb : 0 ≤ b) (hab : b ≤ a) :
    ((1 + b) / (1 + a)) * (T + a * U) ≤ T + b * U := by
  have hden : 0 < 1 + a := by linarith
  have hmul : 0 ≤ (a - b) * (T - U) :=
    mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hTU)
  calc
    ((1 + b) / (1 + a)) * (T + a * U) =
        ((1 + b) * (T + a * U)) / (1 + a) := by ring
    _ ≤ T + b * U := by
      apply (div_le_iff₀ hden).2
      nlinarith [hmul]

/-- In a dimension-two sieve, replacing a generic two-root odd prime (`h = 2 / (p - 2)`) by an
exceptional one-root prime (`h = 1 / (p - 1)`) yields the exact ratio `(p - 2) / (p - 1)`. -/
theorem odd_prime_two_root_local_ratio (p : ℕ) (hp2 : 2 < p) :
    (1 + (1 : ℝ) / ((p : ℝ) - 1)) / (1 + (2 : ℝ) / ((p : ℝ) - 2)) =
      ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
  have hpCast : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp2ne : (p : ℝ) - 2 ≠ 0 := by linarith
  field_simp [hp1, hp2ne]
  ring

/-- Iterated multiplicative local-factor comparisons accumulate into a product lower bound. -/
theorem iterate_local_replacements (r D : ℕ → ℝ)
    (hr : ∀ k, 0 ≤ r k)
    (hstep : ∀ k, r k * D k ≤ D (k + 1)) :
    ∀ n, (∏ k ∈ Finset.range n, r k) * D 0 ≤ D n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ]
      calc
        (∏ k ∈ Finset.range n, r k) * r n * D 0 =
            r n * ((∏ k ∈ Finset.range n, r k) * D 0) := by ring
        _ ≤ r n * D n := mul_le_mul_of_nonneg_left ih (hr n)
        _ ≤ D (n + 1) := hstep n

/-! ### Part 3: Uniform Rankin–Markov lower bound for truncated multiplicative Euler sums -/

/-- Exact powerset expansion of a finite Euler product `∏_{p ∈ P} (1 + f p)`. -/
theorem powerset_prod_eq_prod_one_add {α : Type*} [DecidableEq α]
    (P : Finset α) (f : α → ℝ) :
    (∑ S ∈ P.powerset, ∏ p ∈ S, f p) = ∏ p ∈ P, (1 + f p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image]
        · have hmap :
              (∑ S ∈ s.powerset, ∏ p ∈ insert a S, f p) =
                f a * ∑ S ∈ s.powerset, ∏ p ∈ S, f p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S hS => ?_
            have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
            rw [Finset.prod_insert haS]
          rw [hmap, ih]
          ring
        · intro S₁ hS₁ S₂ hS₂ hEq
          have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
          have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
          have := congrArg (fun T => T.erase a) hEq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      · rw [Finset.disjoint_left]
        intro T hT hImg
        rcases Finset.mem_image.mp hImg with ⟨S, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a S))

private lemma rpow_prod_nat_eq_prod_rpow (S : Finset ℕ) (hpos : ∀ p ∈ S, 0 < p) (σ : ℝ) :
    ((∏ p ∈ S, p : ℕ) : ℝ) ^ σ = ∏ p ∈ S, (p : ℝ) ^ σ := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul, Real.mul_rpow]
      · rw [ih (fun p hp => hpos p (Finset.mem_insert_of_mem hp))]
      · exact Nat.cast_nonneg a
      · exact Nat.cast_nonneg _

/-- Exact Rankin moment of a finite Euler-product distribution:
`∑_{S ⊆ P} (∏_{p ∈ S} h p) * (∏_{p ∈ S} p) ^ σ = ∏_{p ∈ P} (1 + h p * p ^ σ)`. -/
theorem powerset_rankin_moment_eq_prod
    (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) (h : ℕ → ℝ) (σ : ℝ) :
    (∑ S ∈ P.powerset, (∏ p ∈ S, h p) * ((∏ p ∈ S, p : ℕ) : ℝ) ^ σ) =
      ∏ p ∈ P, (1 + h p * (p : ℝ) ^ σ) := by
  have hrewrite :
      (∑ S ∈ P.powerset, (∏ p ∈ S, h p) * ((∏ p ∈ S, p : ℕ) : ℝ) ^ σ) =
        ∑ S ∈ P.powerset, ∏ p ∈ S, (h p * (p : ℝ) ^ σ) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [rpow_prod_nat_eq_prod_rpow S (fun p hp => hP p (Finset.mem_powerset.mp hS hp)) σ,
      Finset.prod_mul_distrib]
  rw [hrewrite, powerset_prod_eq_prod_one_add]

/-- **Rankin/Markov tail upper bound for truncated multiplicative Euler sums.**
For any finite set `P` of positive integers, nonnegative weights `h`, cutoff `D > 0`, and
exponent `σ ≥ 0`, the tail over subsets `S ⊆ P` with `∏_{p ∈ S} p > D` satisfies
`∑_{S ⊆ P, ∏ S > D} ∏_{p ∈ S} h p ≤ D ^ (-σ) * ∏_{p ∈ P} (1 + h p * p ^ σ)`. -/
theorem euler_truncation_tail_markov
    (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p)
    (h : ℕ → ℝ) (hh : ∀ p ∈ P, 0 ≤ h p)
    (D σ : ℝ) (hD : 0 < D) (hσ : 0 ≤ σ) :
    (∑ S ∈ P.powerset.filter (fun S => D < ((∏ p ∈ S, p : ℕ) : ℝ)), ∏ p ∈ S, h p) ≤
      D ^ (-σ) * ∏ p ∈ P, (1 + h p * (p : ℝ) ^ σ) := by
  have hDσ : 0 < D ^ σ := Real.rpow_pos_of_pos hD σ
  have hmul_le :
      D ^ σ * (∑ S ∈ P.powerset.filter (fun S => D < ((∏ p ∈ S, p : ℕ) : ℝ)), ∏ p ∈ S, h p) ≤
        ∏ p ∈ P, (1 + h p * (p : ℝ) ^ σ) := by
    rw [Finset.mul_sum, ← powerset_rankin_moment_eq_prod P hP h σ]
    calc
      ∑ S ∈ P.powerset.filter (fun S => D < ((∏ p ∈ S, p : ℕ) : ℝ)), D ^ σ * ∏ p ∈ S, h p
        ≤ ∑ S ∈ P.powerset.filter (fun S => D < ((∏ p ∈ S, p : ℕ) : ℝ)),
            (∏ p ∈ S, h p) * ((∏ p ∈ S, p : ℕ) : ℝ) ^ σ := by
          refine Finset.sum_le_sum fun S hS => ?_
          obtain ⟨hSpow, hSD⟩ := Finset.mem_filter.mp hS
          have hprod_nonneg : 0 ≤ ∏ p ∈ S, h p :=
            Finset.prod_nonneg fun p hp => hh p (Finset.mem_powerset.mp hSpow hp)
          have hpow_le : D ^ σ ≤ ((∏ p ∈ S, p : ℕ) : ℝ) ^ σ :=
            Real.rpow_le_rpow hD.le hSD.le hσ
          rw [mul_comm (D ^ σ)]
          exact mul_le_mul_of_nonneg_left hpow_le hprod_nonneg
      _ ≤ ∑ S ∈ P.powerset, (∏ p ∈ S, h p) * ((∏ p ∈ S, p : ℕ) : ℝ) ^ σ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S hS _ => ?_
          exact mul_nonneg
            (Finset.prod_nonneg fun p hp => hh p (Finset.mem_powerset.mp hS hp))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hinv : D ^ (-σ) = (D ^ σ)⁻¹ := Real.rpow_neg hD.le σ
  rw [hinv]
  calc
    (∑ S ∈ P.powerset.filter (fun S => D < ((∏ p ∈ S, p : ℕ) : ℝ)), ∏ p ∈ S, h p)
      = (D ^ σ)⁻¹ * (D ^ σ *
          (∑ S ∈ P.powerset.filter (fun S => D < ((∏ p ∈ S, p : ℕ) : ℝ)), ∏ p ∈ S, h p)) := by
        rw [inv_mul_cancel_left₀ hDσ.ne']
    _ ≤ (D ^ σ)⁻¹ * ∏ p ∈ P, (1 + h p * (p : ℝ) ^ σ) :=
        mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hDσ.le)

/-- **Uniform Rankin/Markov lower bound for the truncated Selberg denominator `G(D)`.**
`∑_{S ⊆ P, ∏ S ≤ D} ∏_{p ∈ S} h p ≥ ∏_{p ∈ P} (1 + h p) - D ^ (-σ) * ∏_{p ∈ P} (1 + h p * p ^ σ)`. -/
theorem euler_truncation_lower_bound
    (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p)
    (h : ℕ → ℝ) (hh : ∀ p ∈ P, 0 ≤ h p)
    (D σ : ℝ) (hD : 0 < D) (hσ : 0 ≤ σ) :
    (∏ p ∈ P, (1 + h p)) - D ^ (-σ) * (∏ p ∈ P, (1 + h p * (p : ℝ) ^ σ)) ≤
      ∑ S ∈ P.powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ D), ∏ p ∈ S, h p := by
  have hsplit :
      (∑ S ∈ P.powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ D), ∏ p ∈ S, h p) +
        (∑ S ∈ P.powerset.filter (fun S => D < ((∏ p ∈ S, p : ℕ) : ℝ)), ∏ p ∈ S, h p) =
      ∏ p ∈ P, (1 + h p) := by
    rw [← powerset_prod_eq_prod_one_add]
    have hcomp :
        P.powerset.filter (fun S => D < ((∏ p ∈ S, p : ℕ) : ℝ)) =
          P.powerset.filter (fun S => ¬ (((∏ p ∈ S, p : ℕ) : ℝ) ≤ D)) := by
      ext S
      simp [not_le]
    rw [hcomp, Finset.sum_filter_add_sum_filter_not]
  have htail := euler_truncation_tail_markov P hP h hh D σ hD hσ
  linarith

/-- **Normalized ratio form of the uniform Rankin/Markov lower bound.**
Dividing by `∏_{p ∈ P} (1 + h p)` expresses the truncated denominator as at least
`(1 - D ^ (-σ) * ∏_{p ∈ P} (1 + h p * p ^ σ) / (1 + h p))` times the full Euler product. -/
theorem euler_truncation_ratio_lower_bound
    (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p)
    (h : ℕ → ℝ) (hh : ∀ p ∈ P, 0 ≤ h p)
    (D σ : ℝ) (hD : 0 < D) (hσ : 0 ≤ σ) :
    (1 - D ^ (-σ) * (∏ p ∈ P, (1 + h p * (p : ℝ) ^ σ) / (1 + h p))) *
        (∏ p ∈ P, (1 + h p)) ≤
      ∑ S ∈ P.powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ D), ∏ p ∈ S, h p := by
  have hden_pos : ∀ p ∈ P, 0 < 1 + h p := fun p hp => by linarith [hh p hp]
  have hprod_ne : (∏ p ∈ P, (1 + h p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hden_pos p hp).ne'
  have hcancel :
      (∏ p ∈ P, (1 + h p * (p : ℝ) ^ σ) / (1 + h p)) * (∏ p ∈ P, (1 + h p)) =
        ∏ p ∈ P, (1 + h p * (p : ℝ) ^ σ) := by
    rw [Finset.prod_div_distrib, div_mul_cancel₀ _ hprod_ne]
  have hlhs :
      (1 - D ^ (-σ) * (∏ p ∈ P, (1 + h p * (p : ℝ) ^ σ) / (1 + h p))) *
          (∏ p ∈ P, (1 + h p)) =
        (∏ p ∈ P, (1 + h p)) - D ^ (-σ) * (∏ p ∈ P, (1 + h p * (p : ℝ) ^ σ)) := by
    calc
      (1 - D ^ (-σ) * (∏ p ∈ P, (1 + h p * (p : ℝ) ^ σ) / (1 + h p))) *
          (∏ p ∈ P, (1 + h p))
        = (∏ p ∈ P, (1 + h p)) -
            D ^ (-σ) * ((∏ p ∈ P, (1 + h p * (p : ℝ) ^ σ) / (1 + h p)) *
              (∏ p ∈ P, (1 + h p))) := by ring
      _ = (∏ p ∈ P, (1 + h p)) - D ^ (-σ) * (∏ p ∈ P, (1 + h p * (p : ℝ) ^ σ)) := by
        rw [hcancel]
  rw [hlhs]
  exact euler_truncation_lower_bound P hP h hh D σ hD hσ

end GoldbachCircleToolkit.TwoRootSelbergLocal
