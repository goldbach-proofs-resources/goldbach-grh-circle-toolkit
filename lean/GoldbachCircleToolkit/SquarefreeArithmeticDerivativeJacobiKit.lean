/-
# Squarefree arithmetic derivatives and Jacobi symbols

改编（adapted）from Anon., goldbach-sieve-parity-toolkit,
lean/SieveParity/AlgebraicIdentities.lean, lines 350–519, fixed commit
45d84ca2e8d1cbf91c205cdf0f42d087002edae4.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/AlgebraicIdentities.lean

The source README identifies Anon. and releases this code under the Apache
License, Version 2.0. Licensed under the Apache License, Version 2.0;
see the repository LICENSE and the upstream LICENSE at the fixed commit.
No separate copyright notice is present in the adapted source section.

This extraction changes the namespace and adds public-API examples. It retains
the finite set of distinct odd primes and both reciprocity conclusions.
The mathematical Lagarias label follows the source; it is not a code author credit.
-/

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

open scoped BigOperators

namespace GoldbachCircleToolkit.SquarefreeArithmeticDerivativeJacobi

/-- Lagarias arithmetic derivative of a squarefree product `∏ p ∈ S, p`:
`n' = ∑ p ∈ S, ∏ q ∈ S.erase p, q`. -/
def sqfArithDeriv (S : Finset ℕ) : ℕ :=
  ∑ p ∈ S, ∏ q ∈ S.erase p, q

private lemma sqfArithDeriv_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) :
    sqfArithDeriv (insert p S) = (∏ q ∈ S, q) + p * sqfArithDeriv S := by
  classical
  unfold sqfArithDeriv
  rw [Finset.sum_insert hp, Finset.erase_insert hp, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  have hqp : q ≠ p := fun h => hp (h ▸ hq)
  rw [Finset.erase_insert_of_ne hqp.symm, Finset.prod_insert (by simp [hp])]

private lemma odd_prod_of_odd {S : Finset ℕ} (hodd : ∀ q ∈ S, Odd q) :
    Odd (∏ q ∈ S, q) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact odd_one
  | insert p S hp ih =>
    rw [Finset.prod_insert hp]
    exact (hodd p (Finset.mem_insert_self p S)).mul
      (ih fun q hq => hodd q (Finset.mem_insert_of_mem hq))

private lemma mod_four_prod_odd {S : Finset ℕ} (hodd : ∀ q ∈ S, Odd q) :
    ((∏ q ∈ S, q) / 2) % 2 = (S.filter (fun q => q % 4 = 3)).card % 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hp_odd : Odd p := hodd p (Finset.mem_insert_self p S)
    have hS_odd : ∀ q ∈ S, Odd q := fun q hq => hodd q (Finset.mem_insert_of_mem hq)
    have hm_odd : Odd (∏ q ∈ S, q) := odd_prod_of_odd hS_odd
    have hih := ih hS_odd
    rw [Finset.prod_insert hp, Finset.filter_insert]
    set m : ℕ := ∏ q ∈ S, q
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hp_odd with ⟨k, hk⟩; omega
    have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by
      rcases hm_odd with ⟨k, hk⟩; omega
    rcases hp4 with hp1 | hp3
    · have hnot : ¬ (p % 4 = 3) := by omega
      simp only [hnot, ↓reduceIte]
      have hdiv : (p * m / 2) % 2 = (m / 2) % 2 := by
        obtain ⟨a, ha⟩ : ∃ a, p = 4 * a + 1 := ⟨p / 4, by omega⟩
        rcases hm4 with hm1 | hm3
        · obtain ⟨b, hb⟩ : ∃ b, m = 4 * b + 1 := ⟨m / 4, by omega⟩
          have hpm : p * m = 4 * (4 * a * b + a + b) + 1 := by rw [ha, hb]; ring
          omega
        · obtain ⟨b, hb⟩ : ∃ b, m = 4 * b + 3 := ⟨m / 4, by omega⟩
          have hpm : p * m = 4 * (4 * a * b + 3 * a + b) + 3 := by rw [ha, hb]; ring
          omega
      rw [hdiv, hih]
    · have hpnot : p ∉ S.filter (fun q => q % 4 = 3) := fun h => hp (Finset.mem_filter.mp h).1
      simp only [hp3, ↓reduceIte]
      rw [Finset.card_insert_of_notMem hpnot]
      have hdiv : (p * m / 2) % 2 = ((m / 2) + 1) % 2 := by
        obtain ⟨a, ha⟩ : ∃ a, p = 4 * a + 3 := ⟨p / 4, by omega⟩
        rcases hm4 with hm1 | hm3
        · obtain ⟨b, hb⟩ : ∃ b, m = 4 * b + 1 := ⟨m / 4, by omega⟩
          have hpm : p * m = 4 * (4 * a * b + a + 3 * b) + 3 := by rw [ha, hb]; ring
          omega
        · obtain ⟨b, hb⟩ : ∃ b, m = 4 * b + 3 := ⟨m / 4, by omega⟩
          have hpm : p * m = 4 * (4 * a * b + 3 * a + 3 * b + 2) + 1 := by rw [ha, hb]; ring
          omega
      rw [hdiv]
      omega

/-- Exact Lagarias arithmetic derivative quadratic-reciprocity identity:
for any finite set `S` of odd primes with `n = ∏ p ∈ S, p` and `r₃ = #{p ∈ S : p ≡ 3 (mod 4)}`,
`J(n' | n) = (-1)^(C(r₃, 2))`. -/
theorem lagarias_derivative_jacobi (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hodd : ∀ p ∈ S, Odd p) :
    jacobiSym (sqfArithDeriv S : ℤ) (∏ p ∈ S, p) =
      (-1 : ℤ) ^ Nat.choose (S.filter (fun p => p % 4 = 3)).card 2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [sqfArithDeriv]
  | insert p S hp ih =>
    have hp_prime : p.Prime := hprime p (Finset.mem_insert_self p S)
    have hp_odd : Odd p := hodd p (Finset.mem_insert_self p S)
    have hS_prime : ∀ q ∈ S, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    have hS_odd : ∀ q ∈ S, Odd q := fun q hq => hodd q (Finset.mem_insert_of_mem hq)
    have hm_odd : Odd (∏ q ∈ S, q) := odd_prod_of_odd hS_odd
    have hp0 : p ≠ 0 := hp_prime.ne_zero
    have hm0 : (∏ q ∈ S, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (hS_prime q hq).ne_zero
    have hcop_pm : Nat.Coprime p (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hneq : p ≠ q := fun h => hp (h ▸ hq)
      exact (hp_prime.coprime_iff_not_dvd).mpr fun hdvd =>
        hneq ((Nat.prime_dvd_prime_iff_eq hp_prime (hS_prime q hq)).mp hdvd)
    set m : ℕ := ∏ q ∈ S, q with hm_def
    rw [Finset.prod_insert hp, sqfArithDeriv_insert hp, ← hm_def]
    rw [jacobiSym.mul_right' _ hp0 hm0]
    -- Evaluate J(m + p * m' | p) = J(m | p) and J(m + p * m' | m) = J(p | m) * J(m' | m)
    have hmod_p : ((m + p * sqfArithDeriv S : ℕ) : ℤ) % (p : ℤ) = (m : ℤ) % (p : ℤ) := by
      push_cast
      rw [Int.add_mul_emod_self_left]
    have hmod_m : ((m + p * sqfArithDeriv S : ℕ) : ℤ) % (m : ℤ) =
        ((p : ℤ) * (sqfArithDeriv S : ℤ)) % (m : ℤ) := by
      push_cast
      rw [Int.add_emod_left]
    rw [jacobiSym.mod_left' hmod_p, jacobiSym.mod_left' hmod_m, jacobiSym.mul_left]
    -- Apply quadratic reciprocity to J(m | p) * J(p | m)
    have hqr : jacobiSym (m : ℤ) p * jacobiSym (p : ℤ) m =
        (-1 : ℤ) ^ ((p / 2) * (m / 2)) := by
      rw [jacobiSym.quadratic_reciprocity hp_odd hm_odd]
      have hsq : jacobiSym (m : ℤ) p ^ 2 = 1 := by
        apply jacobiSym.sq_one
        simpa [Int.gcd_natCast_natCast] using hcop_pm.symm.gcd_eq_one
      calc
        jacobiSym (m : ℤ) p * ((-1 : ℤ) ^ (p / 2 * (m / 2)) * jacobiSym (m : ℤ) p)
            = (-1 : ℤ) ^ (p / 2 * (m / 2)) * jacobiSym (m : ℤ) p ^ 2 := by ring
        _ = (-1 : ℤ) ^ (p / 2 * (m / 2)) := by rw [hsq, mul_one]
    have hih := ih hS_prime hS_odd
    rw [← mul_assoc, hqr, hih, ← pow_add]
    -- Match exponent parity against C(r₃(insert p S), 2)
    have hmodm := mod_four_prod_odd hS_odd
    set r₃ : ℕ := (S.filter (fun q => q % 4 = 3)).card
    rw [Finset.filter_insert]
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hp_odd with ⟨k, rfl⟩; omega
    rcases hp4 with hp1 | hp3
    · have hnot : ¬ (p % 4 = 3) := by omega
      simp only [hnot, ↓reduceIte]
      have heven : Even (p / 2 * (m / 2)) := by
        obtain ⟨a, ha⟩ : ∃ a, p / 2 = 2 * a := ⟨p / 4, by omega⟩
        exact ⟨a * (m / 2), by rw [ha]; ring⟩
      rw [pow_add, heven.neg_one_pow, one_mul]
    · have hpnot : p ∉ S.filter (fun q => q % 4 = 3) :=
        fun h => hp (Finset.mem_filter.mp h).1
      simp only [hp3, ↓reduceIte]
      rw [Finset.card_insert_of_notMem hpnot]
      have hchoose : Nat.choose (r₃ + 1) 2 = r₃ + Nat.choose r₃ 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
      change (-1 : ℤ) ^ (p / 2 * (m / 2) + Nat.choose r₃ 2) =
        (-1 : ℤ) ^ Nat.choose (r₃ + 1) 2
      rw [hchoose]
      rw [← hm_def] at hmodm
      have hpar : (p / 2 * (m / 2)) % 2 = r₃ % 2 := by
        have hp2 : (p / 2) % 2 = 1 := by omega
        calc
          (p / 2 * (m / 2)) % 2 = ((p / 2) % 2 * ((m / 2) % 2)) % 2 := Nat.mul_mod _ _ 2
          _ = (1 * (r₃ % 2)) % 2 := by rw [hp2, hmodm]
          _ = r₃ % 2 := by omega
      have hpow_eq : (-1 : ℤ) ^ (p / 2 * (m / 2)) = (-1 : ℤ) ^ r₃ := by
        rw [← Nat.div_add_mod (p / 2 * (m / 2)) 2, ← Nat.div_add_mod r₃ 2, hpar,
          pow_add, pow_add, pow_mul, pow_mul]
        norm_num
      rw [pow_add, pow_add, hpow_eq]

/-- On a squarefree product of primes `p ≡ 1 (mod 4)`,
the arithmetic derivative Jacobi symbol is identically `+1`. -/
theorem lagarias_derivative_jacobi_one_mod_four (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hmod : ∀ p ∈ S, p % 4 = 1) :
    jacobiSym (sqfArithDeriv S : ℤ) (∏ p ∈ S, p) = 1 := by
  have hodd : ∀ p ∈ S, Odd p := fun p hp => by
    have := hmod p hp
    exact Nat.odd_iff.mpr (by omega)
  rw [lagarias_derivative_jacobi S hprime hodd]
  have hempty : S.filter (fun p => p % 4 = 3) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp
    have := hmod p hp
    omega
  simp [hempty]

end GoldbachCircleToolkit.SquarefreeArithmeticDerivativeJacobi
