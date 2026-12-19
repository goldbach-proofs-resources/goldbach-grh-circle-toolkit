/-
Copyright (c) 2026 hongwei-2026. Released under the Apache 2.0 license.

The squarefree Moebius-complement calculation is adapted from the public
MobiusComplementaryCutoffs module; the arbitrary-ring weights, predicates and
radical restriction are developed here. See the attribution shard for the
fixed source revision. Original source provenance notice (verbatim):

Adapted from the reference proof published in the fork sxrzh/goldbach-proofs, research/reference-proofs/L_goldbach_mobius_complementary_cutoffs.lean (Apache-2.0), which proves the identical statement; the task source is the Mathlib VonMangoldt module. Self-contained here under the assigned module name.
-/
import Mathlib

/-!
# Moebius-weighted complementary divisors

Weighted divisor sums ignore nonsquarefree divisors. They can therefore be
restricted to the radical before applying squarefree complementation, even
when the original integer is not squarefree. We allow arbitrary predicates
and weights in a commutative ring. These are exact finite identities.
-/

namespace GoldbachCircleToolkit.MoebiusDivisorComplement
open Finset
open scoped Classical

def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem squarefree_dvd_radical {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n)
    (hs : Squarefree d) : d ∣ radical n :=
  (hs.dvd_pow_iff_dvd hn).mp (hd.trans (Nat.dvd_prod_primeFactors_pow_self hn))

theorem sum_moebius_filter_radical {R : Type*} [CommRing R]
    (n : ℕ) (hn : n ≠ 0) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → R) :
    (∑ d ∈ n.divisors.filter P, (ArithmeticFunction.moebius d : R) * f d) =
      ∑ d ∈ (radical n).divisors.filter P, (ArithmeticFunction.moebius d : R) * f d := by
  symm
  apply sum_subset
  · intro d hd
    exact mem_filter.mpr ⟨Nat.divisors_subset_of_dvd hn (Nat.prod_primeFactors_dvd n)
      (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
  · intro d hd hnot
    have hz : ArithmeticFunction.moebius d = 0 := by
      apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
      intro hs
      apply hnot
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨squarefree_dvd_radical hn (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hs,
          (Nat.squarefree_prod_primeFactors n).ne_zero⟩, (mem_filter.mp hd).2⟩
    rw [hz, Int.cast_zero, zero_mul]

theorem moebius_div_of_squarefree {R : Type*} [CommRing R] {r k : ℕ}
    (hr : Squarefree r) (hk : k ∣ r) :
    (ArithmeticFunction.moebius (r / k) : R) =
      (ArithmeticFunction.moebius r : R) * (ArithmeticFunction.moebius k : R) := by
  have hprod : k * (r / k) = r := Nat.mul_div_cancel' hk
  have hsq : Squarefree (k * (r / k)) := hprod.symm ▸ hr
  have hm : ArithmeticFunction.moebius r =
      ArithmeticFunction.moebius k * ArithmeticFunction.moebius (r / k) := by
    simpa only [hprod] using ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (Nat.coprime_of_squarefree_mul hsq)
  have hi : ArithmeticFunction.moebius r * ArithmeticFunction.moebius k =
      ArithmeticFunction.moebius (r / k) := by
    rw [hm]
    calc
      _ = ArithmeticFunction.moebius k ^ 2 * ArithmeticFunction.moebius (r / k) := by ring
      _ = _ := by rw [ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq.of_mul_left, one_mul]
  simpa only [Int.cast_mul] using congrArg (fun z : ℤ => (z : R)) hi.symm

theorem sum_moebius_filter_complement_squarefree {R : Type*} [CommRing R]
    (r : ℕ) (hr : Squarefree r) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → R) :
    (∑ d ∈ r.divisors.filter P, (ArithmeticFunction.moebius d : R) * f d) =
      (ArithmeticFunction.moebius r : R) *
        ∑ k ∈ r.divisors.filter (fun k => P (r / k)),
          (ArithmeticFunction.moebius k : R) * f (r / k) := by
  simp only [sum_filter]
  rw [← Nat.sum_div_divisors r (fun d =>
    if P d then (ArithmeticFunction.moebius d : R) * f d else 0), mul_sum]
  apply sum_congr rfl
  intro k hk
  by_cases h : P (r / k)
  · rw [ite_eq_left h, ite_eq_left h,
      moebius_div_of_squarefree hr (Nat.mem_divisors.mp hk).1]
    ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

theorem sum_moebius_filter_complement {R : Type*} [CommRing R]
    (n : ℕ) (hn : n ≠ 0) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → R) :
    (∑ d ∈ n.divisors.filter P, (ArithmeticFunction.moebius d : R) * f d) =
      (ArithmeticFunction.moebius (radical n) : R) *
        ∑ k ∈ (radical n).divisors.filter (fun k => P (radical n / k)),
          (ArithmeticFunction.moebius k : R) * f (radical n / k) := by
  rw [sum_moebius_filter_radical n hn P f]
  exact sum_moebius_filter_complement_squarefree _ (Nat.squarefree_prod_primeFactors n) P f

theorem sum_moebius_tail_complement {R : Type*} [CommRing R]
    (n D : ℕ) (hn : n ≠ 0) (f : ℕ → R) :
    (∑ d ∈ n.divisors.filter (fun d => D < d), (ArithmeticFunction.moebius d : R) * f d) =
      (ArithmeticFunction.moebius (radical n) : R) *
        ∑ k ∈ (radical n).divisors.filter (fun k => k * (D + 1) ≤ radical n),
          (ArithmeticFunction.moebius k : R) * f (radical n / k) := by
  calc
    _ = (ArithmeticFunction.moebius (radical n) : R) *
        ∑ k ∈ (radical n).divisors.filter (fun k => D < radical n / k),
          (ArithmeticFunction.moebius k : R) * f (radical n / k) :=
      sum_moebius_filter_complement n hn (fun d => D < d) f
    _ = _ := by
      congr 2
      apply filter_congr
      intro k hk
      rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le (Nat.pos_of_mem_divisors hk)]
      simp only [Nat.succ_eq_add_one, Nat.mul_comm]

end GoldbachCircleToolkit.MoebiusDivisorComplement
