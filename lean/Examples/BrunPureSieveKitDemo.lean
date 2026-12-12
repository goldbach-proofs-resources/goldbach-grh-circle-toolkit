/-
Copyright (c) 2026 the goldbach-proofs-resources contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked examples for `GoldbachCircleToolkit.BrunPureSieveKit`.
-/
import GoldbachCircleToolkit.BrunPureSieveKit

namespace GoldbachCircleToolkit.BrunPureSieveDemo

open Finset GoldbachCircleToolkit.BrunPureSieve

/-! ## Example: the integers up to `N` without prime factor in `P` -/

/-- The sifted count of `[1, N]` by a finite set `P` of primes whose reciprocals sum to at
most `G`, at a truncation level `R` with `8 * G ≤ R + 1`.  The caller supplies the three
inputs of the pure sieve: the primes, the bound `G` and the level `R`. -/
theorem brunPureSieveKitDemo (N : ℕ) (P : Finset ℕ) (hP : ∀ l ∈ P, Nat.Prime l) (G : ℝ)
    (hG : ∑ l ∈ P, (1 : ℝ) / (l : ℝ) ≤ G) (R : ℕ) (hGR : 8 * G ≤ (R : ℝ) + 1) :
    |(((Finset.Icc 1 N).filter (fun n => ∀ l ∈ P, ¬ l ∣ n)).card : ℝ) -
        (N : ℝ) * ∏ l ∈ P, (1 - 1 / (l : ℝ))| ≤
      3 * (N : ℝ) * (1 / 2 : ℝ) ^ (R + 1) + ((P.card : ℝ) + 1) ^ (R + 1) := by
  have h := brun_pure_sieve_Icc_half_pow 1 N (by omega) P hP G hG R hGR
  rw [Nat.cast_one, add_sub_cancel_right] at h
  exact h

/-! ## Example: explicit inputs -/

/-- The integers of an interval prime to `30`, with `P = {2, 3, 5}`, `G = 31 / 30` and
`R = 9`.  The count is elementary here; the example shows how the density sum, the sieve
product and the number of sifting primes are evaluated for an explicit set. -/
theorem brunPureSieveCoprimeThirtyDemo (n₁ m : ℕ) (h : n₁ ≤ m + 1) :
    |(((Finset.Icc n₁ m).filter (fun n => ∀ l ∈ ({2, 3, 5} : Finset ℕ), ¬ l ∣ n)).card : ℝ) -
        ((m : ℝ) + 1 - (n₁ : ℝ)) * (4 / 15)| ≤
      3 * ((m : ℝ) + 1 - (n₁ : ℝ)) * (1 / 2 : ℝ) ^ 10 + (4 : ℝ) ^ 10 := by
  have hP : ∀ l ∈ ({2, 3, 5} : Finset ℕ), Nat.Prime l := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> norm_num
  have hsum : ∑ l ∈ ({2, 3, 5} : Finset ℕ), (1 : ℝ) / (l : ℝ) = 31 / 30 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
  have hprod : ∏ l ∈ ({2, 3, 5} : Finset ℕ), (1 - 1 / (l : ℝ)) = 4 / 15 := by
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  have hcard : (({2, 3, 5} : Finset ℕ).card : ℝ) + 1 = 4 := by
    rw [show ({2, 3, 5} : Finset ℕ).card = 3 by decide]
    norm_num
  have h0 := brun_pure_sieve_Icc_half_pow n₁ m h {2, 3, 5} hP (31 / 30) hsum.le 9
    (by norm_num)
  rw [hprod, hcard] at h0
  exact h0

/-! ## Example: the abstract statement with another kind of sifting element -/

/-- The abstract pure sieve does not need primes: here the sifting elements are the members
of an arbitrary finite set `P` of an arbitrary type, the weights are `1`, and `D n` records
which of them are attached to `n`.  A level of distribution with density `g` and error `r`
for the sets of at most `R + 1` sifting elements gives the number of `n` with `D n = ∅`. -/
theorem brunPureSieveAbstractDemo {ι α : Type*} [DecidableEq α] (Ω : Finset ι)
    (P : Finset α) (D : ι → Finset α) (hD : ∀ n ∈ Ω, D n ⊆ P) (g : α → ℝ)
    (hg0 : ∀ l ∈ P, 0 ≤ g l) (R : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hlevel : ∀ T : Finset α, T ⊆ P → T.card ≤ R + 1 →
      |((Ω.filter (fun n => T ⊆ D n)).card : ℝ) - (Ω.card : ℝ) * ∏ l ∈ T, g l| ≤ r)
    (G : ℝ) (hG : ∑ l ∈ P, g l ≤ G) (hGR : 8 * G ≤ (R : ℝ) + 1) :
    |((Ω.filter (fun n => D n = ∅)).card : ℝ) - (Ω.card : ℝ) * ∏ l ∈ P, (1 - g l)| ≤
      3 * (Ω.card : ℝ) * (1 / 2 : ℝ) ^ (R + 1) + r * ((P.card : ℝ) + 1) ^ (R + 1) := by
  have h := brun_pure_sieve_half_pow Ω (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) P D hD g hg0
    (Ω.card : ℝ) (Nat.cast_nonneg _) R r hr
    (fun T hT hc => by
      have h1 := hlevel T hT hc
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact h1)
    G hG hGR
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

end GoldbachCircleToolkit.BrunPureSieveDemo
