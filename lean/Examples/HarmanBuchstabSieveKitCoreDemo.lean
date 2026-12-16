import GoldbachCircleToolkit.HarmanBuchstabSieveKitCore

/-!
# Worked examples for `GoldbachCircleToolkit.HarmanBuchstabSieveKitCore`

Concrete small-prime instances of the finite Buchstab identities and of the
Harman role decomposition / comparison bounds, with the set `A = {0, …, 30}`,
weights `w = 1` and prime thresholds `2, 3, 5`, plus the **computed numeric
values** `S(A, 1, 2) = 31`, `S(A, 1, 3) = 15`, `S(A, 1, 5) = 10`,
`S(A_2, 1, 2) = 16`, `S(A_3, 1, 2) = 11`, `S(A_3, 1, 3) = 5`, and
`S(A_6, 1, 2) = 6`. The role predicate is `good p := (p = 2)`, so the good
prime is `2` and the bad prime is `3`; the discarded remainder is
`S(A_6, 1, 2) = 6`.

The file ends with `#print axioms` for every public theorem of the module.
-/

open scoped BigOperators
open Finset
open GoldbachCircleToolkit.HarmanBuchstabSieve

noncomputable section

namespace GoldbachCircleToolkitExamples.HarmanBuchstabSieveKitCoreDemo

/-! ## Decision procedure and small numeric sieve values -/

/-- `rough 5 7`: neither `2` nor `3` divides `7`. -/
theorem demo_rough_five_seven : rough 5 7 := by decide

/-- `¬ rough 5 9`: the prime `3` divides `9`. -/
theorem demo_not_rough_five_nine : ¬ rough 5 9 := by decide

private lemma rough_two (n : ℕ) : rough 2 n := by
  intro p hp hlt _
  have := hp.two_le
  omega

/-- At threshold `2` no prime is excluded, so every element of `A` survives. -/
private lemma sieveSum_two (A : Finset ℕ) (w : ℕ → ℝ) :
    sieveSum A w 2 = ∑ n ∈ A, w n := by
  rw [sieveSum_eq_sum_filter]
  congr 1
  ext n
  simp [siftedPart, rough_two]

private lemma sieveSum_one_eq_card (A : Finset ℕ) (z : ℕ) :
    sieveSum A (fun _ => 1) z = ((A.filter (fun n => rough z n)).card : ℝ) := by
  rw [sieveSum_eq_sum_filter]
  simp [siftedPart]

private lemma sieveSum_one_at_two (A : Finset ℕ) :
    sieveSum A (fun _ => 1) 2 = (A.card : ℝ) := by
  rw [sieveSum_two]
  simp

/-- `S(A, 1, 2) = 31` on `A = {0, …, 30}`: every element survives at level `2`. -/
theorem demo_sieveSum_range31_z2 : sieveSum (Finset.range 31) (fun _ => 1) 2 = 31 := by
  rw [sieveSum_one_at_two]
  simp

/-- `S(A, 1, 3) = 15` on `A = {0, …, 30}`: the surviving elements are the odd
numbers `1, 3, …, 29`. -/
theorem demo_sieveSum_range31_z3 : sieveSum (Finset.range 31) (fun _ => 1) 3 = 15 := by
  rw [sieveSum_one_eq_card]
  have h : (Finset.range 31).filter (fun n => rough 3 n)
      = {1,3,5,7,9,11,13,15,17,19,21,23,25,27,29} := by decide
  rw [h]
  norm_num

/-- `S(A, 1, 5) = 10` on `A = {0, …, 30}`: the numbers with no prime divisor
below `5` are `1, 5, 7, 11, 13, 17, 19, 23, 25, 29`. -/
theorem demo_sieveSum_range31_z5 : sieveSum (Finset.range 31) (fun _ => 1) 5 = 10 := by
  rw [sieveSum_one_eq_card]
  have h : (Finset.range 31).filter (fun n => rough 5 n)
      = {1,5,7,11,13,17,19,23,25,29} := by decide
  rw [h]
  norm_num

/-- `S(A_2, 1, 2) = 16` for the `16` even numbers in `{0, …, 30}`. -/
theorem demo_sieveSum_multiples2_at2 :
    sieveSum (multiplesPart (Finset.range 31) 2) (fun _ => 1) 2 = 16 := by
  rw [sieveSum_one_at_two]
  have h : (multiplesPart (Finset.range 31) 2).card = 16 := by decide
  exact_mod_cast h

/-- `S(A_3, 1, 2) = 11` for the `11` multiples of `3` in `{0, …, 30}`. -/
theorem demo_sieveSum_multiples3_at2 :
    sieveSum (multiplesPart (Finset.range 31) 3) (fun _ => 1) 2 = 11 := by
  rw [sieveSum_one_at_two]
  have h : (multiplesPart (Finset.range 31) 3).card = 11 := by decide
  exact_mod_cast h

/-- `S(A_3, 1, 3) = 5`: among the multiples of `3` only the odd ones
`3, 9, 15, 21, 27` avoid the prime `2`. -/
theorem demo_sieveSum_multiples3_at3 :
    sieveSum (multiplesPart (Finset.range 31) 3) (fun _ => 1) 3 = 5 := by
  rw [sieveSum_one_eq_card]
  have h : (multiplesPart (Finset.range 31) 3).filter (fun n => rough 3 n)
      = {3,9,15,21,27} := by decide
  rw [h]
  norm_num

/-- `S(A_6, 1, 2) = 6` for the six multiples of `6` in `{0, …, 30}`. -/
theorem demo_sieveSum_multiples6_at2 :
    sieveSum (multiplesPart (Finset.range 31) (3 * 2)) (fun _ => 1) 2 = 6 := by
  rw [sieveSum_one_at_two]
  have h : (multiplesPart (Finset.range 31) (3 * 2)).card = 6 := by decide
  exact_mod_cast h

/-! ## The five main theorems at `z₁ = 2`, `z₂ = 5`, `A = {0, …, 30}` -/

/-- **Buchstab identity, concrete instance.** Here
`31 - (16 + 5) = 10`, matching `demo_sieveSum_range31_z5`. -/
theorem demo_buchstab_identity_small :
    sieveSum (Finset.range 31) (fun _ => 1) 5
      = sieveSum (Finset.range 31) (fun _ => 1) 2
        - ∑ p ∈ (Finset.Ico 2 5).filter Nat.Prime,
            sieveSum (multiplesPart (Finset.range 31) p) (fun _ => 1) p :=
  buchstab_identity_finset (Finset.range 31) (fun _ => 1) (by norm_num)

/-- The numerical first-order sum `S(A_2, 1, 2) + S(A_3, 1, 3) = 16 + 5 = 21`. -/
theorem demo_two_step_first_order_products :
    ∑ p ∈ (Finset.Ico 2 5).filter Nat.Prime,
        sieveSum (multiplesPart (Finset.range 31) p) (fun _ => 1) p = 21 := by
  have hP : (Finset.Ico 2 5).filter Nat.Prime = {2, 3} := by decide
  rw [hP]
  simp [demo_sieveSum_multiples2_at2, demo_sieveSum_multiples3_at3]
  norm_num

/-- **Two-step Buchstab identity, concrete instance**:
`S(A, 1, 5) = S(A, 1, 2) - ∑_{p} S(A_p, 1, 2) + ∑_{q < p} S(A_{pq}, 1, q)`. -/
theorem demo_buchstab_two_step_small :
    sieveSum (Finset.range 31) (fun _ => 1) 5
      = sieveSum (Finset.range 31) (fun _ => 1) 2
        - ∑ p ∈ (Finset.Ico 2 5).filter Nat.Prime,
            sieveSum (multiplesPart (Finset.range 31) p) (fun _ => 1) 2
        + ∑ q ∈ (Finset.Ico 2 5).filter Nat.Prime,
            ∑ p ∈ ((Finset.Ico 2 5).filter Nat.Prime).filter (fun p => q < p),
              sieveSum (multiplesPart (Finset.range 31) (p * q)) (fun _ => 1) q :=
  buchstab_two_step_identity (Finset.range 31) (fun _ => 1) (by norm_num)

/-- The numerical two-step first-order sum
`S(A_2, 1, 2) + S(A_3, 1, 2) = 16 + 11 = 27`. -/
theorem demo_two_step_base_sum :
    ∑ p ∈ (Finset.Ico 2 5).filter Nat.Prime,
        sieveSum (multiplesPart (Finset.range 31) p) (fun _ => 1) 2 = 27 := by
  have hP : (Finset.Ico 2 5).filter Nat.Prime = {2, 3} := by decide
  rw [hP, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3),
    demo_sieveSum_multiples2_at2, demo_sieveSum_multiples3_at2]
  norm_num

/-- The numerical second-order sum: only the pair `(q, p) = (2, 3)` contributes,
with value `S(A_6, 1, 2) = 6`. -/
theorem demo_two_step_second_order :
    ∑ q ∈ (Finset.Ico 2 5).filter Nat.Prime,
        ∑ p ∈ ((Finset.Ico 2 5).filter Nat.Prime).filter (fun p => q < p),
          sieveSum (multiplesPart (Finset.range 31) (p * q)) (fun _ => 1) q = 6 := by
  have hP : (Finset.Ico 2 5).filter Nat.Prime = {2, 3} := by decide
  rw [hP]
  rw [Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3)]
  have h1 : (({2, 3} : Finset ℕ).filter (fun p => 2 < p)) = {3} := by decide
  have h2 : (({2, 3} : Finset ℕ).filter (fun p => 3 < p)) = ∅ := by decide
  rw [h1, h2]
  simpa using demo_sieveSum_multiples6_at2

/-- **Harman role split, concrete instance** with `good p := (p = 2)`:
the good role `2` is kept at `S(A_2, 1, 2)`, the bad role `3` is expanded to
the base level `S(A_3, 1, 2)`, and the discarded remainder is
`S(A_6, 1, 2)`. Numerically `10 = 31 - 16 - 11 + 6`. -/
theorem demo_harman_role_split_small :
    sieveSum (Finset.range 31) (fun _ => 1) 5
      = sieveSum (Finset.range 31) (fun _ => 1) 2
        - ∑ p ∈ goodPrimes 2 5 (fun p => p = 2),
            sieveSum (multiplesPart (Finset.range 31) p) (fun _ => 1) p
        - ∑ p ∈ badPrimes 2 5 (fun p => p = 2),
            sieveSum (multiplesPart (Finset.range 31) p) (fun _ => 1) 2
        + harmanDiscarded (Finset.range 31) (fun _ => 1) 2 5 (fun p => p = 2) :=
  harman_role_split_identity (Finset.range 31) (fun _ => 1) (by norm_num) (fun p => p = 2)

/-- The discarded remainder for `good p := (p = 2)` is `6`: the bad prime `3`
gets the single inner prime `q = 2`, contributing `S(A_{3·2}, 1, 2) = 6`. -/
theorem demo_harmanDiscarded_value :
    harmanDiscarded (Finset.range 31) (fun _ => 1) 2 5 (fun p => p = 2) = 6 := by
  rw [harmanDiscarded]
  have hb : badPrimes 2 5 (fun p => p = 2) = {3} := by decide
  rw [hb, Finset.sum_singleton]
  have hi : (Finset.Ico 2 3).filter Nat.Prime = {2} := by decide
  rw [hi, Finset.sum_singleton]
  exact demo_sieveSum_multiples6_at2

/-- The good-role sum is `S(A_2, 1, 2) = 16`. -/
theorem demo_good_role_sum :
    ∑ p ∈ goodPrimes 2 5 (fun p => p = 2),
        sieveSum (multiplesPart (Finset.range 31) p) (fun _ => 1) p = 16 := by
  have hg : goodPrimes 2 5 (fun p => p = 2) = {2} := by decide
  rw [hg, Finset.sum_singleton]
  exact demo_sieveSum_multiples2_at2

/-- The bad-role base sum is `S(A_3, 1, 2) = 11`. -/
theorem demo_bad_role_sum :
    ∑ p ∈ badPrimes 2 5 (fun p => p = 2),
        sieveSum (multiplesPart (Finset.range 31) p) (fun _ => 1) 2 = 11 := by
  have hb : badPrimes 2 5 (fun p => p = 2) = {3} := by decide
  rw [hb, Finset.sum_singleton]
  exact demo_sieveSum_multiples3_at2

/-- **Harman role lower bound, concrete instance**: dropping the nonnegative
discarded remainder `6` from the role split identity gives the valid lower
bound `31 - 16 - 11 = 4 ≤ 10 = S(A, 1, 5)`. -/
theorem demo_harman_role_lower_bound_small :
    sieveSum (Finset.range 31) (fun _ => 1) 5
      ≥ sieveSum (Finset.range 31) (fun _ => 1) 2
        - ∑ p ∈ goodPrimes 2 5 (fun p => p = 2),
            sieveSum (multiplesPart (Finset.range 31) p) (fun _ => 1) p
        - ∑ p ∈ badPrimes 2 5 (fun p => p = 2),
            sieveSum (multiplesPart (Finset.range 31) p) (fun _ => 1) 2 :=
  harman_role_decomposition_lower_bound (Finset.range 31) (fun _ => 1) (by norm_num)
    (fun p => p = 2) (by intro n _; norm_num)

/-- **Harman comparison principle, concrete instance** with `w = w* = 1`, zero
errors `E = Ebase = 0`, and zero role errors. The conclusion reads
`S(A, 1, 5) - harmanDiscarded(w*) - 0 ≤ S(A, 1, 5)`, i.e. `10 - 6 ≤ 10`. -/
theorem demo_harman_comparison_small :
    sieveSum (Finset.range 31) (fun _ => 1) 5
      - harmanDiscarded (Finset.range 31) (fun _ => 1) 2 5 (fun p => p = 2) - 0
      ≤ sieveSum (Finset.range 31) (fun _ => 1) 5 :=
  harman_comparison_lower_bound (E := 0) (Ebase := 0) (Finset.range 31)
    (fun _ => 1) (fun _ => 1) (by norm_num) (fun p => p = 2) (by intro n _; norm_num)
    (fun _ => 0) (fun _ => 0)
    (by simp) (by intro p _hp; simp) (by intro p _hp; simp) (by simp)

/-! ## Axioms printed for every public theorem -/

#print axioms GoldbachCircleToolkit.HarmanBuchstabSieve.rough_iff
#print axioms GoldbachCircleToolkit.HarmanBuchstabSieve.rough_mono
#print axioms GoldbachCircleToolkit.HarmanBuchstabSieve.sieveSum_eq_sum_filter
#print axioms GoldbachCircleToolkit.HarmanBuchstabSieve.sieveSum_sub_sieveSum
#print axioms GoldbachCircleToolkit.HarmanBuchstabSieve.rough_sdiff_iff
#print axioms GoldbachCircleToolkit.HarmanBuchstabSieve.sum_rough_diff_eq_prime_fibers
#print axioms GoldbachCircleToolkit.HarmanBuchstabSieve.sieveSum_multiplesPart_prime
#print axioms GoldbachCircleToolkit.HarmanBuchstabSieve.buchstab_identity_finset
#print axioms GoldbachCircleToolkit.HarmanBuchstabSieve.multiplesPart_multiplesPart
#print axioms GoldbachCircleToolkit.HarmanBuchstabSieve.sum_step_expand
#print axioms GoldbachCircleToolkit.HarmanBuchstabSieve.two_step_double_sum_reindex
#print axioms GoldbachCircleToolkit.HarmanBuchstabSieve.buchstab_two_step_identity
#print axioms GoldbachCircleToolkit.HarmanBuchstabSieve.sum_over_primes_split
#print axioms GoldbachCircleToolkit.HarmanBuchstabSieve.harman_role_split_identity
#print axioms GoldbachCircleToolkit.HarmanBuchstabSieve.sieveSum_nonneg
#print axioms GoldbachCircleToolkit.HarmanBuchstabSieve.harmanDiscarded_nonneg
#print axioms GoldbachCircleToolkit.HarmanBuchstabSieve.harman_role_decomposition_lower_bound
#print axioms GoldbachCircleToolkit.HarmanBuchstabSieve.harman_comparison_lower_bound

end GoldbachCircleToolkitExamples.HarmanBuchstabSieveKitCoreDemo
