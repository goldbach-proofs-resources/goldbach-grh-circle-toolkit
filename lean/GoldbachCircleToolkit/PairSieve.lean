/-
# The two-dimensional (pair) sieve

`PairSieve.lean` supplies the quantitative half of the two-dimensional sieve on top of
`SieveFoundation.lean`: an explicit, non-asymptotic two-sided estimate for the number of
`u ≤ n` for which **both** `u` and `n - u` avoid every prime dividing `M`.

```lean
theorem pair_siftedSum_eq_main_add_error (n M : ℕ) (hM : Squarefree M)
    (hn : Nat.Coprime n M) :
    pairSiftedSum n M
      = (n : ℝ) * ∏ p ∈ M.primeFactors, (1 - 2 / (p : ℝ)) + pairError n M

theorem abs_pairError_le (n M : ℕ) : |pairError n M| ≤ (M.divisors.card : ℝ) ^ 2

theorem pair_sift_bound (n M : ℕ) (hM : Squarefree M) (hn : Nat.Coprime n M) :
    pairSiftedSum n M
      ≤ (n : ℝ) * ∏ p ∈ M.primeFactors, (1 - 2 / (p : ℝ)) + (M.divisors.card : ℝ) ^ 2

theorem pair_sift_lower (n M : ℕ) (hM : Squarefree M) (hn : Nat.Coprime n M) :
    (n : ℝ) * ∏ p ∈ M.primeFactors, (1 - 2 / (p : ℝ)) - (M.divisors.card : ℝ) ^ 2
      ≤ pairSiftedSum n M
```

The main term is the singular-series-style product `∏ (1 - 2/p)`; the error term `τ(M)²`
comes from bounding each of the `τ(M)²` pairs of divisors by `1`.

This is the shape needed by the binary Goldbach problem: taking `M` to be the product of
the primes up to `z` and `n` even, `pairSiftedSum n M` is exactly the number of `u ≤ n`
for which both `u` and `n - u` survive the sieve of level `z`.
-/
import GoldbachCircleToolkit.SelbergSieveKit

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

open GoldbachCircleToolkit.SelbergSieve

namespace GoldbachCircleToolkit.PairSieve

/-- If `d ∣ M` and `e ∣ M` and `n` is coprime to `M`, then `gcd d e ∣ n` forces
`d` and `e` to be coprime. -/
theorem coprime_of_gcd_dvd {n M d e : ℕ} (hn : Nat.Coprime n M) (hd : d ∣ M)
    (h : d.gcd e ∣ n) : d.Coprime e := by
  have hgM : d.gcd e ∣ M := (Nat.gcd_dvd_left d e).trans hd
  have h1 : d.gcd e ∣ n.gcd M := Nat.dvd_gcd h hgM
  rw [hn] at h1
  exact Nat.dvd_one.mp h1

/-- If `n` is coprime to `M` and `d, e` are divisors of `M` that share a factor, then
the pair count vanishes. -/
theorem card_pair_count_eq_zero_of_not_coprime {n M d e : ℕ} (hn : Nat.Coprime n M)
    (hd : d ∈ M.divisors) (_he : e ∈ M.divisors) (h : ¬ d.Coprime e) :
    ((Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u))).card = 0 := by
  refine pair_count_eq_zero ?_
  rintro hg
  exact h (coprime_of_gcd_dvd hn (Nat.dvd_of_mem_divisors hd) hg)

/-- Upper bound for the pair count in real form. -/
theorem card_pair_count_le_real (n d e : ℕ) (hd : 0 < d) (he : 0 < e) (hcop : d.Coprime e) :
    (((Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u))).card : ℝ)
      ≤ (n : ℝ) / ((d : ℝ) * (e : ℝ)) + 1 := by
  have h := card_pair_count_le n d e hd he hcop
  have h2 : ((n / (d * e) : ℕ) : ℝ) ≤ (n : ℝ) / ((d * e : ℕ) : ℝ) := Nat.cast_div_le
  have h3 : ((d * e : ℕ) : ℝ) = (d : ℝ) * (e : ℝ) := by push_cast; ring
  have h4 : (((Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u))).card : ℝ)
      ≤ ((n / (d * e) + 1 : ℕ) : ℝ) := by exact_mod_cast h
  have h5 : ((n / (d * e) + 1 : ℕ) : ℝ) = ((n / (d * e) : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [h3] at h2
  linarith

/-- Lower bound for the pair count in real form. -/
theorem card_pair_count_ge_real (n d e : ℕ) (hd : 0 < d) (he : 0 < e) (hcop : d.Coprime e) :
    (n : ℝ) / ((d : ℝ) * (e : ℝ))
      ≤ (((Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u))).card : ℝ) + 1 := by
  classical
  have hde : 0 < d * e := Nat.mul_pos hd he
  have hdeR : (0 : ℝ) < ((d : ℝ) * (e : ℝ)) := by positivity
  by_cases hc : crtRep n d e hcop ≤ n
  · rw [card_pair_count_eq n d e hd he hcop hc]
    set A := (n - crtRep n d e hcop) / (d * e) with hA
    set r := (n - crtRep n d e hcop) % (d * e) with hr
    have hlt : crtRep n d e hcop < d * e := crtRep_lt n d e hcop hde
    have h1 : n - crtRep n d e hcop = (d * e) * A + r :=
      (Nat.div_add_mod (n - crtRep n d e hcop) (d * e)).symm
    have hrlt : r < d * e := Nat.mod_lt _ hde
    have hdivR : ((n - crtRep n d e hcop : ℕ) : ℝ)
        = (A : ℝ) * ((d : ℝ) * (e : ℝ)) + (r : ℝ) := by
      rw [h1]
      push_cast
      ring
    have hcR : (n : ℝ) = ((n - crtRep n d e hcop : ℕ) : ℝ) + ((crtRep n d e hcop : ℕ) : ℝ) := by
      rw [Nat.cast_sub hc]; ring
    have hltR : ((crtRep n d e hcop : ℕ) : ℝ) < (d : ℝ) * (e : ℝ) := by exact_mod_cast hlt
    have hrR : (r : ℝ) < (d : ℝ) * (e : ℝ) := by exact_mod_cast hrlt
    have hcard : ((A + 1 : ℕ) : ℝ) = (A : ℝ) + 1 := by push_cast; ring
    rw [hcard]
    rw [div_le_iff₀ hdeR]
    nlinarith [hdivR, hcR, hltR, hrR]
  · have hc' : n < crtRep n d e hcop := Nat.lt_of_not_le hc
    rw [card_pair_count_eq_zero n d e hd he hcop hc']
    have hlt : crtRep n d e hcop < d * e := crtRep_lt n d e hcop hde
    have hltR : ((crtRep n d e hcop : ℕ) : ℝ) < (d : ℝ) * (e : ℝ) := by exact_mod_cast hlt
    have hnR : (n : ℝ) < ((crtRep n d e hcop : ℕ) : ℝ) := by exact_mod_cast hc'
    rw [div_le_iff₀ hdeR]
    nlinarith

/-- The error term of the two-dimensional expansion. -/
noncomputable def pairError (n M : ℕ) : ℝ :=
  ∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
    (if d.Coprime e then
      (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ)
        * ((((Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u))).card : ℝ)
            - (n : ℝ) / ((d : ℝ) * (e : ℝ)))
     else 0)

/-- Exact expansion of the sifted pair count into the Euler-product main term and the
error term. -/
theorem pair_siftedSum_eq_main_add_error (n M : ℕ) (hM : Squarefree M)
    (hn : Nat.Coprime n M) :
    pairSiftedSum n M
      = (n : ℝ) * ∏ p ∈ M.primeFactors, (1 - 2 / (p : ℝ)) + pairError n M := by
  classical
  have hM0 : M ≠ 0 := hM.ne_zero
  rw [pair_sum_expand n M hM0]
  unfold pairError
  -- the products appearing in the expansion
  have hstep1 : (∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
        (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ)
          * (∑ u ∈ Finset.range (n + 1), (if d ∣ u ∧ e ∣ (n - u) then (1 : ℝ) else 0)))
      = (∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
          (if d.Coprime e then
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ)
              * (∑ u ∈ Finset.range (n + 1),
                  (if d ∣ u ∧ e ∣ (n - u) then (1 : ℝ) else 0))
           else 0)) := by
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
    by_cases hc : d.Coprime e
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      have hz : (∑ u ∈ Finset.range (n + 1),
          (if d ∣ u ∧ e ∣ (n - u) then (1 : ℝ) else 0)) = 0 := by
        rw [Finset.sum_boole, card_pair_count_eq_zero_of_not_coprime hn hd he hc]
        simp
      rw [hz, mul_zero]
  have hstep2 : (∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
          (if d.Coprime e then
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ)
              * (∑ u ∈ Finset.range (n + 1),
                  (if d ∣ u ∧ e ∣ (n - u) then (1 : ℝ) else 0))
           else 0))
      = (∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
          (if d.Coprime e then
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ)
              * (((Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u))).card : ℝ)
           else 0)) := by
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
    by_cases hc : d.Coprime e
    · rw [ite_eq_left hc, ite_eq_left hc, Finset.sum_boole]
    · rw [ite_eq_right hc, ite_eq_right hc]
  have hstep3 : (∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
          (if d.Coprime e then
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ)
              * (((Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u))).card : ℝ)
           else 0))
      = (∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
          (if d.Coprime e then
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ)
              * ((n : ℝ) / ((d : ℝ) * (e : ℝ)))
           else 0))
        + (∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
          (if d.Coprime e then
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ)
              * ((((Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u))).card : ℝ)
                  - (n : ℝ) / ((d : ℝ) * (e : ℝ)))
           else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    by_cases hc : d.Coprime e
    · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]; ring
    · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc]; ring
  -- the main term is the Euler product
  have hNP : (∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
        (if d.Coprime e then ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
          * ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) else 0))
      = ∏ p ∈ M.primeFactors, (1 - 2 / (p : ℝ)) := by
    have h := sum_coprime_pairs_prod_primes M.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rwa [Nat.prod_primeFactors_of_squarefree hM] at h
  have hmain : (∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
        (if d.Coprime e then
          (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ)
            * ((n : ℝ) / ((d : ℝ) * (e : ℝ)))
         else 0))
      = (n : ℝ) * ∏ p ∈ M.primeFactors, (1 - 2 / (p : ℝ)) := by
    have hterm : ∀ d ∈ M.divisors, ∀ e ∈ M.divisors,
        (if d.Coprime e then
          (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ)
            * ((n : ℝ) / ((d : ℝ) * (e : ℝ)))
         else 0)
        = (n : ℝ) * (if d.Coprime e then
            ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
              * ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) else 0) := by
      intro d hd e he
      have hd0 : (d : ℝ) ≠ 0 := by
        have h := Nat.pos_of_mem_divisors hd
        exact_mod_cast h.ne'
      have he0 : (e : ℝ) ≠ 0 := by
        have h := Nat.pos_of_mem_divisors he
        exact_mod_cast h.ne'
      by_cases hc : d.Coprime e
      · rw [ite_eq_left hc, ite_eq_left hc]
        field_simp
      · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
    calc (∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
          (if d.Coprime e then
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ)
              * ((n : ℝ) / ((d : ℝ) * (e : ℝ)))
           else 0))
        = (∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
            (n : ℝ) * (if d.Coprime e then
              ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
                * ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) else 0)) :=
          Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => hterm d hd e he
      _ = (n : ℝ) * (∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
            (if d.Coprime e then
              ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
                * ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) else 0)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [Finset.mul_sum]
      _ = (n : ℝ) * ∏ p ∈ M.primeFactors, (1 - 2 / (p : ℝ)) := by rw [hNP]
  rw [hstep1, hstep2, hstep3, hmain]

/-- The error term of the two-dimensional expansion is bounded by `τ(M)²`. -/
theorem abs_pairError_le (n M : ℕ) :
    |pairError n M| ≤ (M.divisors.card : ℝ) ^ 2 := by
  classical
  unfold pairError
  have hmu_cast : ∀ z : ℤ, |z| ≤ 1 → |(z : ℝ)| ≤ 1 := by
    intro z hz
    have h1 : -1 ≤ z := (abs_le.mp hz).1
    have h2 : z ≤ 1 := (abs_le.mp hz).2
    interval_cases z <;> norm_num
  have hterm : ∀ d ∈ M.divisors, ∀ e ∈ M.divisors,
      |(if d.Coprime e then
        (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ)
          * ((((Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u))).card : ℝ)
              - (n : ℝ) / ((d : ℝ) * (e : ℝ)))
       else 0)| ≤ 1 := by
    intro d hd e he
    by_cases hc : d.Coprime e
    · rw [ite_eq_left hc]
      have hmud : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 :=
        hmu_cast _ (ArithmeticFunction.abs_moebius_le_one (n := d))
      have hmue : |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 :=
        hmu_cast _ (ArithmeticFunction.abs_moebius_le_one (n := e))
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hepos : 0 < e := Nat.pos_of_mem_divisors he
      have hu := card_pair_count_le_real n d e hdpos hepos hc
      have hl := card_pair_count_ge_real n d e hdpos hepos hc
      have hdiff : |(((Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u))).card : ℝ)
          - (n : ℝ) / ((d : ℝ) * (e : ℝ))| ≤ 1 := by
        rw [abs_sub_le_iff]
        constructor <;> linarith
      calc |(ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ)
            * ((((Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u))).card : ℝ)
                - (n : ℝ) / ((d : ℝ) * (e : ℝ)))| 
          = |(ArithmeticFunction.moebius d : ℝ)| * |(ArithmeticFunction.moebius e : ℝ)|
            * |((((Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u))).card : ℝ)
                - (n : ℝ) / ((d : ℝ) * (e : ℝ)))| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 * 1 := by
            refine mul_le_mul (mul_le_mul hmud hmue (abs_nonneg _) zero_le_one) hdiff
              (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    · rw [ite_eq_right hc, abs_zero]
      norm_num
  calc |(∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
        (if d.Coprime e then
          (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ)
            * ((((Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u))).card : ℝ)
                - (n : ℝ) / ((d : ℝ) * (e : ℝ)))
         else 0))|
      ≤ ∑ d ∈ M.divisors, |∑ e ∈ M.divisors,
          (if d.Coprime e then
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ)
              * ((((Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u))).card : ℝ)
                  - (n : ℝ) / ((d : ℝ) * (e : ℝ)))
           else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
        |(if d.Coprime e then
          (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ)
            * ((((Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u))).card : ℝ)
                - (n : ℝ) / ((d : ℝ) * (e : ℝ)))
         else 0)| := by
        refine Finset.sum_le_sum fun d hd => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ M.divisors, ∑ e ∈ M.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => hterm d hd e he
    _ = (M.divisors.card : ℝ) * (M.divisors.card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (M.divisors.card : ℝ) ^ 2 := by ring

/-- **Two-dimensional sieve bound.**  If `n` is coprime to the squarefree modulus `M`,
then the number of `u ≤ n` for which both `u` and `n - u` are coprime to `M` is at most
`n · ∏_{p ∣ M} (1 - 2/p) + τ(M)²`. -/
theorem pair_sift_bound (n M : ℕ) (hM : Squarefree M) (hn : Nat.Coprime n M) :
    pairSiftedSum n M
      ≤ (n : ℝ) * ∏ p ∈ M.primeFactors, (1 - 2 / (p : ℝ)) + (M.divisors.card : ℝ) ^ 2 := by
  rw [pair_siftedSum_eq_main_add_error n M hM hn]
  have h := (abs_le.mp (abs_pairError_le n M)).2
  linarith

/-- **Matching lower bound.**  The same count is at least
`n · ∏_{p ∣ M} (1 - 2/p) - τ(M)²`, so the Euler product is the main term up to
`O(τ(M)²)` — a two-sided, non-asymptotic fundamental lemma for pairs. -/
theorem pair_sift_lower (n M : ℕ) (hM : Squarefree M) (hn : Nat.Coprime n M) :
    (n : ℝ) * ∏ p ∈ M.primeFactors, (1 - 2 / (p : ℝ)) - (M.divisors.card : ℝ) ^ 2
      ≤ pairSiftedSum n M := by
  rw [pair_siftedSum_eq_main_add_error n M hM hn]
  have h := (abs_le.mp (abs_pairError_le n M)).1
  linarith

end GoldbachCircleToolkit.PairSieve

