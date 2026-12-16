import GoldbachCircleToolkit.SmoothNumberBasicKit

/-!
# Small-case checks for `SmoothNumberBasicKit`

Each of the kit's three main statements is read on one small instance.  The product
`2 * 3 * 5` goes through `squarefree_prod_distinct_primes`; the ordered pair count `d_2` goes
through `divisorTupleCount_squarefree`; the squarefree power sum `∑ 2 ^ ω(n)` over the divisors
of `6` goes through `sum_squarefree_pow_le`.  The Euler product bound is read with the weight
`1 / n` on the `3`-smooth numbers `1` and `2`.  Natural-valued finite sums are evaluated with
`decide`; the squarefreeness of the small numbers is proved from the shape of their prime
factorizations.
-/

namespace GoldbachCircleToolkit.SmoothNumberBasicDemo

open scoped BigOperators
open Finset
open GoldbachCircleToolkit.SmoothNumberBasic

/-- The ordered pair counts `d(n)` for `1 ≤ n ≤ 6`. -/
def d6 : ℕ → ℕ :=
  fun n => if n = 1 then 1 else if n = 2 then 2 else if n = 3 then 2 else if n = 4 then 3 else
    if n = 5 then 2 else 4

/-- On `1 ≤ n ≤ 6` the second Dirichlet power of `zeta` is the divisor-counting function. -/
theorem zetaPowTwoSix : ∀ n ∈ Finset.Icc 1 6, divisorTupleCount 2 n = d6 n := by
  intro n hn
  obtain ⟨_, hn6⟩ := Finset.mem_Icc.mp hn
  interval_cases n <;> simp [divisorTupleCount, pow_two, ArithmeticFunction.mul_apply, d6] <;>
    decide

/-- The product `2 * 3 * 5` is squarefree with prime factors `2, 3, 5`
(`squarefree_prod_distinct_primes` on the family `i ↦ i + 2`, `i ∈ {0, 1, 3}`). -/
theorem squarefreeProdDistinctPrimesDemo :
    Squarefree (30 : ℕ) ∧ (30 : ℕ).primeFactors = {2, 3, 5} := by
  have h := squarefree_prod_distinct_primes (s := ({0, 1, 3} : Finset ℕ))
    (f := fun i => i + 2) (by decide)
    (by intro a _ b _ hab; have hab' : a + 2 = b + 2 := hab; omega)
  have hp : (∏ i ∈ ({0, 1, 3} : Finset ℕ), (i + 2 : ℕ)) = 30 := by decide
  have hi : ({0, 1, 3} : Finset ℕ).image (fun i : ℕ => i + 2) = {2, 3, 5} := by decide
  rw [hp, hi] at h
  exact h

/-- The prime factorization of `6`. -/
theorem primeFactorsSix : (6 : ℕ).primeFactors = {2, 3} := by
  change (2 * 3 : ℕ).primeFactors = {2, 3}
  rw [Nat.primeFactors_mul (a := 2) (b := 3) (by decide) (by decide),
    (by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 3).primeFactors]
  decide

/-- The divisors `1, 2, 3, 6` of `6` are squarefree. -/
theorem squarefreeSix : ∀ n ∈ ({1, 2, 3, 6} : Finset ℕ), Squarefree n := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact squarefree_one
  · exact (by decide : Nat.Prime 2).squarefree
  · exact (by decide : Nat.Prime 3).squarefree
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hd
    have hle : x * x ≤ 6 := Nat.le_of_dvd (by norm_num) hd
    have hx2 : 2 ≤ x := hx.two_le
    have hx3 : x ≤ 2 := by nlinarith
    interval_cases x
    norm_num at hd

/-- On the squarefree number `6` the ordered pair count is `2 ^ ω(6) = 4`
(`divisorTupleCount_squarefree`). -/
theorem divisorTupleCountSquarefreeDemo :
    divisorTupleCount 2 6 = 4 ∧ 2 ^ (6 : ℕ).primeFactors.card = 4 := by
  refine ⟨?_, ?_⟩
  · rw [divisorTupleCount_squarefree 2 6 (squarefreeSix 6 (by decide)), primeFactorsSix]
    decide
  · rw [primeFactorsSix]; decide

/-- The squarefree power sum over the divisors `1, 2, 3, 6` of `6` with `k = 2`, read
through `sum_squarefree_pow_le`. -/
theorem sumSquarefreePowLeDemo :
    (∑ n ∈ ({1, 2, 3, 6} : Finset ℕ), (2 : ℝ) ^ n.primeFactors.card) ≤
      (6 : ℝ) * (1 + Real.log 6) ^ 2 :=
  sum_squarefree_pow_le _ 2 6 squarefreeSix (by decide)

/-- The same sum evaluated: `1 + 2 + 2 + 4 = 9`. -/
theorem sumSquarefreePowSix : (∑ n ∈ ({1, 2, 3, 6} : Finset ℕ), 2 ^ n.primeFactors.card) = 9 := by
  simp [primeFactorsSix, Nat.primeFactors_one, (by decide : Nat.Prime 2).primeFactors,
    (by decide : Nat.Prime 3).primeFactors]

/-- The Euler product bound for the weight `1 / n` on the `3`-smooth numbers `1` and `2`
(`smooth_sum_le_euler_product`). -/
theorem smoothSumLeEulerProductDemo :
    (∑ n ∈ ({1, 2} : Finset ℕ), (1 : ℝ) / n) ≤
      ∏ p ∈ (3 : ℕ).primesBelow, ∑' j, (1 : ℝ) / ((p ^ j : ℕ) : ℝ) := by
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n →
      (1 : ℝ) / ((m * n : ℕ) : ℝ) = (1 : ℝ) / (m : ℝ) * ((1 : ℝ) / (n : ℝ)) := by
    intro m n _
    rw [Nat.cast_mul, one_div, one_div, one_div, mul_inv_rev, mul_comm]
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun j : ℕ => ‖(1 : ℝ) / ((p ^ j : ℕ) : ℝ)‖) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hlt : (1 : ℝ) / p < 1 := by
      rw [div_lt_iff₀ hp0]; nlinarith
    have hnorm : (fun j : ℕ => ‖(1 : ℝ) / ((p ^ j : ℕ) : ℝ)‖) =
        fun j => ((1 : ℝ) / p) ^ j := by
      funext j
      rw [Real.norm_eq_abs, Nat.cast_pow, one_div_pow, abs_of_nonneg (by positivity)]
    rw [hnorm]
    exact summable_geometric_of_lt_one (by positivity) hlt
  have hs : ∀ n ∈ ({1, 2} : Finset ℕ), n ∈ (3 : ℕ).smoothNumbers := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · rw [Nat.mem_smoothNumbers']
      intro p _ hpd
      have : p ≤ 1 := Nat.le_of_dvd (by decide) hpd
      omega
    · rw [Nat.mem_smoothNumbers']
      intro p _ hpd
      have : p ≤ 2 := Nat.le_of_dvd (by decide) hpd
      omega
  exact smooth_sum_le_euler_product (fun n => (1 : ℝ) / (n : ℝ)) (fun n => by positivity)
    (by simp) hmul hsum 3 {1, 2} hs

end GoldbachCircleToolkit.SmoothNumberBasicDemo
