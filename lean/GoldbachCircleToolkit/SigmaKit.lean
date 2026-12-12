/-
General sigma / divisor / factorization / radical toolkit (pure Mathlib).

This module collects reusable facts about the divisor sum `σ(n) = ∑ d ∈ n.divisors, d`,
the prime-support radical `rad( n ) = ∏ p ∈ n.primeFactors, p`, and the `p`-adic
factorization (`n.factorization p`).  Nothing here is specialised to a particular
application: the statements hold for arbitrary natural numbers.

Main results:
* `sumDivisors` (`σ`), `radical` (`rad`), and the definitions are total on `ℕ`;
* `sumDivisors_mul_coprime`: `σ` is multiplicative on coprime arguments,
  `σ(m * n) = σ(m) * σ(n)` for `m.Coprime n`;
* `sumDivisors_prime_pow`: `σ(p^e) = ∑ i ∈ range (e + 1), p^i` for a prime `p`;
* `sumDivisors_eq_prod_primeFactors`: `σ(n) = ∏ q ∈ n.primeFactors, σ(q ^ v_q(n))`
  for `n ≠ 0` (the Euler-product decomposition of `σ`);
* `one_le_sumDivisors` / `sumDivisors_pos`: `σ(n) ≥ 1 > 0` for `n > 0`;
* `sumDivisors_prime_pow_odd_iff_even`: for an odd prime `p`, `σ(p^e)` is odd iff `e` is even;
* `radical_dvd`: `rad(n) ∣ n`; `radical_pos`: `0 < rad(n)` (with `rad(0) = 1`);
* `factorization_mul_apply` / `factorization_pow_apply`: `v_q(a*b) = v_q(a) + v_q(b)`
  and `v_q(n^k) = k * v_q(n)`; `prime_dvd_iff_one_le_factorization`: `q ∣ n ↔ 1 ≤ v_q(n)`
  for a prime `q` and `n ≠ 0`.

Mathematical source: classical elementary number theory (multiplicativity of `σ`, the
geometric-sum formula for the divisor sum of a prime power, additivity of `p`-adic
valuations, and the prime-support radical).  No external axiom is used.

Attribution: the Lean definitions and proofs are adapted (not an independent rewrite) from
the workspace-local platform modules `Conjectures.OddPerfect.RedBPhi3Primitive` and
`Conjectures.OddPerfect.RedBOddPerfectStructure` (Apache-2.0, `goldbach-proofs`; see the
repository `LICENSE`), which are original Lean formalizations of the same lemmas for the
odd-perfect-number programme.  No third-party source is copied wholesale; full attribution
lives in `docs/attribution.d/SigmaKit.md`.
-/
import Mathlib

namespace GoldbachCircleToolkit.SigmaKit

open scoped BigOperators

/-- The divisor sum `σ(n) = ∑ d ∈ n.divisors, d`.  For `n = 0` the sum is `0`. -/
def sumDivisors (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- The prime-support radical `rad(n) = ∏ p ∈ n.primeFactors, p`.  With the empty product
convention one has `rad(0) = rad(1) = 1`. -/
def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- `σ(n) ≥ 1` for `n > 0`, because `1 ∣ n`. -/
lemma one_le_sumDivisors {n : ℕ} (hn : 0 < n) : 1 ≤ sumDivisors n := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hmem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn0
  have h := Finset.single_le_sum (f := fun d : ℕ => d)
    (fun i _ => Nat.zero_le i) hmem
  simpa [sumDivisors] using h

/-- `σ(n) > 0` for `n > 0`. -/
lemma sumDivisors_pos {n : ℕ} (hn : 0 < n) : 0 < sumDivisors n :=
  lt_of_lt_of_le one_pos (one_le_sumDivisors hn)

/-- The divisor sum is multiplicative on coprime arguments:
`σ(m * n) = σ(m) * σ(n)` when `m` and `n` are coprime.  This is the `sumDivisors` form of
the Mathlib lemma `Nat.Coprime.sum_divisors_mul`. -/
lemma sumDivisors_mul_coprime {m n : ℕ} (hmn : m.Coprime n) :
    sumDivisors (m * n) = sumDivisors m * sumDivisors n := by
  simpa [sumDivisors] using hmn.sum_divisors_mul

/-- The divisor sum of a prime power is a geometric sum:
`σ(p^e) = ∑ i ∈ range (e + 1), p^i` for a prime `p`.  This is the `sumDivisors` form of
`sigma_prime_pow_eq_geom_sum` (`PadicThreeKit`, `OddPerfectSigmaGraphKit`); the closed form
`(p^(e+1) - 1)/(p - 1)` is `sigma_prime_pow`. -/
lemma sumDivisors_prime_pow {p e : ℕ} (hp : p.Prime) :
    sumDivisors (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  rw [sumDivisors, Nat.sum_divisors_prime_pow (f := fun i : ℕ => i) hp]

/-- Euler-product decomposition of the divisor sum:
`σ(n) = ∏ q ∈ n.primeFactors, σ(q ^ v_q(n))` for `n ≠ 0`.  This is the `sumDivisors` form
of `sigma1_eq_prod` (`OddPerfectSigmaGraphKit`). -/
lemma sumDivisors_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    sumDivisors n = ∏ q ∈ n.primeFactors, sumDivisors (q ^ n.factorization q) := by
  rw [sumDivisors, Nat.sum_divisors hn]
  refine Finset.prod_congr rfl ?_
  intro q hq
  rw [sumDivisors_prime_pow (Nat.prime_of_mem_primeFactors hq)]

/-- For an odd prime `p`, `σ(p^e)` is odd iff `e` is even.  This is the `sumDivisors` form
of `sum_divisors_prime_pow_odd_iff_even` (`OddPerfectSigmaGraphKit`). -/
lemma sumDivisors_prime_pow_odd_iff_even {p e : ℕ} (hp : p.Prime) (hodd : Odd p) :
    Odd (sumDivisors (p ^ e)) ↔ Even e := by
  rw [sumDivisors_prime_pow hp, Finset.odd_sum_iff_odd_card_odd]
  have hfilter : (Finset.range (e + 1)).filter (fun k => Odd (p ^ k)) = Finset.range (e + 1) := by
    refine Finset.filter_true_of_mem ?_
    intro k _
    exact Odd.pow hodd
  rw [hfilter, Finset.card_range, Nat.odd_add_one, Nat.not_odd_iff_even]

/-- The radical is positive: `0 < rad(n)` (for `n = 0` the product is `1`). -/
lemma radical_pos (n : ℕ) : 0 < radical n := by
  rw [radical]
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

/-- The radical divides its argument: `rad(n) ∣ n` (with `rad(0) = 1`). -/
lemma radical_dvd (n : ℕ) : radical n ∣ n := by
  rw [radical]
  exact Nat.prod_primeFactors_dvd n

/-- Factorization of a product at a point: `v_q(a * b) = v_q(a) + v_q(b)` for nonzero
`a` and `b`. -/
lemma factorization_mul_apply {a b q : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).factorization q = a.factorization q + b.factorization q := by
  rw [Nat.factorization_mul ha hb]
  simp only [Finsupp.add_apply]

/-- Factorization of a power at a point: `v_q(n^k) = k * v_q(n)`. -/
lemma factorization_pow_apply {n k q : ℕ} :
    (n ^ k).factorization q = k * n.factorization q := by
  rw [Nat.factorization_pow, Finsupp.nsmul_apply, Nat.nsmul_eq_mul]

/-- For a prime `q` and `n ≠ 0`, `q ∣ n` iff `1 ≤ v_q(n)`. -/
lemma prime_dvd_iff_one_le_factorization {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0) :
    q ∣ n ↔ 1 ≤ n.factorization q :=
  hq.dvd_iff_one_le_factorization hn

end GoldbachCircleToolkit.SigmaKit
