/-
Perfect-number toolkit: the `isPerfect` predicate, the Euler-form witness bundle for odd
perfect numbers, and the elementary divisor-sum facts behind Euler's odd-perfect-number
structure theorem.

The defining condition `σ(n) = 2n` is expressed with the in-repo divisor sum
`GoldbachCircleToolkit.SigmaKit.sumDivisors`; nothing here is specialised to a particular
application, all statements hold for arbitrary natural numbers.

Main results:
* `isPerfect n`: the predicate `0 < n ∧ σ(n) = 2n` (positivity excludes the degenerate
  solution `n = 0` of `σ(0) = 2 · 0`);
* `EulerForm n`: the Euler-form witness bundle for odd perfect numbers, with the fields
  `p`, `α`, `m` and the constraints `p` prime, `α` odd, `p ≡ α ≡ 1 (mod 4)`,
  `n = p ^ α * m ^ 2` and `p ∤ m`;
* `isPerfect_ne_zero` / `isPerfect_ne_one`: every perfect number is nonzero and not `1`;
* `sumDivisors_even_of_odd_perfect`: an odd perfect number has even divisor sum;
* `isSquare_of_sumDivisors_odd`: an odd number with odd divisor sum is a perfect square
  (the Euler square part of the odd-perfect-number argument);
* `sumDivisors_mod_four_of_odd_perfect` / `not_four_dvd_sumDivisors_of_odd_perfect`:
  for an odd perfect number `σ(n) ≡ 2 (mod 4)`, so `4 ∤ σ(n)`;
* `isPerfect_iff_nat_perfect`: `isPerfect` agrees with Mathlib's `Nat.Perfect`
  (a bridge to `Nat.perfect_iff_sum_divisors_eq_two_mul`, not a restatement: it also
  transports the positivity condition).

Attribution: an independent formalization written for this repository, built on the in-repo
`GoldbachCircleToolkit.SigmaKit` (`sumDivisors`, `sumDivisors_prime_pow`,
`sumDivisors_prime_pow_odd_iff_even`, `sumDivisors_eq_prod_primeFactors`) and on Mathlib's
`Nat.Perfect` / `Nat.perfect_iff_sum_divisors_eq_two_mul` /
`Nat.isSquare_iff_even_factorization`.  The mathematical content is Euler's classical
odd-perfect-number structure theorem; the scope and the `EulerForm` fields are adapted from
the workspace-local platform modules `Conjectures.OddPerfect.RedBOddPerfectStructure` and
`Conjectures.OddPerfect.RedBPhi3Primitive` (Apache-2.0, `goldbach-proofs`), while the Lean
text here is written independently and no platform source is copied.  No external axiom is
used.  Full attribution lives in `docs/attribution.d/PerfectNumberKit.md`.
-/
import Mathlib
import GoldbachCircleToolkit.SigmaKit

namespace GoldbachCircleToolkit.PerfectNumberKit

open GoldbachCircleToolkit.SigmaKit

/-- The divisor sum `σ` acts as `2n` on a perfect number.  Positivity is part of the
definition so that `n = 0`, which trivially satisfies `σ(0) = 2 · 0`, is not called
perfect. -/
def isPerfect (n : ℕ) : Prop := 0 < n ∧ sumDivisors n = 2 * n

/-- The Euler form of an odd perfect number: a prime `p ≡ 1 (mod 4)` with odd exponent
`α ≡ 1 (mod 4)`, and a square multiplier `m ^ 2` coprime to `p`.  This is the existence
target of Euler's structure theorem for odd perfect numbers; it does not assert that `n`
is odd or perfect, those are supplied by the hypotheses of the users of this bundle. -/
structure EulerForm (n : ℕ) where
  /-- The special prime. -/
  p : ℕ
  /-- The exponent of the special prime. -/
  α : ℕ
  /-- The square root of the cofactor. -/
  m : ℕ
  /-- The special prime is prime. -/
  hp : p.Prime
  /-- The exponent of the special prime is odd. -/
  hα_odd : Odd α
  /-- The special prime is `1` modulo `4`. -/
  hp_mod4 : p % 4 = 1
  /-- The exponent of the special prime is `1` modulo `4`. -/
  hα_mod4 : α % 4 = 1
  /-- `n` factors as `p ^ α` times a square. -/
  hform : n = p ^ α * m ^ 2
  /-- The square multiplier is coprime to the special prime. -/
  hp_cop : ¬ p ∣ m

/-- A perfect number is nonzero (positivity is part of `isPerfect`). -/
lemma isPerfect_ne_zero {n : ℕ} (h : isPerfect n) : n ≠ 0 := Nat.ne_of_gt h.1

/-- A perfect number is not `1`, since `σ(1) = 1 ≠ 2 · 1`. -/
lemma isPerfect_ne_one {n : ℕ} (h : isPerfect n) : n ≠ 1 := by
  rintro rfl
  rw [isPerfect] at h
  have h1 : sumDivisors 1 = 1 := by
    simp [sumDivisors, Nat.divisors_one]
  rw [h1] at h
  norm_num at h

/-- An odd perfect number has even divisor sum, because `σ(n) = 2n`. -/
lemma sumDivisors_even_of_odd_perfect {n : ℕ} (hn : Odd n) (h : isPerfect n) :
    Even (sumDivisors n) := by
  obtain ⟨k, hk⟩ := hn
  rw [h.2, hk]
  exact even_two_mul (2 * k + 1)

/-- An odd number whose divisor sum is odd is a perfect square.  Every prime factor then
occurs to an even exponent: `σ(q ^ e)` is odd iff `e` is even
(`SigmaKit.sumDivisors_prime_pow_odd_iff_even`), and each `σ(q ^ v_q(n))` divides the odd
number `σ(n)` (`SigmaKit.sumDivisors_eq_prod_primeFactors`); the result follows from
`Nat.isSquare_iff_even_factorization`. -/
lemma isSquare_of_sumDivisors_odd {m : ℕ} (hm : Odd m) (hodd : Odd (sumDivisors m)) :
    IsSquare m := by
  rw [Nat.isSquare_iff_even_factorization]
  intro p hp
  by_cases hv : m.factorization p = 0
  · rw [hv]
    exact ⟨0, rfl⟩
  · have hm0 : m ≠ 0 := by
      rintro rfl
      norm_num at hm
    have hp_dvd : p ∣ m := Nat.dvd_of_factorization_pos hv
    have hp_mem : p ∈ m.primeFactors := hp.mem_primeFactors hp_dvd hm0
    have hp_odd : Odd p := Odd.of_dvd_nat hm hp_dvd
    have hdvd : sumDivisors (p ^ m.factorization p) ∣ sumDivisors m := by
      rw [sumDivisors_eq_prod_primeFactors hm0]
      exact Finset.dvd_prod_of_mem (fun q => sumDivisors (q ^ m.factorization q)) hp_mem
    have hodd_factor : Odd (sumDivisors (p ^ m.factorization p)) :=
      Odd.of_dvd_nat hodd hdvd
    exact (sumDivisors_prime_pow_odd_iff_even hp hp_odd).mp hodd_factor

/-- For an odd perfect number `n`, `σ(n) = 2n ≡ 2 (mod 4)`. -/
lemma sumDivisors_mod_four_of_odd_perfect {n : ℕ} (hn : Odd n) (h : isPerfect n) :
    sumDivisors n % 4 = 2 := by
  rw [h.2]
  obtain ⟨k, hk⟩ := hn
  rw [hk]
  omega

/-- For an odd perfect number `n`, `4` does not divide `σ(n) = 2n`, because `n` is odd. -/
lemma not_four_dvd_sumDivisors_of_odd_perfect {n : ℕ} (hn : Odd n) (h : isPerfect n) :
    ¬ 4 ∣ sumDivisors n := by
  intro h4
  have h2 := sumDivisors_mod_four_of_odd_perfect hn h
  rw [Nat.dvd_iff_mod_eq_zero] at h4
  omega

/-- `isPerfect` agrees with Mathlib's `Nat.Perfect`.  This is a bridge, not a restatement:
it transports the positivity condition of `isPerfect` through
`Nat.perfect_iff_sum_divisors_eq_two_mul`, and rewrites `Nat.Perfect`'s proper-divisor sum
into the divisor sum `SigmaKit.sumDivisors`. -/
lemma isPerfect_iff_nat_perfect {n : ℕ} : isPerfect n ↔ n.Perfect := by
  rw [isPerfect]
  constructor
  · rintro ⟨hn0, hσ⟩
    rw [Nat.perfect_iff_sum_divisors_eq_two_mul hn0]
    simpa [sumDivisors] using hσ
  · intro hperf
    refine ⟨hperf.2, ?_⟩
    have hσ : (∑ i ∈ n.divisors, i) = 2 * n :=
      (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    simpa [sumDivisors] using hσ

end GoldbachCircleToolkit.PerfectNumberKit
