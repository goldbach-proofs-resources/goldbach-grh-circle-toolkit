/-
Square-radical glue for natural numbers (pure Mathlib).

Three elementary lemmas about the prime-support radical `rad(n) = ∏ p ∈ n.primeFactors, p`,
written inline as `n.primeFactors.prod id`.  The module deliberately does **not** define a
`radical`: the toolkit already has the bare name under two namespaces
(`GoldbachCircleToolkit.SigmaKit.radical`, `GoldbachCircleToolkit.MoebiusDivisorComplement.radical`),
and `SigmaKit.radical n` is definitionally equal to `n.primeFactors.prod id`, so the inline
expression reuses the notion with no new name and no inter-kit import.

Main results:
* `odd_prod_iff`: a finite product of naturals is odd iff every factor is odd;
* `radical_sq_le_of_isSquare`: `(rad m)^2 ≤ m` for a nonzero square `m`;
* `radical_factorization_eq_one_of_mem`: `(rad t).factorization q = 1` for every prime
  `q ∈ t.primeFactors`.

Nothing here imports any `GoldbachCircleToolkit.*` module, so the kit is a pure-Mathlib drop-in
with no inter-kit dependency.

Mathematical source: classical elementary number theory (parity of a finite product, the
prime-factorisation of a square, and `p`-adic valuations of a squarefree product).  The
statements and proofs are adapted from the workspace-local platform modules
`Conjectures.OddPerfect.RedBExternalRadicalTopProduct` and
`Conjectures.OddPerfect.RedBSigmaGraphEscape` (Apache-2.0, `goldbach-proofs`); the
platform-specific odd-perfect-number hypotheses are removed and the results are stated for
arbitrary natural numbers.  No external axiom is used.  Full attribution lives in
`docs/attribution.d/SquareRadicalKit.md`.
-/
import Mathlib

namespace GoldbachCircleToolkit.SquareRadicalKit

open scoped BigOperators

/-- A finite product of natural numbers is odd if and only if every factor is odd. -/
lemma odd_prod_iff {s : Finset ℕ} (f : ℕ → ℕ) :
    Odd (∏ p ∈ s, f p) ↔ ∀ p ∈ s, Odd (f p) := by
  constructor
  · intro h p hp
    exact h.of_dvd_nat (Finset.dvd_prod_of_mem f hp)
  · refine Finset.induction_on s ?_ ?_
    · intro _
      simp
    · intro a t hat ih h
      rw [Finset.prod_insert hat, Nat.odd_mul]
      refine ⟨h a (Finset.mem_insert_self a t), ih ?_⟩
      intro p hp
      exact h p (Finset.mem_insert_of_mem hp)

/-- If `m ≠ 0` is a square, then the square of its prime-support radical is at most `m`:
`(∏ p ∈ m.primeFactors, p)^2 ≤ m`.  The hypothesis `m ≠ 0` is sharp (`m = 0` is a square while
both sides degenerate to `1^2 ≤ 0`). -/
lemma radical_sq_le_of_isSquare {m : ℕ} (hm_ne : m ≠ 0) (hsq : IsSquare m) :
    (m.primeFactors.prod id) ^ 2 ≤ m := by
  calc (m.primeFactors.prod id) ^ 2
      = m.primeFactors.prod id * m.primeFactors.prod id := pow_two _
    _ = m.primeFactors.prod (fun p => p * p) := (Finset.prod_mul_distrib).symm
    _ = m.primeFactors.prod (fun p => p ^ 2) := by simp [pow_two]
    _ ≤ m.primeFactors.prod (fun p => p ^ m.factorization p) := by
        refine Finset.prod_le_prod ?_
        intro p hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_even : Even (m.factorization p) :=
          (Nat.isSquare_iff_even_factorization.mp hsq) p hp_prime
        have hp_pos : 0 < m.factorization p :=
          hp_prime.factorization_pos_of_dvd hm_ne (Nat.dvd_of_mem_primeFactors hp)
        have h2le : 2 ≤ m.factorization p := by
          rcases hp_even with ⟨k, hk⟩
          omega
        exact Nat.pow_le_pow_right hp_prime.pos h2le
    _ = m := (Nat.prod_primeFactors_pow_factorization hm_ne).symm

/-- For a prime `q` in the prime support of `t`, the `q`-adic valuation of the prime-support
radical `t.primeFactors.prod id` is exactly `1`. -/
lemma radical_factorization_eq_one_of_mem {t q : ℕ} (hq : q.Prime)
    (hq_mem : q ∈ t.primeFactors) :
    (t.primeFactors.prod id).factorization q = 1 := by
  have hfac : (t.primeFactors.prod id).factorization q =
      t.primeFactors.sum (fun x => x.factorization q) :=
    Nat.factorization_prod_apply (p := q) (S := t.primeFactors) (g := id)
      (fun x hx => (Nat.prime_of_mem_primeFactors hx).ne_zero)
  have hsum : t.primeFactors.sum (fun x => x.factorization q) = q.factorization q :=
    Finset.sum_eq_single_of_mem q hq_mem (fun b hb hbq => by
      have hb_prime : b.Prime := Nat.prime_of_mem_primeFactors hb
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hbq ((Nat.prime_dvd_prime_iff_eq hq hb_prime).mp hd).symm)
  rw [hfac, hsum, Nat.Prime.factorization_self hq]

end GoldbachCircleToolkit.SquareRadicalKit
