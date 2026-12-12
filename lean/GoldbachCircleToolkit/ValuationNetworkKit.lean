/-
General valuation-network toolkit (pure Mathlib).

`incomingValuation p q e` is the `q`-adic valuation of the divisor sum of the prime power
`p ^ e`, written with `Nat.factorization` (so `v_q(n)` is `n.factorization q`):

    `incomingValuation p q e = v_q(∑ d ∈ (p ^ e).divisors, d)`.

This module provides the generic valuation-transport and receiver-deficit equivalence layer:

  * `sigma_t_factorization_eq_sum`: the valuation `v_q(∑ d ∈ t.divisors, d)` decomposes as the
    sum of the incoming valuations `incomingValuation p q (t.factorization p)` over the prime
    factors `p` of `t`;
  * `val_bound_iff_receiver_deficit` and `val_bound_iff_receiver_deficit_sum`: under a
    conservation equation, an upper bound `A + B + C ≤ k` in `q`-adic valuation is equivalent to
    a lower bound on the receiver deficit;
  * `valuationBound` and `receiverDeficitBound`: propositional reduction interfaces for such
    bounds.  They are pure `Prop` definitions; no theorem asserting that such a bound holds is
    claimed in this module.

Nothing here imports any `GoldbachCircleToolkit.*` module (the connection to other kits is
documented in the demo's prose only), so this kit has no cyclic dependency and its only import
is `Mathlib`.

Mathematical source: the valuation-transport and receiver-deficit equivalences of the
valuation-network reduction layer in the workspace-local platform modules (Apache-2.0,
`goldbach-proofs`), restated here as general facts about natural numbers with all
platform-specific structure abstracted away.  No platform or third-party source is copied;
every lemma is proved directly from Mathlib (`Nat.factorization`, `Nat.primeFactors`,
`Nat.divisors`, `Nat.sum_divisors`, `Nat.sum_divisors_prime_pow`, `Nat.factorization_prod_apply`).
Full attribution lives in `docs/attribution.d/ValuationNetworkKit.md`.
-/
import Mathlib

namespace GoldbachCircleToolkit.ValuationNetworkKit

/-- The `q`-adic valuation of the divisor sum of the prime power `p ^ e`:
`v_q(∑ d ∈ (p ^ e).divisors, d)`. -/
def incomingValuation (p q e : ℕ) : ℕ :=
  (∑ d ∈ (p ^ e).divisors, d).factorization q

/-- The `q`-adic valuation of `∑ d ∈ t.divisors, d` decomposes as the sum of the incoming
valuations `incomingValuation p q (t.factorization p)` over the prime factors `p` of `t`. -/
lemma sigma_t_factorization_eq_sum (t q : ℕ) (ht : t ≠ 0) :
    (∑ d ∈ t.divisors, d).factorization q =
      ∑ p ∈ t.primeFactors, incomingValuation p q (t.factorization p) := by
  rw [Nat.sum_divisors ht]
  rw [Nat.factorization_prod_apply (p := q) (S := t.primeFactors)
    (g := fun p => ∑ k ∈ .range (t.factorization p + 1), p ^ k)]
  · exact Finset.sum_congr rfl (fun p hp => by
      rw [incomingValuation, Nat.sum_divisors_prime_pow (p := p) (k := t.factorization p)
        (f := fun x => x) (Nat.prime_of_mem_primeFactors hp)])
  · intro p hp
    exact Nat.ne_of_gt (Finset.sum_pos' (s := .range (t.factorization p + 1))
      (f := fun k => p ^ k) (fun k _ => Nat.zero_le (p ^ k))
      ⟨0, by simp, Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos⟩)

/-- Under the conservation equation `σt + A + B + C = t` in `q`-adic valuation, the bound
`A + B + C ≤ 2` is equivalent to the receiver deficit bound `t - 2 ≤ σt`. -/
lemma val_bound_iff_receiver_deficit {σt t A B C q : ℕ}
    (hcons : σt.factorization q + A.factorization q + B.factorization q + C.factorization q = t.factorization q) :
    (A.factorization q + B.factorization q + C.factorization q ≤ 2) ↔
      (t.factorization q - 2 ≤ σt.factorization q) := by
  omega

/-- Under the conservation equation with the divisor sum on the left-hand side, the bound
`A + B + C ≤ 2` is equivalent to the receiver deficit being covered by the incoming-valuation
sum `∑ p ∈ t.primeFactors, incomingValuation p q (t.factorization p)`. -/
lemma val_bound_iff_receiver_deficit_sum {t A B C q : ℕ} (ht : t ≠ 0)
    (hcons : (∑ d ∈ t.divisors, d).factorization q + A.factorization q + B.factorization q + C.factorization q = t.factorization q) :
    (A.factorization q + B.factorization q + C.factorization q ≤ 2) ↔
      t.factorization q - 2 ≤ ∑ p ∈ t.primeFactors, incomingValuation p q (t.factorization p) := by
  rw [sigma_t_factorization_eq_sum t q ht] at hcons
  omega

/-- A generic valuation-bound interface: for every prime `q` dividing `t` outside the exclusion
set `excl`, the sum of the `q`-adic valuations of `A`, `B`, `C` is at most `k`. -/
def valuationBound (t A B C : ℕ) (excl : Finset ℕ) (k : ℕ) : Prop :=
  ∀ q : ℕ, q ∈ t.primeFactors → q ∉ excl →
    A.factorization q + B.factorization q + C.factorization q ≤ k

/-- A generic receiver-deficit interface: for every prime `q` dividing `t` outside the
exclusion set `excl`, the deficit `t.factorization q - (∑ d ∈ t.divisors, d).factorization q`
is at most `k`. -/
def receiverDeficitBound (t : ℕ) (excl : Finset ℕ) (k : ℕ) : Prop :=
  ∀ q : ℕ, q ∈ t.primeFactors → q ∉ excl →
    t.factorization q - (∑ d ∈ t.divisors, d).factorization q ≤ k

end GoldbachCircleToolkit.ValuationNetworkKit
