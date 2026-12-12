import GoldbachCircleToolkit.ValuationNetworkKit

/-!
End-to-end demo for `ValuationNetworkKit`: the incoming-valuation definition on small prime
powers, the `t = 6` valuation-sum identity, the two receiver-deficit equivalences (abstract,
forward direction), and a toy instance of the `valuationBound` reduction interface.

The connection to the platform-level three-distinguished-prime reduction is documented as
prose only: this demo imports no platform module, matching the kit's single-dependency
`imports: ["Mathlib"]`.
-/

namespace GoldbachCircleToolkitExamples.ValuationNetworkKit

open GoldbachCircleToolkit.ValuationNetworkKit

/-- `σ(2²) = 1 + 2 + 4 = 7`, so `incomingValuation 2 7 2 = v₇(7) = 1`. -/
theorem demo_incomingValuation_seven : incomingValuation 2 7 2 = 1 := by
  rw [incomingValuation]
  rw [Nat.sum_divisors_prime_pow (p := 2) (k := 2) (f := fun x => x) (by norm_num : (2 : ℕ).Prime)]
  norm_num

/-- `σ(2²) = 7` is not divisible by `3`, so `incomingValuation 2 3 2 = v₃(7) = 0`. -/
theorem demo_incomingValuation_three : incomingValuation 2 3 2 = 0 := by
  rw [incomingValuation]
  rw [Nat.sum_divisors_prime_pow (p := 2) (k := 2) (f := fun x => x) (by norm_num : (2 : ℕ).Prime)]
  norm_num

/-- For `t = 6` (`primeFactors {2, 3}`, `σ(6) = 12 = 2² · 3`), the valuation `v₃(σ(6)) = 1`
equals the incoming-valuation sum `incomingValuation 2 3 1 + incomingValuation 3 3 1 = 0 + 1`. -/
theorem demo_sum_factorization_three :
    (∑ d ∈ (6 : ℕ).divisors, d).factorization 3 =
      ∑ p ∈ (6 : ℕ).primeFactors, incomingValuation p 3 ((6 : ℕ).factorization p) :=
  sigma_t_factorization_eq_sum 6 3 (by norm_num)

/-- Abstract receiver-deficit equivalence (forward direction): a `q = 5` valuation bound on
`A + B + C` gives the deficit bound `t - 2 ≤ σt`. -/
theorem demo_val_bound_iff_receiver_deficit {σt t A B C : ℕ}
    (hcons : σt.factorization 5 + A.factorization 5 + B.factorization 5 + C.factorization 5 = t.factorization 5)
    (hb : A.factorization 5 + B.factorization 5 + C.factorization 5 ≤ 2) :
    t.factorization 5 - 2 ≤ σt.factorization 5 :=
  (val_bound_iff_receiver_deficit hcons).1 hb

/-- Abstract sum receiver-deficit equivalence (forward direction): under the divisor-sum
conservation equation, a `q = 3` valuation bound on `A + B + C` gives the incoming-valuation
sum bound. -/
theorem demo_val_bound_iff_receiver_deficit_sum {t A B C : ℕ} (ht : t ≠ 0)
    (hcons : (∑ d ∈ t.divisors, d).factorization 3 + A.factorization 3 + B.factorization 3 + C.factorization 3 = t.factorization 3)
    (hb : A.factorization 3 + B.factorization 3 + C.factorization 3 ≤ 2) :
    t.factorization 3 - 2 ≤ ∑ p ∈ t.primeFactors, incomingValuation p 3 (t.factorization p) :=
  (val_bound_iff_receiver_deficit_sum ht hcons).1 hb

/-- Reduction-interface toy instance: `t = 6`, `A = B = C = 1`, `excl = ∅`, `k = 2`; each of
`A`, `B`, `C` has `q`-adic valuation `0`. -/
theorem demo_valuationBound_toy : valuationBound 6 1 1 1 (∅ : Finset ℕ) 2 := by
  intro q hq hx
  norm_num

end GoldbachCircleToolkitExamples.ValuationNetworkKit
