import GoldbachCircleToolkit.NatFactorPartKit

/-!
End-to-end demo for `NatFactorPartKit`: the `p`-part and `{p, q}`-part factorizations of `60`
(`60 = 2² · 3 · 5`), the ordered-basis monomial comparison, and the four small
parity / arithmetic lemmas specialised at small odd naturals.

Note on the relation to `GoldbachCircleToolkit.SigmaKit`: `SigmaKit.factorization_mul_apply`
and `SigmaKit.factorization_pow_apply` state the additivity / multiplicativity of the
factorization *assignment*, whereas this kit states the coprime-remainder facts that accompany
`valuation_mul` (extracting the `p`-part and the `{p, q}`-part).  The two kits do not import
each other and share no symbols.
-/

namespace GoldbachCircleToolkitExamples.NatFactorPart

open GoldbachCircleToolkit.NatFactorPartKit

/-- `60 = 2² · 3 · 5` has `v₂(60) = 2`, so after dividing out the full `2`-part the remainder
is coprime to `2`. -/
theorem demo_coprime_div_pow : Nat.Coprime (60 / 2 ^ (60 : ℕ).factorization 2) 2 :=
  coprime_div_pow_factorization (by norm_num : (2 : ℕ).Prime) (by norm_num : (60 : ℕ) ≠ 0)

/-- The `{2, 3}`-part decomposition of `60`: the cofactor `60 / (2^v₂(60) · 3^v₃(60))` times
that part is `60`, and the cofactor is coprime to both `2` and `3`. -/
theorem demo_prime_factor_part_decomp :
    let ep := (60 : ℕ).factorization 2
    let eq := (60 : ℕ).factorization 3
    let mx := 60 / (2 ^ ep * 3 ^ eq)
    mx * (2 ^ ep * 3 ^ eq) = 60 ∧ Nat.Coprime mx 2 ∧ Nat.Coprime mx 3 :=
  prime_factor_part_decomp (by norm_num : (2 : ℕ).Prime) (by norm_num : (3 : ℕ).Prime)
    (by norm_num : (2 : ℕ) ≠ 3) (by norm_num : (60 : ℕ) ≠ 0)

/-- `2¹ · 3² · 5¹ ≤ 2² · 3³ · 5¹` from the ordered-basis monomial comparison with base
`1 ≤ 2 ≤ 3 ≤ 5`. -/
theorem demo_monomial_compare : 2 ^ 1 * 3 ^ 2 * 5 ^ 1 ≤ 2 ^ 2 * 3 ^ 3 * 5 ^ 1 :=
  monomial_compare (by norm_num : 1 ≤ 2) (by norm_num : (2 : ℕ) ≤ 3) (by norm_num : (3 : ℕ) ≤ 5)
    (by norm_num : 1 ≤ 1) (by norm_num : 2 + 1 ≤ 3 + 1)
    (by norm_num : 1 + 2 + 1 ≤ 2 + 3 + 1)

/-- An odd prime is at least `3`; concretely `3 ≤ 7`. -/
theorem demo_odd_prime_ge_three : 3 ≤ 7 :=
  odd_prime_ge_three (by norm_num : (7 : ℕ).Prime) (by decide : Odd 7)

/-- For odd naturals `3 < 7` forces `3 + 2 ≤ 7`. -/
theorem demo_odd_lt_add_two : 3 + 2 ≤ 7 :=
  odd_lt_add_two (by decide : Odd 3) (by decide : Odd 7) (by norm_num : 3 < 7)

/-- `3² + 3 + 1 < 5²` since `3 + 2 ≤ 5`. -/
theorem demo_sq_add_self_add_one_lt_sq : 3 ^ 2 + 3 + 1 < 5 ^ 2 :=
  sq_add_self_add_one_lt_sq (by norm_num : 3 ≤ 3) (by norm_num : 3 + 2 ≤ 5)

/-- An odd natural with `3 ≤ a` and `¬ 5 ≤ a` is `3`. -/
theorem demo_odd_eq_three : 3 = 3 :=
  odd_eq_three (by decide : Odd 3) (by norm_num : 3 ≤ 3) (by omega : ¬ 5 ≤ 3)

end GoldbachCircleToolkitExamples.NatFactorPart
