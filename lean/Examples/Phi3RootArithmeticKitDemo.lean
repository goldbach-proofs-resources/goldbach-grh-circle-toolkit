import Mathlib
import GoldbachCircleToolkit.Phi3RootArithmeticKit

/-!
End-to-end numeric demo for `Phi3RootArithmeticKit`: the primitive (non-`3`) prime
divisor of `7 ^ 2 + 7 + 1 = 57`, the exclusion `19 ∤ 7 - 1`, the equal-or-inverse
relation between the two roots `3` and `9` of `X ^ 2 + X + 1` modulo `13`, the
`factorization`-agreement with `7 ^ 3 - 1`, the `9 ∤ 4 ^ 2 + 4 + 1` bound, the exact
`3`-adic valuation of `7 ^ 2 + 7 + 1`, and the `σ(3 ^ 2) ∣ σ(3 ^ 2)` exponent case.
Every example is closed by `norm_num`/`decide` on top of the kit lemmas.
-/

namespace GoldbachCircleToolkitExamples.Phi3RootArithmetic

open GoldbachCircleToolkit.Phi3RootArithmeticKit
open scoped BigOperators

/-- `7 ^ 2 + 7 + 1 = 57 = 3 · 19` has the primitive prime divisor `19`. -/
theorem demo_primitive_divisor : ∃ q, q.Prime ∧ q ∣ 7 ^ 2 + 7 + 1 ∧ q ≠ 3 :=
  exists_prime_dvd_phi3_ne_three (p := 7) (by decide : Nat.Prime 7) (by decide : 3 ≤ 7)

/-- `19 ∣ 7 ^ 2 + 7 + 1` and `19 ≠ 3`, hence `19 ∤ 7 - 1`. -/
theorem demo_sub_one : ¬ 19 ∣ 7 - 1 :=
  phi3_not_dvd_sub_one (p := 7) (q := 19) (by decide : Nat.Prime 19)
    (by norm_num : 19 ∣ 7 ^ 2 + 7 + 1) (by norm_num : 19 ≠ 3)

/-- The two roots `3` and `9` of `X ^ 2 + X + 1` modulo `13` are inverse: `3 · 9 = 27 ≡ 1`. -/
theorem demo_roots : (3 : ZMod 13) = (9 : ZMod 13) ∨ (3 : ZMod 13) * (9 : ZMod 13) = 1 :=
  phi3_root_pair_relation (a := 3) (b := 9) (q := 13) (by decide : Nat.Prime 13)
    (by norm_num : 13 ∣ 3 ^ 2 + 3 + 1) (by norm_num : 13 ∣ 9 ^ 2 + 9 + 1)

/-- `19 ∣ 7 ^ 2 + 7 + 1`, so the `19`-adic valuations of `7 ^ 2 + 7 + 1` and `7 ^ 3 - 1` agree. -/
theorem demo_cube : (7 ^ 2 + 7 + 1).factorization 19 = (7 ^ 3 - 1).factorization 19 :=
  phi3_factorization_eq_cube_sub_one (p := 7) (q := 19) (by decide : Nat.Prime 19)
    (by norm_num : 19 ≠ 3) (by norm_num : 19 ∣ 7 ^ 2 + 7 + 1)

/-- `9 ∤ 4 ^ 2 + 4 + 1 = 21`. -/
theorem demo_not_nine : ¬ 9 ∣ 4 ^ 2 + 4 + 1 :=
  not_nine_dvd_phi3 4

/-- `7 % 3 = 1`, so the `3`-adic valuation of `7 ^ 2 + 7 + 1` is exactly `1`. -/
theorem demo_three_val : (7 ^ 2 + 7 + 1).factorization 3 = 1 :=
  (phi3_factorization_three_eq_one_iff 7).mpr (by norm_num : 7 % 3 = 1)

/-- `σ(3 ^ 2) ∣ σ(3 ^ 2)` (the `k = 1` case, `2 * 1 % 6 = 2`). -/
theorem demo_sigma : (∑ d ∈ (3 ^ 2).divisors, d) ∣ (∑ d ∈ (3 ^ 2).divisors, d) := by
  have h : 2 * 1 % 6 = 2 := by norm_num
  exact (sigma_sq_dvd_sigma_pow_two_mul_iff (r := 3) (k := 1) (by decide : Nat.Prime 3)).mpr h

end GoldbachCircleToolkitExamples.Phi3RootArithmetic
