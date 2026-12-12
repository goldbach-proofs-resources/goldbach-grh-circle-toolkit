import GoldbachCircleToolkit.CyclotomicFactorKit

/-!
End-to-end demo for `CyclotomicFactorKit`: the small-`d` cyclotomic values, the divisor
product `X ^ n - 1 = ∏_{d ∣ n} Φ_d`, and the two order / congruence conclusions specialised
at `d = 3`, `p = 13`, `q = 61`.

Note on the `d = 3` reconnection to `GoldbachCircleToolkit.SigmaCycleKit`: the kit's
`cyclotomic_factor_order_eq` with `d := 3` and `cyclotomic_factor_mod_one` with `d := 3` are
the general forms of `SigmaCycleKit.phi3_factor_order_eq_three` and
`SigmaCycleKit.edge_target_mod_three` respectively, once `SigmaCycleKit.phi3 p = p² + p + 1`
is rewritten through `cyclotomicNat_three`.  That bridging example is documented here as
prose only (this demo imports no `SigmaCycleKit` module, matching the kit's
single-dependency `imports: ["Mathlib"]`).
-/

namespace GoldbachCircleToolkitExamples.CyclotomicFactor

open GoldbachCircleToolkit.CyclotomicFactorKit

/-- `Φ₃(13) = 13² + 13 + 1 = 183 = 3 · 61`. -/
theorem demo_three : cyclotomicNat 3 13 = 3 * 61 := by
  rw [cyclotomicNat_three]
  norm_num

/-- The divisor product at `n = 6`, `a = 2`: `∏_{d ∣ 6} Φ_d(2) = 2⁶ − 1`. -/
theorem demo_prod : (∏ d ∈ (6 : ℕ).divisors, cyclotomicNat d 2) = 2 ^ 6 - 1 :=
  prod_cyclotomicNat_eq_pow_sub_one (n := 6) (a := 2) (by norm_num : 0 < 6)
    (by norm_num : 1 ≤ 2)

/-- The prime divisor `61` of `Φ₃(13)` (with `61 ∤ 3`) makes `13` a primitive cube root of
unity modulo `61`: `orderOf (13 : ZMod 61) = 3`. -/
theorem demo_order : orderOf (13 : ZMod 61) = 3 := by
  have hq : (61 : ℕ).Prime := by norm_num
  have h : 61 ∣ cyclotomicNat 3 13 := by
    rw [cyclotomicNat_three]
    norm_num
  exact cyclotomic_factor_order_eq (by norm_num : 0 < 3) hq (by norm_num : ¬ 61 ∣ 3) h

/-- Consequently the prime divisor `61` of `Φ₃(13)` is `≡ 1 (mod 3)`. -/
theorem demo_mod_one : 61 % 3 = 1 := by
  have hq : (61 : ℕ).Prime := by norm_num
  have h : 61 ∣ cyclotomicNat 3 13 := by
    rw [cyclotomicNat_three]
    norm_num
  exact cyclotomic_factor_mod_one (by norm_num : 1 < 3) hq (by norm_num : ¬ 61 ∣ 3) h

end GoldbachCircleToolkitExamples.CyclotomicFactor
