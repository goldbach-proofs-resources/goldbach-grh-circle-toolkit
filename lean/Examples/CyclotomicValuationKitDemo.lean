import Mathlib
import GoldbachCircleToolkit.CyclotomicValuationKit

/-!
End-to-end demo for `CyclotomicValuationKit`: the four-case formula for `v₇(σ(2^e))`
with `d = orderOf (2 : ZMod 7) = 3`.

For `e = 5` the order divides `e + 1 = 6`, so the main theorem applies and gives
`v₇(σ(2^5)) = v₇(2^3 - 1) + v₇(2) = 1`; for `e = 4` the order does not divide
`e + 1 = 5`, so the third case gives `v₇(σ(2^4)) = 0`.
-/

namespace GoldbachCircleToolkitExamples.CyclotomicValuation

open GoldbachCircleToolkit.CyclotomicValuationKit

/-- The multiplicative order used below: `orderOf (2 : ZMod 7) = 3`, since
`2^3 = 8 ≡ 1 (mod 7)` and `2 ≢ 1 (mod 7)`. -/
theorem orderOf_two_zmod_seven : orderOf (2 : ZMod 7) = 3 :=
  orderOf_eq_prime (x := (2 : ZMod 7)) (p := 3) (by decide) (by decide)

/-- The main theorem (`2 ≤ d` and `d ∣ e + 1`) at `p = 2`, `q = 7`, `e = 5`:
`v₇(σ(2^5)) = v₇(2^3 - 1) + v₇((5 + 1)/3)`. -/
theorem cyclotomicValuationDemo :
    padicValNat 7 (GoldbachCircleToolkit.SigmaKit.sumDivisors (2 ^ 5)) =
      padicValNat 7 (2 ^ 3 - 1) + padicValNat 7 ((5 + 1) / 3) :=
  padicValNat_sumDivisors_eq_of_dvd (q := 7) (p := 2) (e := 5) (d := 3)
    (by decide : Nat.Prime 7) (by decide : Odd 7) (by decide : Nat.Prime 2)
    (by decide : Nat.Coprime 2 7) orderOf_two_zmod_seven (by decide : 2 ≤ 3)
    (by decide : 3 ∣ 6)

/-- Numeric consequence of the demo: `σ(2^5) = 63 = 7 · 9`, hence `v₇(σ(2^5)) = 1`. -/
theorem v7_sigma_two_pow5 :
    padicValNat 7 (GoldbachCircleToolkit.SigmaKit.sumDivisors (2 ^ 5)) = 1 := by
  rw [cyclotomicValuationDemo]
  have h7 : padicValNat 7 (2 ^ 3 - 1) = 1 := by
    have hnum : (2 : ℕ) ^ 3 - 1 = 7 := by norm_num
    rw [hnum, Nat.padicValNat_def]
    exact Nat.multiplicity_self (by norm_num)
  have h2 : padicValNat 7 ((5 + 1) / 3) = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ (7 : ℕ) ∣ (5 + 1) / 3)
  rw [h7, h2]

/-- The `2 ≤ d` and `d ∤ e + 1` case at `p = 2`, `q = 7`, `e = 4`:
`σ(2^4) = 31`, so `v₇(σ(2^4)) = 0`. -/
theorem v7_sigma_two_pow4 :
    padicValNat 7 (GoldbachCircleToolkit.SigmaKit.sumDivisors (2 ^ 4)) = 0 :=
  padicValNat_sumDivisors_eq_zero_of_not_dvd (q := 7) (p := 2) (e := 4) (d := 3)
    (by decide : Nat.Prime 2) orderOf_two_zmod_seven (by decide : 2 ≤ 3)
    (by decide : ¬ 3 ∣ 5)

end GoldbachCircleToolkitExamples.CyclotomicValuation
