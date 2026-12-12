import Mathlib
import GoldbachCircleToolkit.PadicThreeKit

/-!
End-to-end demo for `PadicThreeKit`: the `q ≡ 1 (mod 3)` case of the 3-adic valuation
formula, applied to the prime `q = 7` with exponent `e = 2`.
-/

namespace GoldbachCircleToolkitExamples.PadicThree

open GoldbachCircleToolkit.PadicThreeKit

/-- `v₃(σ(7²)) = v₃(2 + 1)` by the `q ≡ 1 (mod 3)` case. -/
theorem padicThreeDemo : padicValNat 3 (∑ d ∈ (7 ^ 2).divisors, d) = padicValNat 3 (2 + 1) :=
  padicValNat_three_sigma_mod_three_one (q := 7) (e := 2) (by decide : Nat.Prime 7)
    (by norm_num : 7 % 3 = 1)

end GoldbachCircleToolkitExamples.PadicThree
