import GoldbachCircleToolkit.PrimitiveCharacterOrthogonalityKit

namespace GoldbachCircleToolkit.Examples

open Finset PrimitiveCharacterOrthogonality

/-- At modulus 5, the signed primitive-character sum for `(n,m) = (1,2)` equals `K_5(3)`;
and for `N = 6`, the divisor-kernel sum over divisors `q ≥ 3` at `t = 6` is `1`. -/
theorem primitiveCharacterOrthogonalityDemo :
    charOrth 5 1 2 = (KqR 5 3 : ℂ) ∧
      (∑ q ∈ (6 : ℕ).divisors.filter (fun q => 3 ≤ q), KqR q 6) = 1 := by
  constructor
  · exact charOrth_eq_Kq 5 1 2 (by decide) (by decide)
  · rw [sum_Kq_ge3 6 6 (by decide) (by norm_num)]
    have hφ : Nat.totient 6 = 2 := by decide
    norm_num [hφ]

end GoldbachCircleToolkit.Examples
