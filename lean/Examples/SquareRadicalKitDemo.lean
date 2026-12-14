import GoldbachCircleToolkit.SquareRadicalKit

/-!
End-to-end demo for `SquareRadicalKit`: the radical upper bound for the square `36` and the unit
`3`-adic valuation of the radical of `90`.

Note on the `SigmaKit` reconnection: `GoldbachCircleToolkit.SigmaKit.radical n` and the inline
expression `n.primeFactors.prod id` used by this kit are definitionally equal (`rfl`), so the
bound `radical_sq_le_of_isSquare` applies verbatim to `SigmaKit.radical`; this demo does not
import `SigmaKit`, matching the kit's single-dependency `imports: ["Mathlib"]`.
-/

namespace GoldbachCircleToolkitExamples.SquareRadical

open GoldbachCircleToolkit.SquareRadicalKit

/-- `rad(36) = 2 * 3 = 6`, so `rad(36)^2 = 36 ≤ 36`. -/
theorem demo_rad_sq : ((36 : ℕ).primeFactors.prod id) ^ 2 ≤ 36 :=
  radical_sq_le_of_isSquare (by norm_num) ⟨6, by norm_num⟩

/-- `rad(90) = 2 * 3 * 5`, so the `3`-adic valuation of `rad(90)` is `1`. -/
theorem demo_rad_fac : ((90 : ℕ).primeFactors.prod id).factorization 3 = 1 := by
  refine radical_factorization_eq_one_of_mem (by norm_num : Nat.Prime 3) ?_
  rw [Nat.mem_primeFactors]
  exact ⟨by norm_num, by norm_num, by norm_num⟩

end GoldbachCircleToolkitExamples.SquareRadical
