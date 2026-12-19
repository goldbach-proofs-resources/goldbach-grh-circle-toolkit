import GoldbachCircleToolkit.CubicPairSumFiberKit

/-!
# Demo for `CubicPairSumFiberKit`

Calls the fibre bound on the pure cubic `X ^ 3` at `ε = 1 / 2`.
-/

namespace GoldbachCircleToolkit.CubicPairSumFiberDemo

open GoldbachCircleToolkit.CubicPairSumFiber

/-- The two-variable additive fibre of `X ^ 3` inside `[1, M] ^ 2` has at most
`K * M ^ (1 / 2)` elements. -/
theorem cubic_pair_sum_fiber_demo :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℕ), 2 ≤ M → ∀ W : ℤ,
      (((Finset.univ : Finset (↥(Finset.Icc 1 M) × ↥(Finset.Icc 1 M)))).filter
        (fun p => (Polynomial.X ^ 3 : Polynomial ℤ).eval ((p.1 : ℕ) : ℤ)
                    + (Polynomial.X ^ 3 : Polynomial ℤ).eval ((p.2 : ℕ) : ℤ) = W)).card
      ≤ K * (M : ℝ) ^ (1 / 2 : ℝ) :=
  cubic_pair_sum_fiber_le (Polynomial.X ^ 3) (by simp) (1 / 2) (by norm_num)

end GoldbachCircleToolkit.CubicPairSumFiberDemo