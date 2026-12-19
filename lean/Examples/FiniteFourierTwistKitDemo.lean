import GoldbachCircleToolkit.FiniteFourierTwistKit

/-! When `z ^ N = 1`, the twist difference can be computed from prefixes alone. -/

namespace GoldbachCircleToolkit.FiniteFourierTwistKit.Examples

theorem finiteFourierTwistDemo {R : Type*} [CommRing R] (a : ℕ → R) (N : ℕ) (u z : R)
    (hz : z ^ N = 1) :
    F a N (u * z) - F a N u =
      (1 - z) * ∑ k ∈ Finset.range N, z ^ k * F a (k + 1) u := by
  rw [F_mul, hz, one_mul, add_sub_cancel_left]

end GoldbachCircleToolkit.FiniteFourierTwistKit.Examples
