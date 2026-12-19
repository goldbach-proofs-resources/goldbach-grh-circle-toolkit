import GoldbachCircleToolkit.CyclicDftMomentKit

open Finset ZMod

namespace GoldbachCircleToolkit

/-- Removing the constant coefficient gives an estimate in terms of the
input sum and the input energy alone. -/
theorem CyclicDftMomentKitDemo {m : ℕ} [NeZero m] (f : ZMod m → ℂ)
    {p : ℝ} (hp : 2 ≤ p) :
    ((m : ℝ) * (∑ x, ‖f x‖ ^ 2) - ‖∑ x, f x‖ ^ 2) ^ (p / 2) ≤
      (((m - 1 : ℕ) : ℝ) ^ (p / 2 - 1)) *
        ∑ k ∈ ({0} : Finset (ZMod m))ᶜ, ‖dft f k‖ ^ p := by
  simpa only [sum_singleton, dft_apply_zero, card_compl, card_singleton, ZMod.card]
    using CyclicDftMoment.complement_moment f {0} hp

end GoldbachCircleToolkit
