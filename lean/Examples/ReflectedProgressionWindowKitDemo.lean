import GoldbachCircleToolkit.ReflectedProgressionWindowKit

open Finset

namespace GoldbachCircleToolkit.Examples.ReflectedProgressionWindowDemo

open GoldbachCircleToolkit.ReflectedProgressionWindow

/-- The right end of the row interval extends past the reflection point.
The positive endpoint window still gives an exact progression with modulus 12. -/
theorem clipped_reflection (f w : ℕ → ℂ) :
    ∑ r ∈ rows 100 3 4 1 10 92 2 40, f (100 - 3 * r) * w r =
      ∑ n ∈ progression 12 97 10 92, f n * w ((100 - n) / 3) := by
  simpa only [lower, upper, show max 10 (100 - 3 * 40) = 10 by decide,
    show min 92 (100 - 3 * 2) = 92 by decide, show max 10 92 = 92 by decide] using
    sum_rows_eq 100 3 4 1 10 92 2 40 (by decide) (by decide) (fun r n => f n * w r)

/-- An interval mean estimate now also controls the ramp `r ↦ r` on the
reflected rows. The endpoint contributes 39 and the variation contributes 37. -/
theorem ramp_weight (f : ℕ → ℂ) (μ : ℂ) (E : ℝ) (hE : 0 ≤ E)
    (herr : ∀ l u : ℕ, 10 ≤ l → l ≤ u → u ≤ 92 →
      ‖(∑ n ∈ progression 12 97 l u, f n) - ((((u - l : ℕ) : ℝ) / 12 : ℝ) : ℂ) * μ‖ ≤ E) :
    ‖∑ r ∈ rows 100 3 4 1 10 92 2 40, (f (100 - 3 * r) - μ) * (r : ℂ)‖ ≤ (E + ‖μ‖) * 76 := by
  have h := norm_weighted_rows_sub_mean_le 100 3 4 1 10 92 2 40 (by decide) (by decide) (by decide)
    f (fun r => (r : ℂ)) μ E hE herr
  have hv : variation (fun r => (r : ℂ)) 2 40 = 76 := by
    rw [variation, ite_eq_left (by decide : 2 < (40 : ℕ))]
    simp only [Nat.reduceSub, Nat.cast_succ, add_sub_cancel_left, norm_one, sum_const, nsmul_eq_mul, Nat.card_Ico]
    norm_num
  simpa only [hv] using h

end GoldbachCircleToolkit.Examples.ReflectedProgressionWindowDemo
