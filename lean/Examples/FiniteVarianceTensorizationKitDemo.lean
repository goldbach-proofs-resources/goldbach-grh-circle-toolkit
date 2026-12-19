import GoldbachCircleToolkit.FiniteVarianceTensorizationKit

namespace GoldbachCircleToolkit.FiniteVariance

/-- A weighted table with zero row and column means attains the factor two. -/
theorem pureInteractionDemo {ι κ : Type*} (P : Weights ι) (Q : Weights κ) (f : ι → κ → ℝ)
    (hr : ∀ i, mean Q (f i) = 0) (hc : ∀ j, mean P (fun i => f i j) = 0) :
    withinSum P Q f = 2 * totalVar P Q f := by
  have hz : joint P Q f = 0 := by
    unfold joint; simp only [hr]; simp [mean]
  rw [variance_split, two_mul]
  simp only [interaction, totalVar, hr, hc, hz, sub_zero, add_zero]

end GoldbachCircleToolkit.FiniteVariance
