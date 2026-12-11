import GoldbachCircleToolkit.DIPhiKernelBoundsKit

/-!
# Worked example for `DIPhiKernelBoundsKit`

Concrete restatements of the two estimates obtained by treating the printed
(5.6) and (5.7) trivially, as Deshouillers--Iwaniec do on p. 260.  The module
does not prove (5.6) or (5.7), does not touch the contour integral of the
modified Bessel function of imaginary order, and does not touch the hybrid
large sieve.
-/

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.DIPhiKernelBounds

/-- The (5.6) estimate, restated as a standalone statement in this example file. -/
theorem norm_phiKernel56_leDemo {K : ℝ} (hK : 0 < K) (x : ℝ) :
    ‖phiKernel56 K x‖ ≤ Real.pi / 4 :=
  norm_phiKernel56_le hK x

/-- The (5.7) estimate, restated as a standalone statement in this example file. -/
theorem norm_phiKernel57_leDemo {K : ℝ} (hK : 0 < K) (x : ℝ) :
    ‖phiKernel57 K x‖ ≤ Real.pi * K ^ 2 + Real.pi / 4 :=
  norm_phiKernel57_le hK x

/-- The printed `≪ K²` form of the (5.7) estimate, for `1 ≤ K`. -/
theorem norm_phiKernel57_le_of_one_leDemo {K : ℝ} (hK : 1 ≤ K) (x : ℝ) :
    ‖phiKernel57 K x‖ ≤ (5 * Real.pi / 4) * K ^ 2 :=
  norm_phiKernel57_le_of_one_le hK x

end GoldbachCircleToolkitExamples
