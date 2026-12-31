import GoldbachCircleToolkit.PowersetWeightProjectionKit

open Finset GoldbachCircleToolkit.PowersetWeightProjection

namespace GoldbachCircleToolkitExamples.PowersetWeightProjection

/-- Deleting one fair coordinate incurs a factor of two in the upper bound. -/
theorem deleteFairCoordinate (P : Finset ℕ → ℝ) (hP : ∀ A, 0 ≤ P A) :
    (1 / 2 : ℝ) * weightSum ({0, 1} \ {0} : Finset ℕ) (fun _ => 1 / 2) P ≤
      weightSum ({0, 1} : Finset ℕ) (fun _ => 1 / 2) P := by
  have h := deleted_mass_mul_weightSum_le ({0, 1} : Finset ℕ) {0}
    (by decide) (g := fun _ => 1 / 2) (by intros; norm_num) (by intros; norm_num)
    (P := P) (fun A _ => hP A)
  convert h using 1; norm_num

end GoldbachCircleToolkitExamples.PowersetWeightProjection
