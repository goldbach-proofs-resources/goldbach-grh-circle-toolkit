import GoldbachCircleToolkit.QuadraticShiftKit

open QuadraticAlgebra GoldbachCircleToolkit.QuadraticShift

namespace GoldbachCircleToolkit.QuadraticShiftDemo

abbrev Golden := QuadraticAlgebra ℤ 1 1

def phi : Golden := ⟨0, 1⟩

/-- Opposite shifts by the golden unit have the same norm. -/
theorem opposite_phi_shift (p : Golden) :
    norm (p - phi) - norm (p + phi) = trace (p * star (-phi - phi)) := by
  simpa only [sub_neg_eq_add] using
    norm_sub_sub_norm_sub p phi (-phi) (by decide)

end GoldbachCircleToolkit.QuadraticShiftDemo
