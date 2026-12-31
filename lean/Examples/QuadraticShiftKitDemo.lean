import Mathlib.Data.ZMod.Basic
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

/-- Equal-norm shifts also give a trace test in a finite residue ring. -/
theorem residue_trace_test (m : ℕ) (p x y : QuadraticAlgebra (ZMod m) 26 0)
    (h : norm x = norm y) :
    norm (p - x) = norm (p - y) ↔ trace (p * star (y - x)) = 0 := by
  rw [← norm_sub_sub_norm_sub p x y h, sub_eq_zero]

end GoldbachCircleToolkit.QuadraticShiftDemo
