import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Ring

namespace GoldbachCircleToolkit.QuadraticShift

open QuadraticAlgebra

/-- A difference of two shifted norms is affine in the common input. -/
theorem norm_shift_difference {R : Type*} [CommRing R] {a b : R}
    (p x y : QuadraticAlgebra R a b) :
    norm (p - x) - norm (p - y) =
      trace (p * star (y - x)) + (norm x - norm y) := by
  simp only [norm_def, trace_def, re_sub, im_sub, re_mul, im_mul, re_star, im_star]
  ring

/-- Equal-norm shifts cancel the constant term in the norm difference. -/
theorem norm_sub_sub_norm_sub {R : Type*} [CommRing R] {a b : R}
    (p x y : QuadraticAlgebra R a b) (h : norm x = norm y) :
    norm (p - x) - norm (p - y) = trace (p * star (y - x)) := by
  rw [norm_shift_difference, h, sub_self, add_zero]

end GoldbachCircleToolkit.QuadraticShift

