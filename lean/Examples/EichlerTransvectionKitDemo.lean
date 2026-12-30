/-
Copyright (c) 2026 JHFYZ. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Isometries between points with prescribed quadratic value and unit pairing.
-/
import GoldbachCircleToolkit.EichlerTransvectionKit

namespace GoldbachCircleToolkitExamples
open QuadraticMap GoldbachCircleToolkit.Eichler

/-- Any two points of equal quadratic value pairing to one with the same
isotropic vector lie in the same orbit under the isometries
fixing that vector. -/
theorem moveWithUnitPairing {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (q : QuadraticForm R M) {u x y : M} (hu : q u = 0)
    (hx : polar q u x = 1) (hy : polar q u y = 1) (h : q x = q y) :
    ∃ T : q.IsometryEquiv q, T u = u ∧ T x = y := by
  have hv : polar q u (y - x) = 0 := by rw [q.polar_sub_right, hx, hy, sub_self]
  refine ⟨isometry q hu hv, ?_, ?_⟩
  · change transvection q u (y - x) u = u
    simp [transvection_apply, q.polar_self, hu, polar_comm q (y - x) u, hv]
  · have hc : polar q (y - x) x + q (y - x) = 0 := by
      have he := QuadraticMap.map_add q (y - x) x
      rw [sub_add_cancel, h] at he
      linear_combination -he
    change transvection q u (y - x) x = y
    rw [transvection_apply, hx, one_smul, mul_one, hc, neg_zero, zero_smul]
    abel

end GoldbachCircleToolkitExamples
