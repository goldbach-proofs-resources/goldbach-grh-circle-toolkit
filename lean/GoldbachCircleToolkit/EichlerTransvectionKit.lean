/-
Copyright (c) 2026 JHFYZ. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Eichler transvections for quadratic forms over commutative rings.
The polar form is used without dividing by two.
-/
import Mathlib

namespace GoldbachCircleToolkit.Eichler
open QuadraticMap
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The linear formula before imposing isotropy or orthogonality. -/
def transvection (q : QuadraticForm R M) (u v : M) : M →ₗ[R] M :=
  LinearMap.id + (q.polarBilin u).smulRight v +
    (-(q.polarBilin v + q v • q.polarBilin u)).smulRight u

theorem transvection_apply (q : QuadraticForm R M) (u v x : M) :
    transvection q u v x = x + polar q u x • v + (-(polar q v x + q v * polar q u x)) • u :=
  rfl

/-- For an isotropic axis and a perpendicular parameter, the formula
preserves the quadratic form, even when the polar form is degenerate. -/
theorem preserves (q : QuadraticForm R M) {u v : M} (hu : q u = 0)
    (hv : polar q u v = 0) (x : M) : q (transvection q u v x) = q x := by
  have h := (polar_comm q v u).trans hv
  rw [transvection_apply, QuadraticMap.map_add q, QuadraticMap.map_add q x]
  simp only [q.map_smul, hu, q.polar_add_left, q.polar_smul_left, q.polar_smul_right,
    smul_eq_mul, h, polar_comm q x u, polar_comm q x v]
  ring

/-- Adding perpendicular parameters composes their transvections. -/
theorem compose (q : QuadraticForm R M) {u v w : M} (hu : q u = 0)
    (hv : polar q u v = 0) (hw : polar q u w = 0) (x : M) :
    transvection q u w (transvection q u v x) = transvection q u (v+w) x := by
  have he : polar q u (transvection q u v x) = polar q u x := by
    rw [transvection_apply]
    simp only [q.polar_add_right, q.polar_smul_right, q.polar_self, hv, hu, smul_zero, add_zero]
  have hw' : polar q w (transvection q u v x) =
      polar q w x + polar q u x * polar q v w := by
    rw [transvection_apply]
    simp only [q.polar_add_right, q.polar_smul_right, polar_comm q w u,
      polar_comm q w v, hw, add_zero, smul_eq_mul, mul_zero]
  rw [transvection_apply q u w, he, hw', transvection_apply, transvection_apply,
    q.polar_add_left, QuadraticMap.map_add q]
  module

/-- The inverse uses the negated parameter. -/
def isometry (q : QuadraticForm R M) {u v : M} (hu : q u = 0)
    (hv : polar q u v = 0) : q.IsometryEquiv q where
  toLinearEquiv :=
    { toLinearMap := transvection q u v
      invFun := transvection q u (-v)
      left_inv := by
        intro x
        change transvection q u (-v) (transvection q u v x) = x
        rw [compose q (w := -v) hu hv (by rw [q.polar_neg_right, hv, neg_zero]), add_neg_cancel]
        simp [transvection_apply]
      right_inv := by
        intro x
        change transvection q u v (transvection q u (-v) x) = x
        rw [compose q (v := -v) hu (by rw [q.polar_neg_right, hv, neg_zero]) hv, neg_add_cancel]
        simp [transvection_apply] }
  map_app' := preserves q hu hv

/-- Changing a parameter by a multiple of the isotropic axis has no effect. -/
theorem add_axis (q : QuadraticForm R M) {u v : M} (hu : q u = 0)
    (hv : polar q u v = 0) (a : R) : transvection q u (v + a • u) = transvection q u v := by
  have hz : polar q u (a • u) = 0 := by rw [q.polar_smul_right, q.polar_self, hu]; simp
  ext x
  rw [← compose q hu hv hz, transvection_apply, q.map_smul, hu, q.polar_smul_left]
  simp only [smul_eq_mul]
  module

end GoldbachCircleToolkit.Eichler
