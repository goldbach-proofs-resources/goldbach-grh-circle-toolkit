import Mathlib.Algebra.QuadraticAlgebra.Basic
import GoldbachCircleToolkit.QuadraticDeterminantCoordinatesKit

open GoldbachCircleToolkit.QuadraticDeterminantCoordinates

/-- Recover the coordinate norm identity from the Mathlib quadratic norm. -/
example {R : Type*} [CommRing R] (D x y a b : R) :
    normForm D (projection D x y a b) (determinant x y a b) =
      normForm D x y * normForm D a b := by
  let z : QuadraticAlgebra R D 0 := ⟨x, y⟩
  let w : QuadraticAlgebra R D 0 := ⟨a, b⟩
  have h := (QuadraticAlgebra.norm.map_mul (star z) w).trans
    (congrArg (· * w.norm) (QuadraticAlgebra.norm_star z))
  simp [QuadraticAlgebra.norm_def, z, w, normForm, projection, determinant] at h ⊢
  convert h using 1
  ring

theorem quadraticDeterminantCoordinatesDemo (D t d : ℤ) :
    (1-D : ℤ) ∣ t+d ↔
      ∃ a b : ℤ, a-D*b=t ∧ b-a=d := by
  simpa [normForm, projection, determinant, correction] using
    lattice_iff D 1 1 0 1 t d (by ring)

#print axioms GoldbachCircleToolkit.QuadraticDeterminantCoordinates.lattice_iff
#print axioms quadraticDeterminantCoordinatesDemo
