import GoldbachCircleToolkit.QuadraticDeterminantCoordinatesKit

open GoldbachCircleToolkit.QuadraticDeterminantCoordinates

theorem quadraticDeterminantCoordinatesDemo (D t d : ℤ) :
    (1-D : ℤ) ∣ t+d ↔
      ∃ a b : ℤ, a-D*b=t ∧ b-a=d := by
  simpa [normForm, projection, determinant, correction] using
    lattice_iff D 1 1 0 1 t d (by ring)

#print axioms GoldbachCircleToolkit.QuadraticDeterminantCoordinates.norm_projection
#print axioms GoldbachCircleToolkit.QuadraticDeterminantCoordinates.lattice_iff
#print axioms quadraticDeterminantCoordinatesDemo
