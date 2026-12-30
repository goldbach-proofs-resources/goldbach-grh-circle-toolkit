import Mathlib.Tactic.Ring

namespace GoldbachCircleToolkit.QuadraticDeterminantCoordinates

def normForm {R : Type*} [CommRing R] (D x y : R) : R := x*x-D*y*y
def projection {R : Type*} [CommRing R] (D x y a b : R) : R := x*a-D*y*b
def determinant {R : Type*} [CommRing R] (x y a b : R) : R := x*b-y*a
def correction {R : Type*} [CommRing R] (D x y u v : R) : R := x*v+D*y*u

theorem norm_projection {R : Type*} [CommRing R] (D x y a b : R) :
    normForm D (projection D x y a b) (determinant x y a b) =
      normForm D x y * normForm D a b := by
  unfold normForm projection determinant
  ring

theorem lattice_iff {R : Type*} [CommRing R] (D x y u v t d : R) (e : u*x+v*y=1) :
    normForm D x y ∣ t+correction D x y u v*d ↔ ∃ a b, projection D x y a b=t ∧ determinant x y a b=d := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k*x-v*d,k*y+u*d,?_,?_⟩
    · calc
        _ = normForm D x y*k-correction D x y u v*d := by unfold projection normForm correction; ring
        _ = t := by rw [← h]; ring
    · calc
        _ = (u*x+v*y)*d := by unfold determinant; ring
        _ = d := by rw [e,one_mul]
  · rintro ⟨a,b,rfl,rfl⟩
    refine ⟨u*a+v*b,?_⟩
    calc
      _ = normForm D x y*(u*a+v*b)+(1-(u*x+v*y))*projection D x y a b := by unfold normForm projection correction determinant; ring
      _ = _ := by rw [e]; ring

end GoldbachCircleToolkit.QuadraticDeterminantCoordinates
