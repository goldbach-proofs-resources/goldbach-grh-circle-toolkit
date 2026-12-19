import GoldbachCircleToolkit.ModularImageKit

/-!
An example with a cross term and a specialization to a product of roots.
-/

namespace GoldbachCircleToolkit.ModularImageDemo

open Finset ModularImage

open Polynomial

theorem cross_term {R : Bool → ℤ[X]} (nz : ∀ i,R i ≠ 0) :
    ∃ F : ℤ[X],F ≠ 0 ∧ ∀ (n : ℕ) (x : Bool → ℤ),
      (∀ i,(n:ℤ) ∣ (R i).eval (x i)) → (n:ℤ) ∣ F.eval (x true*x false+x true) := by
  obtain ⟨F,hF,on⟩ := eliminate nz (MvPolynomial.X true*MvPolynomial.X false+MvPolynomial.X true)
  refine ⟨F,hF,fun n x hx => ?_⟩
  simpa only [map_add,map_mul,MvPolynomial.eval_X] using on n x hx

theorem product_of_roots {A : Type} [CommRing A] {x y : A} {R S : ℤ[X]}
    (r : R ≠ 0) (s : S ≠ 0) (u : aeval x R=0) (v : aeval y S=0) :
    ∃ F : ℤ[X],F ≠ 0 ∧ aeval (x*y) F=0 :=
  annihilator (scalable_mul (root_scalable r u) (root_scalable s v))

end GoldbachCircleToolkit.ModularImageDemo
