import GoldbachCircleToolkit.CriticalValueKit

/-!
Two specializations with a parameter and a rank test for a two-output system.
-/

namespace GoldbachCircleToolkit.CriticalValuesDemo

open Finset CriticalValues

open MvPolynomial

theorem one_parameter (p : MvPolynomial (Unit ⊕ Fin 3) ℚ) :
    ∃ q : MvPolynomial (Option Unit) ℚ,q ≠ 0 ∧ aeval (projection p) q ∈
      Ideal.span (Set.range fun j : Fin 3 => pderiv (.inr j) p) :=
  critical_equation p

theorem two_equations (p : Fin 2 → MvPolynomial (Unit ⊕ Fin 3) ℚ) :
    ∃ q : MvPolynomial (Unit ⊕ Fin 2) ℚ,q ≠ 0 ∧
      ∀ c : ℚ,∀ u : Fin 3 → ℚ,
      let φ := aeval (R:=ℚ) (Sum.elim (fun _ => c) u)
      ∀ z : Fin 2 → ℚ,z ≠ 0 → (∀ j,∑ t,z t*jacobianAt p φ t j=0) →
        aeval (fun i => φ (coordinatesOf p i)) q=0 := by
  obtain ⟨q,nq,h⟩ := system_values p
  refine ⟨q,nq,?_⟩
  intro c u φ z nz vanish
  by_contra nonzero
  exact nz (h ℚ φ nonzero z vanish)

end GoldbachCircleToolkit.CriticalValuesDemo
