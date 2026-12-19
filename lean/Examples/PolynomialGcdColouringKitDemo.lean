import GoldbachCircleToolkit.PolynomialGcdColouringKit

/-!
# Colouring examples with a varying polynomial

Original examples by catouse, Apache-2.0.
-/

open Polynomial GoldbachCircleToolkit.PolynomialGcdColouring

namespace GoldbachCircleToolkit.PolynomialGcdColouringDemo

/-- The forbidden difference is 4 modulo 8. Recording only the
lowest binary digit would fail to separate these points. -/
theorem highDigitDemo :
    ∃ c : ℕ → Colour 3 1 2 1, ∀ x : ℕ, c x ≠ c (x+4) := by
  let F (x : ℕ) := (X - C ((x:ℤ)+4))
  have degree (x : ℕ) : (F x).natDegree ≤ 1 := (natDegree_X_sub_C ..).le
  obtain ⟨c,h⟩ := local_colour (by decide : Nat.Prime 2) (by decide : 2 ≤ 2^1) 3 F degree
  refine ⟨c,?_⟩
  intro x eq
  have test := h x (x+4) eq 3 le_rfl (by simp [F])
  simp [F] at test

/-- A different polynomial at each point can rule out any
specified nonzero shift modulo 67 with a palette of size 13. -/
theorem compressedDemo (z : ℕ → ℤ) (off : ∀ x, ¬ (67:ℤ) ∣ z x) :
    ∃ c : ℕ → ℕ, (∀ x,c x < 13) ∧ ∀ x y : ℕ,c x = c y →
      ¬ (67:ℤ) ∣ (y:ℤ)-((x:ℤ)+z x) := by
  let F (x : ℕ) := X - C ((x:ℤ)+z x)
  have degree (x : ℕ) : (F x).natDegree ≤ 1 := (natDegree_X_sub_C ..).le
  obtain ⟨c,h⟩ := local_colour (by decide : Nat.Prime 67)
    (by decide : 67 ≤ 3^4) 1 F degree
  let e := Fintype.equivFin (Colour 1 4 3 1)
  have card : Fintype.card (Colour 1 4 3 1) = 13 := by
    simp [Colour]
  refine ⟨fun x => (e (c x)).val,fun x => (e (c x)).isLt.trans_eq card,?_⟩
  intro x y eq hit
  have same := e.injective (Fin.ext eq : e (c x)=e (c y))
  have test := h x y same 1 le_rfl (by simpa [F] using hit)
  exact off x (by simpa [F] using test)

end GoldbachCircleToolkit.PolynomialGcdColouringDemo
