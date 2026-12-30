/-
ZanyDReam with OpenAI Codex. Apache-2.0.

Fibres of the pointwise quotient of homomorphisms with noncommutative target.
No homomorphism structure on the quotient function is required.
-/

import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Finite

namespace GoldbachCircleToolkit.EqualizerFibre

variable {G H : Type*} [Group G] [Group H] (f g : G →* H)

/-- A nonempty fibre of x ↦ f(x) / g(x) is a left translate of the
equalizer subgroup. The inverse takes the difference on the left. -/
def fibreEquiv {t : H} (x : G) (hx : f x / g x = t) :
    (f.eqLocus g) ≃ {y : G // f y / g y = t} where
  toFun a := ⟨x * a.val, by
    have ha : f a.val = g a.val := a.property
    rw [map_mul, map_mul, ha, mul_div_mul_right_eq_div, hx]⟩
  invFun y := ⟨x⁻¹ * y.val, by
    change f (x⁻¹ * y.val) = g (x⁻¹ * y.val)
    rw [map_mul, map_mul, map_inv, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc,
      ← div_eq_mul_inv, hx]
    exact div_eq_iff_eq_mul.mp y.property⟩
  left_inv a := Subtype.ext (inv_mul_cancel_left x a.val)
  right_inv y := Subtype.ext (mul_inv_cancel_left x y.val)

/-- Count the solutions to any solvable twisted equation. -/
theorem card_fibre {t : H} (h : t ∈ Set.range (fun x => f x / g x)) :
    Nat.card {y : G // f y / g y = t} = Nat.card (f.eqLocus g) := by
  obtain ⟨x, hx⟩ := h
  exact Nat.card_congr (fibreEquiv f g x hx).symm

/-- Image size times the order of the equalizer recovers the order
of the source. The equalizer need not be normal. -/
theorem card_range_mul_equalizer :
    Nat.card (Set.range (fun x => f x / g x)) * Nat.card (f.eqLocus g) = Nat.card G := by
  let d := fun x => f x / g x
  let e (t : Set.range d) : {x // Set.rangeFactorization d x = t} ≃ (f.eqLocus g) :=
    (Equiv.subtypeEquivRight fun _ => Subtype.ext_iff).trans
      (fibreEquiv f g (Classical.choose t.property) (Classical.choose_spec t.property)).symm
  rw [← Nat.card_prod]
  exact Nat.card_congr ((Equiv.sigmaEquivProdOfEquiv e).symm.trans
    (Equiv.sigmaFiberEquiv (Set.rangeFactorization d)))

end GoldbachCircleToolkit.EqualizerFibre
