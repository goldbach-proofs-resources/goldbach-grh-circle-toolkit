/-
ZanyDReam with OpenAI Codex. Apache-2.0.

# Elimination for a twisted matrix fibre

The offset can depend nonlinearly on a rectangular matrix projection.
The other summand is an arbitrary permutation of the twisted input,
or more generally a bijection into an additive commutative group.
Keeping the difference z - ι u makes the formulas valid in all characteristics.
-/

import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Matrix.Mul

namespace GoldbachCircleToolkit.TwistedMatrixFibre

variable {R I J X : Type*} [Ring R] [Fintype I] [AddCommGroup X]
  (σ : R ≃+* R) (A : Matrix J I R) (B : (I → R) ≃ X) (ι : (J → R) → X) (z : X)

/-- A prescribed projection `u` gives a solution precisely when it satisfies
the reduced equation and the input is the explicitly reconstructed vector.
No rank condition on `A` or compatibility of `B` with addition is required. -/
theorem solution_iff (w : I → R) (u : J → R) :
    (ι (A.mulVec w) + B (σ ∘ w) = z ∧ A.mulVec w = u) ↔
    (σ ∘ u = (A.map σ).mulVec (B.symm (z - ι u)) ∧ w = σ.symm ∘ B.symm (z - ι u)) := by
  have hmap : σ ∘ A.mulVec w = (A.map σ).mulVec (σ ∘ w) :=
    funext (RingHom.map_mulVec σ.toRingHom A w)
  constructor
  · rintro ⟨hw, rfl⟩
    have h : B.symm (z - ι (A.mulVec w)) = σ ∘ w := by
      rw [← hw, add_sub_cancel_left, B.symm_apply_apply]
    rw [h]
    exact ⟨hmap, funext fun i => (σ.symm_apply_apply (w i)).symm⟩
  · rintro ⟨hu, hw⟩
    have h : σ ∘ w = B.symm (z - ι u) := by
      rw [hw]
      exact funext fun i => σ.apply_symm_apply _
    have ha : A.mulVec w = u :=
      σ.injective.comp_left (hmap.trans ((congrArg (A.map σ).mulVec h).trans hu.symm))
    exact ⟨by rw [ha, h, B.apply_symm_apply, add_sub_cancel], ha⟩

/-- Projection to the row coordinates, with an explicit inverse on the reduced fibre. -/
def fibreEquiv :
    {w : I → R // ι (A.mulVec w) + B (σ ∘ w) = z} ≃
    {u : J → R // σ ∘ u = (A.map σ).mulVec (B.symm (z - ι u))} where
  toFun w := ⟨A.mulVec w.val, ((solution_iff σ A B ι z _ _).mp ⟨w.property, rfl⟩).1⟩
  invFun u := ⟨σ.symm ∘ B.symm (z - ι u.val),
    ((solution_iff σ A B ι z _ _).mpr ⟨u.property, rfl⟩).1⟩
  left_inv w := Subtype.ext ((solution_iff σ A B ι z _ _).mp ⟨w.property, rfl⟩).2.symm
  right_inv u := Subtype.ext ((solution_iff σ A B ι z _ _).mpr ⟨u.property, rfl⟩).2

/-- The forward map is the original matrix, without a twist. -/
@[simp] theorem fibre_equiv_apply
    (w : {w : I → R // ι (A.mulVec w) + B (σ ∘ w) = z}) :
    (fibreEquiv σ A B ι z w).val = A.mulVec w.val := rfl

/-- The inverse first undoes the bijection, then the coordinatewise twist. -/
@[simp] theorem fibre_equiv_symm_apply
    (u : {u : J → R // σ ∘ u = (A.map σ).mulVec (B.symm (z - ι u))}) :
    ((fibreEquiv σ A B ι z).symm u).val = σ.symm ∘ B.symm (z - ι u.val) := rfl

end GoldbachCircleToolkit.TwistedMatrixFibre
