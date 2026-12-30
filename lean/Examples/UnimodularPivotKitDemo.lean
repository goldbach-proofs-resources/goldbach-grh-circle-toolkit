/-
ZanyDReam with OpenAI Codex. Apache-2.0.

A pivot formed from 2 and 3, neither of which needs to be invertible.
-/

import GoldbachCircleToolkit.UnimodularPivotKit
import Mathlib.Data.Fintype.BigOperators

namespace GoldbachCircleToolkitExamples.UnimodularPivotKit

open GoldbachCircleToolkit.UnimodularPivot

/-- The integral weights (-1,1) compress two generators to their difference. -/
theorem consecutivePivotDemo {R : Type*} [CommRing R] (J : Ideal R) (x y : R)
    (h : 3 * x - 2 * y ∈ J) :
    Ideal.span ({x, y} : Set R) ⊔ J = Ideal.span ({y - x} : Set R) ⊔ J := by
  let b : Bool → R := fun i => if i then 3 else 2
  let w : Bool → R := fun i => if i then 1 else -1
  let r : Bool → R := fun i => if i then y else x
  have hw : (∑ i, w i * b i) - 1 ∈ J := by
    convert J.zero_mem using 1
    simp only [Fintype.sum_bool, w, b, Bool.false_eq_true, ite_false, ite_true]
    ring
  have hm : ∀ i, ∀ j ∈ Finset.univ, r i * b j - r j * b i ∈ J := by
    intro i j _
    cases i <;> cases j <;> simp only [r, b, Bool.false_eq_true, ite_false, ite_true]
    · simp
    · convert h using 1
      ring
    · convert J.neg_mem h using 1
      ring
    · simp
  have hr : Set.range r = {x, y} := by
    ext z
    simp [r]
  have hc : ∑ i, w i * r i = y - x := by
    simp [w, r, sub_eq_add_neg]
  rw [← hr, ← hc]
  exact span_sup_eq hw hm

end GoldbachCircleToolkitExamples.UnimodularPivotKit
