import GoldbachCircleToolkit.MixedAdditiveEnergyKit
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Mixed sums and weighted fibres
-/

open Finset GoldbachCircleToolkit.MixedEnergy

namespace GoldbachCircleToolkit.MixedEnergyDemo

/-- Three sets can carry different labels, even if the labels are not injective. -/
theorem three_sets {α G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B C : Finset α) (f g h : α → G) :
    energy ![A,B,C] ![f,g,h] ^ 3 ≤
      pureEnergy (Fin 3) A f * pureEnergy (Fin 3) B g * pureEnergy (Fin 3) C h := by
  simpa [Fin.prod_univ_three] using energy_product ![A,B,C] ![f,g,h]

/-- Test a fixed signed linear form against any finite set of targets. -/
theorem linear_form (S V : Finset ℤ) :
    (∑ v ∈ V, ((Fintype.piFinset fun _ : Fin 3 => S).filter
      fun x => 3 * x 0 - 2 * x 1 + 5 * x 2 = v).card ^ 2) ≤
      pureEnergy (Fin 3) S id := by
  have h : ∀ i, (![3,-2,5] : Fin 3 → ℤ) i ≠ 0 := by decide
  simpa [Fin.sum_univ_three, sub_eq_add_neg] using weighted_fibres S id ![3,-2,5] h V

end GoldbachCircleToolkit.MixedEnergyDemo
