/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import GoldbachCircleToolkit.AdaptiveCutoffAndOverlapKit

/-!
# Examples for AdaptiveCutoffAndOverlapKit

Concrete instantiations of the capacity-overlap concave bound on `Fin 2` and the two-row
marginal-separation obstruction.
-/

open GoldbachCircleToolkit.AdaptiveCutoffAndOverlap

namespace GoldbachCircleToolkit.AdaptiveCutoffAndOverlapDemo

/-- Capacity-overlap square-root bound instantiated on two rows with unit capacities. -/
theorem capacitySqrtFin2Demo (E O : Fin 2 → ℝ)
    (hE : ∀ i, 0 ≤ E i) (hO : ∀ i, 0 ≤ O i) (hcap : ∀ i, E i + O i ≤ 1) :
    (∑ i : Fin 2, max (0 : ℝ) (E i - O i)) ≤
      Real.sqrt ((∑ _i : Fin 2, (1 : ℝ)) *
        ((∑ _i : Fin 2, (1 : ℝ)) - 4 * ∑ i : Fin 2, E i * O i / 1)) :=
  sum_posPart_sub_le_capacity_sqrt Finset.univ E O (fun _ => 1)
    (fun i _ => hE i) (fun i _ => hO i) (fun _ _ => zero_lt_one) (fun i _ => hcap i)

/-- Two-row marginal separation with negative global signed sum `E_tot - O_tot = -1` yet
zero overlap and full positive-part loss `E_tot = 2`. -/
theorem twoRowObstructionDemo :
    ∃ E O : Fin 2 → ℝ,
      (∀ i, 0 ≤ E i) ∧ (∀ i, 0 ≤ O i) ∧
      (∑ i : Fin 2, E i = 2) ∧ (∑ i : Fin 2, O i = 3) ∧
      (∑ i : Fin 2, min (E i) (O i) = 0) ∧
      (∑ i : Fin 2, max (0 : ℝ) (E i - O i) = 2) :=
  two_row_marginal_separation 2 3 (by norm_num) (by norm_num)

end GoldbachCircleToolkit.AdaptiveCutoffAndOverlapDemo
