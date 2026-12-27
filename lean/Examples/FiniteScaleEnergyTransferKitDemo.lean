import GoldbachCircleToolkit.FiniteScaleEnergyTransferKit

/-! Worked finite-scale transfers with unequal positive weights,
shrinking label supports, arbitrary complex entries and sharp costs.
Prepared for hongwei-2026 with OpenAI gpt-6.1-sol, Warp/Oz. Apache-2.0. -/

open Finset
open scoped BigOperators Classical

namespace GoldbachCircleToolkit.FiniteScaleEnergyTransferDemo
open FiniteScaleEnergyTransfer

def demoLabels (s : Fin 2) : Finset ℕ := if s = 0 then range 2 else range 1
def demoWeight (s : Fin 2) : ℝ := if s = 0 then 1 else 2
def demoSignal (s : Fin 2) (_b : ℕ) : ℂ := if s = 0 then 1 else 2

theorem demoWeight_pos (s : Fin 2) : 0 < demoWeight s := by
  unfold demoWeight
  split_ifs <;> norm_num

theorem demoCost : labelCost univ demoLabels demoWeight = 4 := by
  norm_num [labelCost,demoLabels,demoWeight,Fin.sum_univ_two]

theorem twoScaleTransferDemo (F : Fin 2 → ℕ → ℂ) :
    ‖rowValue univ demoLabels F‖^2 ≤
      4*rowEnergy univ demoLabels F demoWeight (fun _ _ => 1) := by
  simpa only [demoCost] using row_norm_sq_le univ demoLabels F demoWeight (fun _ _ => 1)
    (fun s _hs => demoWeight_pos s) (by intros; norm_num)

theorem arbitraryComplexPairingDemo (F : Fin 2 → Fin 2 → ℕ → ℂ) (g : Fin 2 → ℂ) :
    ‖pairing univ (fun _ => univ) (fun _ => demoLabels) F g‖^2 ≤
      4*familyEnergy univ (fun _ => univ) (fun _ => demoLabels) F
        (fun _ => demoWeight) (fun _ _ _ => 1)*(∑ i : Fin 2, ‖g i‖^2) := by
  exact pairing_sq_le_uniformCost univ (fun _ => univ) (fun _ => demoLabels) F
    (fun _ => demoWeight) (fun _ _ _ => 1) g 4
    (fun _i _hi s _hs => demoWeight_pos s) (by intros; norm_num)
    (by intros; exact demoCost.le)

theorem sharpPositiveDemo :
    ‖rowValue univ demoLabels demoSignal‖^2 = 16 ∧
      rowEnergy univ demoLabels demoSignal demoWeight (fun _ _ => 1) = 4 ∧
      labelCost univ demoLabels demoWeight = 4 := by
  norm_num [rowValue,rowEnergy,blockEnergy,labelCost,demoLabels,demoSignal,demoWeight,Fin.sum_univ_two]

theorem emptyHighScalesDemo : dyadicCost 3 8 = 5 ∧ dyadicCost 3 8 < (9 : ℝ)*3 := by
  norm_num [dyadicCost,Finset.sum_range_succ]

end GoldbachCircleToolkit.FiniteScaleEnergyTransferDemo
