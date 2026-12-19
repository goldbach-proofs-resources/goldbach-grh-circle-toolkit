import GoldbachCircleToolkit.ReducedResidueDiscrepancyKit

namespace GoldbachCircleToolkit.ReducedResidueDiscrepancyExamples

open Finset ReducedResidueDiscrepancy
open scoped BigOperators Classical

/-- At modulus three, a bound on the single nonprincipal coefficient controls
the discrepancy of either individual residue class with factor one half. -/
theorem modThreeSingleton (u : (ZMod 3)ˣ) (f : (ZMod 3)ˣ → ℂ) (B : ℝ)
    (hB : ∀ χ : DirichletCharacter ℂ 3, χ ≠ 1 → ‖coefficient f χ‖ ≤ B) :
    4 * ‖f u - mean f‖ ^ 2 ≤ B ^ 2 := by
  have h := subset_discrepancy_of_uniform_bound {u} f B hB
  norm_num [card_compl, ZMod.card_units_eq_totient, show Nat.totient 3 = 2 by decide] at h
  exact h

/-- Unit mass at one makes the singleton estimate an equality. -/
theorem modThreePointMass :
    let f : (ZMod 3)ˣ → ℂ := fun u => if u = 1 then 1 else 0
    4 * ‖f 1 - mean f‖ ^ 2 =
      ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ 3), ‖coefficient f χ‖ ^ 2 := by
  dsimp only
  have hφ : Nat.totient 3 = 2 := by decide
  have hcount : Fintype.card (DirichletCharacter ℂ 3) = 2 := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, hφ]
  have hcoeff (χ : DirichletCharacter ℂ 3) :
      coefficient (fun u : (ZMod 3)ˣ => if u = 1 then 1 else 0) χ = 1 := by
    simp [coefficient, mul_ite]
  simp_rw [hcoeff]
  have hm : mean (fun u : (ZMod 3)ˣ => if u = 1 then 1 else 0) = (1 : ℂ) / 2 := by
    simp [mean, hφ]
  rw [hm]
  norm_num [card_erase_of_mem, hcount, show (1 : ℂ) - 1 / 2 = (2 : ℂ)⁻¹ by ring]

end GoldbachCircleToolkit.ReducedResidueDiscrepancyExamples
