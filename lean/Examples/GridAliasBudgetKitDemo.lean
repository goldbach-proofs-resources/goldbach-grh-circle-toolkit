/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.GridAliasBudgetKit

/-!
# Two grids with disjoint nonzero aliases
-/

namespace GoldbachCircleToolkit.GridAliasBudgetKit

open Finset

/-- On the spectrum {-2, 0, 3}, the grids of sizes two and three each see
the constant mode but have no common nonzero alias. -/
theorem twoGridsDemo (c : ℤ → ℂ) (ω : ℕ → ℂ)
    (hw : ∀ i ∈ ({2, 3} : Finset ℕ), IsPrimitiveRoot (ω i) i) :
    (∑ i ∈ ({2, 3} : Finset ℕ), ‖gridMean {-2, 0, 3} c (fun _ => 1) i (ω i)‖) ≤
      2 * ‖c 0‖ + (‖c (-2)‖ + ‖c 3‖) := by
  have hd : ∀ h ∈ ({-2, 0, 3} : Finset ℤ), h ≠ 0 →
      (({2, 3} : Finset ℕ).filter fun i : ℕ => (i : ℤ) ∣ h).card ≤ 1 := by
    intro h hh hn
    simp only [mem_insert, mem_singleton] at hh
    rcases hh with rfl | rfl | rfl
    · decide
    · exact (hn rfl).elim
    · decide
  have hv : ∀ i ∈ ({2, 3} : Finset ℕ), 0 < i := by decide
  have hu : ‖(1 : ℂ)‖ = 1 := by
    rw [← Complex.ofReal_one, Complex.norm_real, Real.norm_eq_abs, abs_one]
  have h := sum_le_of_grid_majorant (v := fun i => i) hv hw (c := c)
    (z := fun _ _ => 1) (by simp) (by simp [hu]) hd _ (fun _ _ => le_rfl)
  have he : ({-2, 0, 3} : Finset ℤ).erase 0 = {-2, 3} := by decide
  rw [he] at h
  simpa using h

end GoldbachCircleToolkit.GridAliasBudgetKit
