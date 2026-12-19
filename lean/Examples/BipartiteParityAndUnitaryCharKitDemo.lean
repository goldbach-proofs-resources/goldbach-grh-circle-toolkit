/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import GoldbachCircleToolkit.BipartiteParityAndUnitaryCharKit

/-!
# Examples for BipartiteParityAndUnitaryCharKit

Concrete instantiations of `charTransferMatrix_preserves_l2_norm` on `ZMod 2`
and `measure_error_tradeoff_l4`.
-/

open GoldbachCircleToolkit.BipartiteParityAndUnitaryChar

namespace GoldbachCircleToolkit.BipartiteParityAndUnitaryCharDemo

/-- Unimodular sign phase on `ZMod 2` preserves the `ℓ²` norm on `AddChar (ZMod 2) ℂ`. -/
theorem unitaryCharZMod2Demo (v : AddChar (ZMod 2) ℂ → ℂ) :
    let ψ : ZMod 2 → ℂ := fun g => if g = 0 then 1 else -1
    ∑ χ₁ : AddChar (ZMod 2) ℂ,
        ‖∑ χ₂ : AddChar (ZMod 2) ℂ, charTransferMatrix ψ χ₁ χ₂ * v χ₂‖ ^ 2 =
      ∑ χ₂ : AddChar (ZMod 2) ℂ, ‖v χ₂‖ ^ 2 := by
  intro ψ
  refine charTransferMatrix_preserves_l2_norm ψ ?_ v
  intro g
  dsimp [ψ]
  split_ifs <;> simp

/-- Concrete parameter specialization of `measure_error_tradeoff_l4` at `N = 100`, `L = 10`,
`C = 1`, `ε = 1`. -/
theorem measureErrorTradeoffConcreteDemo {μ : ℝ} (hμ : 0 ≤ μ)
    (hbound : (100 : ℝ) * (10 : ℝ) ^ (1 : ℝ) * Real.sqrt μ ≤ (1 : ℝ) * ((100 : ℝ) / (10 : ℝ) ^ (2 : ℕ))) :
    μ ≤ (1 : ℝ) / 10000 := by
  have h := measure_error_tradeoff_l4 (N := 100) (L := 10) (C := 1) (μ := μ) (ε := 1)
    (by norm_num) (by norm_num) (by norm_num) hμ (by norm_num) hbound
  norm_num at h
  exact h

end GoldbachCircleToolkit.BipartiteParityAndUnitaryCharDemo
