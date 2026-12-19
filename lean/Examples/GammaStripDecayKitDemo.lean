import Mathlib
import GoldbachCircleToolkit.GammaStripDecayKit

open GoldbachCircleToolkit

/-- 端到端：竖条上模平方同时被「指数衰减界」与「中心线值」压住。 -/
theorem gammaStripDecayDemo (σ y : ℝ) (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 1) :
    ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2
        ≤ Real.pi * (1 + 2 * Real.pi * |y|) * Real.exp (-(Real.pi * |y|))
      ∧ ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 ≤ Real.Gamma σ ^ 2 := by
  have hσ : 0 < σ := lt_of_lt_of_le (by norm_num) h1
  exact ⟨normSq_Gamma_strip_le σ y h1 h2, normSq_Gamma_strip_le_gamma σ y hσ⟩

/-- `y = 0` 处退化成闭式常数：`‖Γ(σ)‖² ≤ π`。 -/
theorem gammaStripDecayDemo_zero (σ : ℝ) (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 1) :
    ‖Complex.Gamma ((σ : ℂ) + (((0 : ℝ) : ℂ)) * Complex.I)‖ ^ 2 ≤ Real.pi := by
  have h := normSq_Gamma_strip_le σ 0 h1 h2
  have hR : Real.pi * (1 + 2 * Real.pi * |(0 : ℝ)|) * Real.exp (-(Real.pi * |(0 : ℝ)|))
      = Real.pi := by simp
  rw [hR] at h
  simpa using h
