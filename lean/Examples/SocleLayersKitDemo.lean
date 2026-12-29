/- Worked example for SocleLayersKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.SocleLayersKit

namespace GoldbachCircleToolkit.SocleLayersExamples
open SocleLayers
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] (ρ : G →* Module.End k V)

theorem shortSupDemo (j : ℕ) {U W : Submodule k V} (h : Short ρ j U) (h' : Short ρ j W) :
    Short ρ j (U ⊔ W) := by
  have lift := (classify ρ j).2.1
  obtain ⟨hu, h₁⟩ := (lift U).mp h
  obtain ⟨hw, h₂⟩ := (lift W).mp h'
  exact (lift _).mpr ⟨(hu.sup_inf hw).1, sup_le h₁ h₂⟩
end GoldbachCircleToolkit.SocleLayersExamples
