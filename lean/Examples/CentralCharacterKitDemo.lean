/- Worked example for CentralCharacterKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.CentralCharacterKit

namespace GoldbachCircleToolkit.CentralCharacterExamples

open GoldbachCircleToolkit.CentralCharacter

section

variable (K A V B : Type) [Field K] [IsAlgClosed K] [Ring A] [Algebra K A]
  [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
  [CommRing B] [Algebra K B] [Algebra B A] [Module B V]
  [IsScalarTower K B V] [IsScalarTower B A V]

/-- One choice of scalars works simultaneously for any pair of parameters. -/
theorem parameterPairDemo [IsSimpleModule A V] (hr : Module.rank K V < Cardinal.mk K) (b c : B) :
    ∃ u v : K, ∀ x : V, (b + c) • x = (u + v) • x ∧
      (b * c) • x = (u * v) • x := by
  obtain ⟨χ,hχ⟩ := exists_character K A V B hr
  refine ⟨χ b,χ c,fun x => ?_⟩
  rw [hχ,hχ,map_add,map_mul]
  exact ⟨rfl,rfl⟩

end

end GoldbachCircleToolkit.CentralCharacterExamples
