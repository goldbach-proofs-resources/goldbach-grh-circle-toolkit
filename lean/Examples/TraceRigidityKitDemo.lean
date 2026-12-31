/- Worked example for TraceRigidityKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.TraceRigidityKit

namespace GoldbachCircleToolkit.TraceRigidityExamples
open TraceRigidity

theorem kernelEqDemo {K V H : Type} [Field K] [CharZero K] [Group H] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (a b : H →* (V ≃ₗ[K] V))
    (ha : cr a) (hb : cr b) (ht : ∀ g, tr (a g) = tr (b g)) :
    a.ker = b.ker ∧ ∀ I : Subgroup H, I ⊓ a.ker = I ⊓ b.ker := by
  obtain ⟨u,hu⟩ := brauer a b ha hb ht
  have he : a.ker = b.ker := by
    ext g
    change a g = 1 ↔ b g = 1
    constructor
    · intro hg
      ext y
      obtain ⟨x,rfl⟩ := u.surjective y
      rw [← hu,hg]
      rfl
    · intro hg
      ext x
      apply u.injective
      rw [hu,hg]
      rfl
  exact ⟨he,fun I => by rw [he]⟩

end GoldbachCircleToolkit.TraceRigidityExamples
