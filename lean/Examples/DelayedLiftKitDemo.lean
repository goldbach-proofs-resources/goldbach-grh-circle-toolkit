/-
ZanyDReam with OpenAI Codex. Apache-2.0.

Splitting an epimorphism by an operator which kills its kernel after a delay.
-/

import GoldbachCircleToolkit.DelayedLiftKit

namespace GoldbachCircleToolkitExamples.DelayedLiftKit

open LinearMap GoldbachCircleToolkit.DelayedLift

/-- A surjection splits with a prescribed projection T^n if T lifts the
identity and T^n kills the kernel. The underlying modules need not be free. -/
theorem delayedSectionDemo {R B D : Type*} [Ring R] [AddCommGroup B] [Module R B]
    [AddCommGroup D] [Module R D] (b : B →ₗ[R] D) (T : Module.End R B) (n : ℕ)
    (hs : Function.Surjective b) (h : b.comp T = b) (hk : ker b ≤ ker (T ^ n)) :
    ∃ u : D →ₗ[R] B, b.comp u = LinearMap.id ∧ u.comp b = T ^ n := by
  have cover : (⊤ : Submodule R D).map ((1 : Module.End R D) ^ 0) ≤
      (⊤ : Submodule R B).map b := by
    intro y _
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨x, trivial, rfl⟩
  obtain ⟨u, _, left, right⟩ := reverse_on_submodule ⊤ ⊤ b T 1 0 n h cover hk
  let inc : D →ₗ[R] (⊤ : Submodule R D) := LinearMap.id.codRestrict ⊤ fun _ => trivial
  refine ⟨u.comp inc, LinearMap.ext fun y => ?_, LinearMap.ext fun x => ?_⟩
  · have hy := left (inc y)
    rw [one_pow] at hy
    exact hy
  · exact right x trivial

end GoldbachCircleToolkitExamples.DelayedLiftKit
