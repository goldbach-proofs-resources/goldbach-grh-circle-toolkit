/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.RankDefectRecoveryKit

/-! # Identity measurement with two distinct extremal solutions

With one input column and one output copy, the identity test has zero
defect everywhere. The bottom and top iterations must therefore return
the zero and full subspaces, respectively.
-/

namespace GoldbachCircleToolkit.RankDefectRecovery.Demo

open Module

variable (K E : Type*) [DivisionRing K] [AddCommGroup E] [Module K E]

/-- Single-copy identity measurement. -/
def identityTest : Measurement K E E E where
  test := LinearMap.id
  power := id
  output := id
  columns := id
  pull := id
  domain_gc := fun _ _ => Iff.rfl
  output_gc := fun _ _ => Iff.rfl
  compatible := fun X => by simp

/-- The rank check at zero recovers both endpoints, including the top
endpoint which is invisible in the kernel alone. -/
theorem identity_endpoints [FiniteDimensional K E] :
    (identityTest K E).lower = ⊥ ∧ (identityTest K E).upper = ⊤ := by
  have hr : (identityTest K E).Tight ⊥ := by
    apply (equality_iff ((identityTest K E).compatible ⊥)).mpr
    simp [identityTest]
  obtain ⟨hl, hu⟩ := (identityTest K E).recover_extrema hr
  have allMax (X Y : Submodule K E) :
      (identityTest K E).defect Y ≤ (identityTest K E).defect X := by
    change (finrank K Y : ℤ) - finrank K Y ≤ (finrank K X : ℤ) - finrank K X
    rw [sub_self, sub_self]
  exact ⟨bot_unique (hl.2 (allMax ⊥)), top_unique (hu.2 (allMax ⊤))⟩

end GoldbachCircleToolkit.RankDefectRecovery.Demo
