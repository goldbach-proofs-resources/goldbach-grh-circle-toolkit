/- Worked example for AlternatingCollisionKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.AlternatingCollisionKit

namespace GoldbachCircleToolkit.AlternatingCollisionExamples

open ExteriorInvariants

theorem volumeTriplesDemo {K G : Type} [Field K] [CharZero K] [IsAlgClosed K] [Group G]
    (ρ : G →* Matrix (Fin 3) (Fin 3) K) (h : ∀ g, (ρ g).det = 1) (m : ℕ) :
    Good (fun _ : Unit => 3) (fun _ => ρ) (fun _ : Fin (3 * m) => ()) := by
  apply good_repeat (I := W 3) (fun _ : Unit => 3) (fun _ => ρ) () (3 * m)
  · rw [card_w]
    exact ⟨m,rfl⟩
  · exact good_volume _ _ _ (fun g => wedge_det _ (h g))

end GoldbachCircleToolkit.AlternatingCollisionExamples
