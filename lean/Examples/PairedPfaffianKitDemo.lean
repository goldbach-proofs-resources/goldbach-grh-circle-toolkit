/- Worked example for PairedPfaffianKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.PairedPfaffianKit

namespace GoldbachCircleToolkit.PairedPfaffianExamples
open PairedPfaffian

theorem pfDuplicateDemo {R : Type} [CommRing R] {r : ℕ} (c : R) (hc : 2*c=1)
    (D : Matrix (Fin (2*r)) (Fin (2*r)) R) (ha : ∀ i j, D i j = - D j i)
    (i j : Fin (2*r)) (hne : i ≠ j) (he : D i = D j) : pf r D = 0 := by
  have hs (t : Fin (2*r)) : D (Equiv.swap i j t) = D t := by
    by_cases hi : t = i
    · rw [hi,Equiv.swap_apply_left,he]
    by_cases hj : t = j
    · rw [hj,Equiv.swap_apply_right,he]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  refine swap_zero c hc canon D ha i j hne ?_
  intro x y
  rw [hs,ha,hs,← ha]

end GoldbachCircleToolkit.PairedPfaffianExamples
