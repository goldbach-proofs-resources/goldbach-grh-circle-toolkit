/- Worked example for SymmetricLiftKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.SymmetricLiftKit

namespace GoldbachCircleToolkit.SymmetricLiftExamples

theorem liftThreeDemo {R : Type} [CommRing R] (W : Matrix (Fin 3) (Fin 3) R)
    (hs : W.IsSymm) (ha : W.adjugate = 0) :
    ∃ (T : Type) (_ : CommRing T) (e : R →+* T) (z : Fin 3 → T),
      Function.Injective e ∧ ∀ i j, z i * z j = e (W i j) := by
  refine SymmetricLift.liftRows (fun i j => W i j) (fun i j => hs.apply j i) ?_
  have hm := SymmetricLift.exchange (RingHom.id R) W (by intro i j; rw [ha]; rfl)
  intro i j k l
  exact (hm l i j k).trans (mul_comm _ _)

end GoldbachCircleToolkit.SymmetricLiftExamples
