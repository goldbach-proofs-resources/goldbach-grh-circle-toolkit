/- Worked example for CharThreeJacobianKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.CharThreeJacobianKit

namespace GoldbachCircleToolkit.CharThreeJacobianExamples
theorem dualDerivationsDemo {k σ R : Type} [Field k] [IsAlgClosed k] [CharP k 3]
    [Fintype σ] [DecidableEq σ] [CommRing R] [IsDomain R] [Algebra k R]
    (ev : R →ₐ[k] k) (D : σ → R →ₗ[k] R)
    (hd : ∀ i x y, D i (x*y) = D i x*y + x*D i y) (f : σ → R)
    (h : ∀ i j, ev (D i (f j)) = if i = j then 1 else 0) :
    AlgebraicIndependent k f := by
  apply DerivationRank.indep ev D hd f
  intro y
  refine ⟨y, ?_⟩
  funext j
  simp [h]

end GoldbachCircleToolkit.CharThreeJacobianExamples
