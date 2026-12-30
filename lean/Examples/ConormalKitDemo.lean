/- Worked example for ConormalKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.ConormalKit

namespace GoldbachCircleToolkit.ConormalExamples
open MvPolynomial

/-- Every relation is divisible by one irreducible equation. Its directional
    derivative along any transverse direction is nonzero. -/
theorem transverseDemo {k K σ : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    [Fintype σ] (β h w : σ → K) (hn : ¬ AlgebraicIndependent k β)
    (normal : ∀ P : MvPolynomial σ k, aeval β P = 0 →
      ∃ a : K, (fun i => aeval β (pderiv i P)) = a • h)
    (hw : (∑ i, h i * w i) ≠ 0) :
    ∃ P : MvPolynomial σ k, Irreducible P ∧
      (∀ Q : MvPolynomial σ k, aeval β Q = 0 ↔ P ∣ Q) ∧
      (∑ i, aeval β (pderiv i P) * w i) ≠ 0 := by
  have hh : h ≠ 0 := by
    intro e
    exact hw (by simp [e])
  obtain ⟨P, a, hi, ha, hk, hg⟩ := ConormalLine.conormal β h hh hn normal
  refine ⟨P, hi, hk, ?_⟩
  simp only [hg, mul_assoc, ← Finset.mul_sum]
  exact mul_ne_zero ha hw

end GoldbachCircleToolkit.ConormalExamples
