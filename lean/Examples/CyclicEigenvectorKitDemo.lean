/- Worked example for CyclicEigenvectorKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.CyclicEigenvectorKit

namespace GoldbachCircleToolkitExamples.CyclicEigenvectorKit
open GoldbachCircleToolkit.CyclicEigenvector

/-- In a finite-dimensional commutative algebra, every character gives a
nonzero element annihilated by the entire maximal ideal of that character. -/
theorem regularSocleDemo {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    [FiniteDimensional k B] (χ : B →ₐ[k] k) :
    ∃ u : B, u ≠ 0 ∧ ∀ a, χ a = 0 → a * u = 0 := by
  obtain ⟨b,hb,he⟩ := (cyclic_eigenvector_iff (Algebra.lmul k B) χ 1 inferInstance).mpr
    (fun a h => by
      change a * 1 = 0 at h
      rw [mul_one] at h
      rw [h,map_zero])
  refine ⟨b * 1,hb,?_⟩
  intro a ha
  exact (he a).trans (by rw [ha,zero_smul])

end GoldbachCircleToolkitExamples.CyclicEigenvectorKit
