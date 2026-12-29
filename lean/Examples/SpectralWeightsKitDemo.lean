/- Worked example for SpectralWeightsKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.SpectralWeightsKit
import Mathlib.Algebra.Algebra.Bilinear

namespace GoldbachCircleToolkitExamples.SpectralWeightsKit
open GoldbachCircleToolkit.SpectralWeights

/-- Removing the nilpotent part of a split multiplicative operator
preserves multiplication. No commutativity of the algebra is required. -/
theorem multiplicativeSemisimplePartDemo {k A : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (F : Module.End k A) (hs : F.charpoly.Splits)
    (hm : ∀ x y, F (x * y) = F x * F y) :
    ∃ D : Module.End k A, (∀ a, ∀ x ∈ F.maxGenEigenspace a, D x = a • x) ∧
      ∀ x y, D (x * y) = D x * D y := by
  obtain ⟨D,hD,_⟩ := existsUnique_weight F hs id
  refine ⟨D,hD,?_⟩
  apply generalized_induction F hs (fun x => ∀ y, D (x * y) = D x * D y)
  · simp
  · intro x z hx hz y
    rw [add_mul,map_add,hx,hz,map_add,add_mul]
  intro a x hx
  apply generalized_induction F hs (fun y => D (x * y) = D x * D y)
  · simp
  · intro y z hy hz
    rw [mul_add,map_add,hy,hz,map_add,mul_add]
  intro b y hy
  have hxy : x * y ∈ F.maxGenEigenspace (a*b) :=
    map_bilinear F F F (LinearMap.mul k A) hm hx hy
  rw [hD _ _ hxy,hD _ _ hx,hD _ _ hy,smul_mul_assoc,mul_smul_comm,smul_smul]
  rfl

end GoldbachCircleToolkitExamples.SpectralWeightsKit
