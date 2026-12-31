/- Worked example for TensorContractionKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.TensorContractionKit

namespace GoldbachCircleToolkit.TensorContractionExamples

open GoldbachCircleToolkit.TensorContraction

/-- For a constant binary array, retaining just the true coordinate in each
slot suffices over any commutative semiring. -/
theorem binaryArrayDemo {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Fintype ι] [DecidableEq ι] (u : M) :
    let v : (ι → Bool) → M := fun _ => u
    let test : ι → Unit → Bool → R := fun _ _ z => if z then 1 else 0
    Submodule.span R (Set.range v) =
      Submodule.span R (Set.range (fun x : ι → Unit => contract v (fun i => test i (x i)))) := by
  intro v test
  apply span_eq v test
  intro a f
  refine ⟨fun _ => f true + f false,fun y => ?_⟩
  simp [v,test,add_smul]

/-- With no slots, the single empty assignment contributes with weight one. -/
theorem emptyProductDemo {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] (u : M) :
    contract (fun _ : Empty → Bool => u) (fun _ _ => (0 : R)) = u := by
  simp [contract]

end GoldbachCircleToolkit.TensorContractionExamples
