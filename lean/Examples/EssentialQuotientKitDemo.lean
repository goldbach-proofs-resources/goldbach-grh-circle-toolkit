/- Worked example for EssentialQuotientKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.EssentialQuotientKit

namespace GoldbachCircleToolkit.EssentialQuotientExamples

open GoldbachCircleToolkit.EssentialQuotient

/-- Any endomorphism fixing an essential vector differs from the identity
by a nilpotent endomorphism. -/
theorem fixedEssentialDemo {A M : Type*} [Ring A] [AddCommGroup M] [Module A M] [IsNoetherian A M]
    (v : M) (hv : v ≠ 0) (hess : ∀ S : Submodule A M, S ≠ ⊥ → v ∈ S)
    (f : Module.End A M) (hf : f v = v) : IsNilpotent (f - 1) := by
  apply nilpotent_of_kill A v hv hess
  change f v - v = 0
  exact sub_eq_zero.mpr hf

end GoldbachCircleToolkit.EssentialQuotientExamples
