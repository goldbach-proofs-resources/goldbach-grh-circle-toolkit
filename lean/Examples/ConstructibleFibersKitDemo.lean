/- Worked example for ConstructibleFibersKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.ConstructibleFibersKit

namespace GoldbachCircleToolkit.ConstructibleFibersExamples

open AffineFiber

theorem constantFibersDemo {k J : Type} [Field k] [IsAlgClosed k] [Finite J]
    (Y : Set (J → k)) (i : J) (d : ℕ) (hc : con Y)
    (hf : ∀ c : k, dim {x | x ∈ Y ∧ x i = c} = (↑(d : ENat) : WithBot ENat)) :
    dim Y = (↑((d+1 : ℕ) : ENat) : WithBot ENat) :=
  le_antisymm (upper Y i d hc (fun c ↦ (hf c).le))
    (lower Y i d (fun c ↦ (hf c).ge))

end GoldbachCircleToolkit.ConstructibleFibersExamples
