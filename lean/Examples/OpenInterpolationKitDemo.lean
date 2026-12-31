/- Worked example for OpenInterpolationKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.OpenInterpolationKit
namespace GoldbachCircleToolkit.OpenInterpolationExamples
open MvPolynomial OpenInterpolation

/-- A coordinate grid away from a hypersurface reconstructs the constant polynomial. -/
theorem partitionUnityDemo {K ι : Type} [Field K] [CharZero K] [DecidableEq ι]
    (D : MvPolynomial ι K) (b : ι → K) (hb : eval b D ≠ 0) (i : ι) (n : ℕ) :
    ∃ a : Fin (n+1) → K, ∃ L : Fin (n+1) → MvPolynomial ι K,
      (∀ j, eval (Function.update b i (a j)) D ≠ 0) ∧
      ∀ x : ι → K, ∑ j, eval x (L j) = 1 := by
  obtain ⟨a,L,h,hL⟩ := grid D b hb i n
  refine ⟨a,L,h,fun x => ?_⟩
  simpa using (hL 1 (by simp) x).symm
end GoldbachCircleToolkit.OpenInterpolationExamples
