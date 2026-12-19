import GoldbachCircleToolkit.SyzygyEvaluationKit

/-!
# A height bound for ratios of polynomial values

The coefficient vector (1, -r) gives a homogeneous relation whenever
the numerator value is r times the denominator value.
-/

namespace GoldbachCircleToolkit.SyzygyEvaluationDemo

open Finset SyzygyEvaluation

open Polynomial Filter Height

theorem ratio_bound {f : Fin 2 → ℤ[X]} {L : ℕ} (ind : NoSyzygy f (L+1)) :
    ∀ᶠ x : ℕ in atTop,∀ r : ℚ,
      (↑((f 0).eval (x:ℤ)):ℚ)=r*(↑((f 1).eval (x:ℤ)):ℚ) →
      ((L+1:ℕ):ℝ)*Real.log (x:ℝ) ≤ logHeight ![(1:ℚ),-r] := by
  filter_upwards [ind.projective] with x cap r eq
  apply cap _ ⟨0,one_ne_zero⟩
  simp [Fin.sum_univ_two,eq]

end GoldbachCircleToolkit.SyzygyEvaluationDemo
