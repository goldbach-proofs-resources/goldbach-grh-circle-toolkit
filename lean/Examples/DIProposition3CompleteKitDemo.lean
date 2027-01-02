import Mathlib
import GoldbachCircleToolkit.DIProposition3CompleteKit

open GoldbachCircleToolkit.DICuspKloosterman
open GoldbachCircleToolkit.DIProposition3
open GoldbachCircleToolkit.DIProposition3Complete

/-- End-to-end worked example of `DIProposition3CompleteKit`: unconditional DI Lemma 2.6
    cusp Kloosterman Weil bound together with Proposition 3 estimate `(1.25)` at `ε = 1 / 10`. -/
theorem diProposition3CompleteKitDemo :
    (∀ (P : CuspParameters) (m n : ℕ),
      ‖cuspKloostermanSum P P.paperSelector m n‖ ≤ cuspWeilMajorant m n P.modulusC) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (P : CuspParameters) {N : ℝ}, 0 < N → ∀ (θ : ℝ) (b : ℕ → ℂ),
      ‖proposition3B N θ (P.modulusC : ℝ) b (cuspKloostermanSum P P.paperSelector)‖ ≤
        C * (P.modulusC : ℝ) ^ ((1 / 2 : ℝ) + (1 / 10 : ℝ)) * N *
          proposition3CoefficientEnergy N b) :=
  ⟨di_lemma_2_6_cuspKloostermanSum_weil_bound,
    di_proposition3_complete.1 (by norm_num : (0 : ℝ) < 1 / 10)⟩
