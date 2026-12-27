import GoldbachCircleToolkit.OddPerfectUpShareCutKit

/-!
End-to-end demo for `OddPerfectUpShareCutKit`: exercises the explicit five-row exclusion
certificate `five_rows_impossible` and the arbitrary-order global weighted cut `marked_cut`.
-/

namespace GoldbachCircleToolkitExamples.OddPerfectUpShareCut

open GoldbachCircleToolkit.OddPerfectUpwardOrder.UpwardOrder.Family385

/-- The five explicit prime rows `[19, 5419, 331, 292969, 163]` cannot all divide an odd-like
perfect factorization with length divisible by 3. -/
theorem oddPerfectFiveRowsImpossibleDemo {n : ℕ} (hn : n.Perfect)
    (hs : ∀ p ∈ fiveRows, p ∈ n.primeFactors ∧ 3 ∣ n.factorization p + 1) : False :=
  five_rows_impossible hn hs

/-- Arbitrary-order global unconditional weighted cut on marked targets of any odd perfect `n`. -/
theorem oddPerfectMarkedCutDemo {n : ℕ} (ho : Odd n) (hn : n.Perfect) (D : ℕ) :
    W (GoldbachCircleToolkit.OddPerfectUpwardOrder.UpwardOrder.targets D n) ≤
      W (GoldbachCircleToolkit.OddPerfectUpwardOrder.UpwardOrder.targets D n \ squares n) +
        2 * W (boundary n) :=
  marked_cut ho hn D

/-- Concrete abundance check on the five-row certificate mass. -/
theorem oddPerfectFiveRowsMassAbundantDemo :
    2 * forcedMass <
      GoldbachCircleToolkit.OddPerfectUpwardOrder.LocalBalance.sigma forcedMass :=
  forced_mass_abundant

end GoldbachCircleToolkitExamples.OddPerfectUpShareCut
