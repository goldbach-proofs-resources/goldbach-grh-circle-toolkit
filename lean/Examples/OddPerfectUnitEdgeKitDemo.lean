import Mathlib
import GoldbachCircleToolkit.OddPerfectUnitEdgeKit

/-!
End-to-end demo for `OddPerfectUnitEdgeKit`: the growth lemma `C3_gt` applied to the odd
prime `5` (`C3 5 = 31`).
-/

namespace GoldbachCircleToolkitExamples.OddPerfectUnitEdge

open GoldbachCircleToolkit.OddPerfectUnitEdgeKit

/-- For the odd prime `5`, `C₃(5) = 31 > 5`. -/
theorem oddPerfectUnitEdgeDemo : 5 < C3 5 := by
  exact C3_gt (by decide : Nat.Prime 5) (by use 2; norm_num)

/-- The weak d = 3 output trichotomy for the odd prime `5`, obtained from the main
trichotomy theorem `C3_trichotomy`. -/
theorem oddPerfectUnitEdgeTrichotomyDemo :
    (∃ r : ℕ, r.Prime ∧ C3 5 = r) ∨
      (∃ r : ℕ, r.Prime ∧ r ^ 2 ∣ C3 5) ∨
      (∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r ∣ C3 5 ∧ s ∣ C3 5) := by
  exact C3_trichotomy 5 (by decide : Nat.Prime 5) (by use 2; norm_num)

end GoldbachCircleToolkitExamples.OddPerfectUnitEdge
