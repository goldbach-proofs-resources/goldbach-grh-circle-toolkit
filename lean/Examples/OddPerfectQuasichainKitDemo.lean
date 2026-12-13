import Mathlib
import GoldbachCircleToolkit.OddPerfectQuasichainKit

/-!
End-to-end demo for `OddPerfectQuasichainKit`: the pair `(1, 3)` satisfies the
quasisolution equation, and hence is classified as a quasisolution via
`quasisolution_iff_eq`, and is realized as a consecutive pair of the sequence `tseq` via
`quasisolutions_from_sequence`.
-/

namespace GoldbachCircleToolkitExamples.OddPerfectQuasichain

open GoldbachCircleToolkit.OddPerfectQuasichainKit

/-- `(1, 3)` is a quasisolution, obtained from the main characterization. -/
theorem oddPerfectQuasichainDemo : IsQuasisolution 1 3 := by
  exact (quasisolution_iff_eq (p := 1) (q := 3) (by norm_num) (by norm_num)).2 (by norm_num)

/-- `(1, 3)` is realized as a consecutive pair of the sequence `tseq`. -/
theorem oddPerfectQuasichainSequenceDemo : ∃ n, 1 = tseq n ∧ 3 = tseq (n + 1) := by
  exact quasisolutions_from_sequence (by norm_num : 1 < 3) oddPerfectQuasichainDemo

end GoldbachCircleToolkitExamples.OddPerfectQuasichain
