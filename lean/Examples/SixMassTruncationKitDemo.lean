/-
Copyright (c) 2026 18894680580. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Drop-in example for `GoldbachCircleToolkit.SixMassTruncationKit`
(extracted from `lean/Examples.lean` in PR #121).
-/
import GoldbachCircleToolkit.SixMassTruncationKit

namespace GoldbachCircleToolkitExamples

/-- Six-power truncation (`SixMassTruncationKit`): if all six exponents are `2`,
they stay below the truncation length `3`, so the lacunary mass is at most `6 * 2 ^ 3`. -/
theorem sixMassTruncationDemo :
    (∑ _i : Fin 6, 2 ^ (2 + 1)) ≤ 6 * 2 ^ 3 :=
  GoldbachCircleToolkit.SixMassTruncation.mass_le_six_mul (fun _ => 2) 3 (fun _ => by norm_num)

end GoldbachCircleToolkitExamples
