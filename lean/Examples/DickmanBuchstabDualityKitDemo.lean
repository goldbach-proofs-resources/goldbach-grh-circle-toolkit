/-
Copyright (c) 2026 keqing (@muxkin). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.DickmanBuchstabDualityKit

open GoldbachCircleToolkit.DickmanBuchstabDuality

namespace GoldbachCircleToolkitExamples

/-- Two-stage Buchstab linear-sieve integrals cancel in closed form to a strictly positive Dickman gap. -/
theorem dickmanBuchstabCancellationDemo {α β : ℝ}
    (hα : 0 < α) (hβ : β ≤ 1 / 2) (hαβ : α < min β (1 / 3)) :
    0 < dickmanRho (1 / β - 1) - dickmanRho (1 / α - 1) ∧
    0 < dickmanRho (1 / β - 1) :=
  ⟨(exact_dickman_buchstab_general_cancellation hα hβ hαβ).2,
   dickmanRho_pos (by
     have hβ0 : 0 < β := lt_of_lt_of_le (lt_trans hα hαβ) (min_le_left _ _)
     have : (1 : ℝ) ≤ 1 / β := (one_le_div hβ0).mpr (by linarith)
     linarith)⟩

end GoldbachCircleToolkitExamples
