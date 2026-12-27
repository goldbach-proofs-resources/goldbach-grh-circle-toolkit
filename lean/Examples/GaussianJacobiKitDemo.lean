/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 dhw1225.

Original Lean development by dhw1225 with OpenAI GPT-6 in Codex.
-/
import GoldbachCircleToolkit.GaussianJacobiKit

namespace GoldbachCircleToolkit.GaussianJacobiDemo

open GaussianJacobi

/-- The residue of 3 + 2i modulo 1 + 2i has no square root.
The same holds at every odd prime in a specified progression. -/
theorem nonsplitDemo {q : GaussianInt} (hq : Prime q) (ho : ¬ twoPrime ∣ q)
    (hd : 8*(⟨3,2⟩ : GaussianInt) ∣ q-(⟨1,2⟩ : GaussianInt)) :
    ¬ ∃ t : GaussianInt, q ∣ t^2-(⟨3,2⟩ : GaussianInt) := by
  let p : GaussianInt := ⟨1,2⟩
  have hn : N p = 5 := by decide
  have hnp : (N p).Prime := by rw [hn]; decide
  have hp := prime_of_norm hnp
  have hu : ¬twoPrime ∣ p := by rw [← even_norm_iff,hn]; norm_num
  rw [same_splitting _ hq hp ho hu hd,← sym_eq_neg_one]
  rw [sym_split hnp (by rw [hn]) (show Odd p.re from ⟨0,rfl⟩)]
  change jacobiSym 7 5 = -1
  norm_num

end GoldbachCircleToolkit.GaussianJacobiDemo
