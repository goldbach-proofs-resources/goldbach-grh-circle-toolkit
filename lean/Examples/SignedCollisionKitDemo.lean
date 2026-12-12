/-
Copyright (c) 2026 @Asaiuta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Application of the author's signed spacing estimate to a sign-based deletion rule.
-/
import GoldbachCircleToolkit.SignedCollisionKit

namespace GoldbachCircleToolkitExamples.SignedCollisionKit

open Finset GoldbachCircleToolkit.SignedCollisionKit

/-- It suffices to check signs on increasing pairs with divisible spacing.
Other pairs in the proposed deletion set have no effect. -/
theorem deleteNonpositiveSpacingsDemo (I : Finset ℕ) (g : ℕ → ℝ) {p : ℕ} (hp : 0 < p)
    (D : Finset (ℕ × ℕ))
    (hD : ∀ i ∈ I, ∀ j ∈ I, i < j → p ∣ j - i → (i, j) ∈ D → g i * g j ≤ 0) :
    (∑ i ∈ I, g i) ^ 2 ≤ (p : ℝ) * ((∑ i ∈ I, g i ^ 2) +
      2 * (∑ e ∈ forward I p \ D, g e.1 * g e.2)) := by
  have hsum : (∑ e ∈ forward I p ∩ D, g e.1 * g e.2) ≤ 0 := by
    apply sum_nonpos
    rintro ⟨i, j⟩ he
    obtain ⟨he', hd⟩ := mem_inter.mp he
    obtain ⟨hi, hj, hlt, hdiv⟩ := (mem_forward I).mp he'
    exact hD i hi j hj hlt hdiv hd
  have h := spacing_delete I g hp D
  rw [max_eq_right hsum, add_zero] at h
  exact h

end GoldbachCircleToolkitExamples.SignedCollisionKit
