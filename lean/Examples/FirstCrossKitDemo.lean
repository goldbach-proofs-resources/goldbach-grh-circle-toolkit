/- Copyright (c) 2026 ftxj. Released under Apache-2.0. -/
import GoldbachCircleToolkit.FirstCrossKit

namespace GoldbachCircleToolkitExamples.FirstCrossKit

open GoldbachCircleToolkit.FirstCrossKit

/-- Each copy of p reaches the bound exactly. Taking both copies crosses it. -/
theorem repeatedDemo {p : ℝ} (hp : 1 < p) :
    truncated 1 p [p, p] = -1 ∧ stopped 1 p [p, p] = 1 := by
  have hsq : p < p * p := lt_mul_of_one_lt_right (zero_lt_one.trans hp) hp
  have stop : stopped 1 p ([p] ++ [p]) = 1 := by
    rw [stopped_append, show [p].sublists = [[], [p]] from rfl]
    simp [crossing, sign, hsq]
  have h := nonempty (m := 1) (zero_lt_one.trans hp).le hp.le [p]
  rw [stop, ← eq_neg_iff_add_eq_zero] at h
  exact ⟨h, stop⟩

/-- A signed combination on nonempty rows has no constant term. -/
theorem signedDemo {ι : Type*} (s : Finset ι) (w m d : ι → ℝ) (l : ι → List ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hd : ∀ i ∈ s, m i ≤ d i)
    (hl : ∀ i ∈ s, ∀ x ∈ l i, 1 ≤ x) (hne : ∀ i ∈ s, l i ≠ []) :
    (∑ i ∈ s, w i * truncated (m i) (d i) (l i)) =
      -(∑ i ∈ s, w i * stopped (m i) (d i) (l i)) := by
  rw [eq_neg_iff_add_eq_zero, ← weighted w hm hd hl]
  exact Finset.sum_eq_zero fun i hi => by simp [GoldbachCircleToolkit.FirstCrossKit.empty, hne i hi]

end GoldbachCircleToolkitExamples.FirstCrossKit
