import GoldbachCircleToolkit.ShortAPDiscrepancyKit

open Finset GoldbachCircleToolkit.ShortAP

/-- On the whole interval a sign colouring has a progression of large discrepancy.
There is no need to intersect the progression with the support a second time. -/
theorem shortAPDiscrepancyKitDemo {n : ℕ} (hn : 1 ≤ n) (v : ℕ → ℝ)
    (hv : ∀ i ≤ n, |v i| = 1) :
    ∃ l u q r : ℕ, l ≤ u ∧ u ≤ n ∧ 0 < q ∧ q < 2 * (Nat.sqrt n + 1) ∧ r < q ∧
      (n : ℝ) + 1 ≤ 20 * Real.sqrt n * (∑ i ∈ clipped l u q r, v i) ^ 2 := by
  obtain ⟨l, u, q, r, hlu, hu, hq, hstep, hr, h⟩ :=
    exists_discrepancy (E := range (n + 1)) (v := v) hn (Finset.Subset.refl _)
      (fun i hi => hv i (Nat.le_of_lt_succ (mem_range.mp hi)))
  have hs : clipped l u q r ⊆ range (n + 1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp (mem_filter.mp hi).1).2.trans hu))
  refine ⟨l, u, q, r, hlu, hu, hq, hstep, hr, ?_⟩
  rw [inter_eq_right.mpr hs, card_range] at h
  push_cast at h
  exact h
