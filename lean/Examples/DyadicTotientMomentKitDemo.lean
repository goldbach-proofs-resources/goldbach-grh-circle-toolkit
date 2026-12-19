/-
Copyright (c) 2026 ftxj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.DyadicTotientMomentKit

namespace GoldbachCircleToolkitExamples.DyadicTotientMoment

open Finset GoldbachCircleToolkit.DyadicTotientMoment

/-- The order of two modulo seven is three. For every center, at most one sign
can contribute multiples of seven, even if we use an arbitrarily long window. -/
theorem modSevenDemo (n len : ℕ) :
    (hits n len 7 false).card + (hits n len 7 true).card ≤ (len - 1) / 3 + 1 := by
  have h7 : period 7 = 3 := by
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    unfold period
    exact orderOf_eq_prime_iff.mpr (by decide)
  have ho : Odd (period 7) := by rw [h7]; exact ⟨1, rfl⟩
  simpa only [h7] using combined_count n len 7 ⟨3, rfl⟩ (by decide) ho

/-- The proportion of shifts with totient ratio at least `T > 0` is bounded
by an absolute constant times `1 / T²`, uniformly in the center. -/
theorem largeRatioDemo :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 4 ≤ n → ∀ T : ℝ, 0 < T →
      (((window n).filter fun i => T ≤ ratio (target n i)).card : ℝ) * T ^ 2 ≤
        C * ((window n).card : ℝ) := by
  obtain ⟨C, hC, bound⟩ := totient_second_moment
  refine ⟨C, hC, ?_⟩
  intro n hn T hT
  let large := (window n).filter fun i => T ≤ ratio (target n i)
  calc
    _ = ∑ _i ∈ large, T ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ large, ratio (target n i) ^ 2 :=
      sum_le_sum fun _ hi => pow_le_pow_left₀ hT.le (mem_filter.mp hi).2 _
    _ ≤ ∑ i ∈ window n, ratio (target n i) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ ≤ _ := bound n hn

end GoldbachCircleToolkitExamples.DyadicTotientMoment
