/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.NestedSpectralSweepKit

/-! Two directions of weight nine have unit error. A third, of weight one,
has error nineteen. The mean-error guarantee forces the sweep to retain exactly
the two tied directions. -/

open Finset

namespace GoldbachCircleToolkit.NestedSpectralSweep

private noncomputable def weight (i : ℕ) : ℝ := if i = 2 then 1 else 9
private noncomputable def rate (i : ℕ) : ℝ := if i = 2 then 19 else 1

/-- The recovered threshold is nine and the retained mass is eighteen. -/
theorem tiedDirectionsDemo :
    ∃ t : ℝ, t = 9 ∧ ({0, 1, 2} : Finset ℕ).filter (fun i => t ≤ weight i) = {0, 1} ∧
      (∑ i ∈ ({0, 1, 2} : Finset ℕ) with t ≤ weight i, weight i) = 18 := by
  obtain ⟨t, ht, _, _, _, _, herr⟩ :=
    exists_threshold ({0, 1, 2} : Finset ℕ) weight rate (z := 9) (M := 19) (E := 37)
      (fun i _ => by unfold weight; split <;> norm_num)
      (fun i _ => by unfold weight; split <;> norm_num)
      (fun i _ => by unfold rate; split <;> norm_num)
      (by norm_num) (by norm_num [sum_insert, weight])
      (by norm_num [sum_insert, weight, rate])
  have ht' : t = 9 ∨ t = 1 := by
    simpa [weight] using ht
  rcases ht' with rfl | rfl
  · refine ⟨9, rfl, ?_, ?_⟩ <;> rw [filter_insert, filter_insert, filter_singleton] <;>
      norm_num [weight, sum_insert]
  · rw [filter_insert, filter_insert, filter_singleton] at herr
    norm_num [weight, rate, sum_insert] at herr

end GoldbachCircleToolkit.NestedSpectralSweep
