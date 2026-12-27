/- Copyright (c) 2026 YueNing0327. Released under Apache-2.0. -/
import GoldbachCircleToolkit.RosserFirstFailureKit

namespace GoldbachCircleToolkitExamples.RosserFirstFailure

open GoldbachCircleToolkit.RosserFirstFailure

/-- At the exact cutoff 5 * 3^3 = 135 the pair is dropped. Its suffix is
    empty, so restoring that leaf repairs a negative lower sum. -/
theorem strictCutoffDemo :
    lower 15 135 [5, 3] = -1 ∧
    leaves 15 135 [5, 3] (fun _ _ r => clean 15 r) = 1 := by
  have h : lower 15 135 [5, 3] = -1 := by
    norm_num [lower, walk]
  refine ⟨h, ?_⟩
  have e := exact_remainder 15 135 [5, 3]
  rw [h] at e
  have hc : clean 15 [5, 3] = 0 := by norm_num [clean]
  linarith

/-- Use the first-order inclusion-exclusion bound on each stopped suffix:
    pay once for the leaf and subtract once for every remaining divisor hit.
    The two prices can differ, even when a suffix has multiple hits. -/
theorem firstOrderDemo (n : ℕ) (D : ℝ) (ps : List ℕ) (L F Q : ℝ)
    (hL : 0 ≤ L) (hF : F ≤ L) (hQ : L ≤ Q) :
    L * lower n D ps + F * leaves n D ps (fun _ _ _ => 1) -
      Q * leaves n D ps (fun _ _ r => ((r.filter (fun p => decide (p ∣ n))).length : ℝ)) ≤
      L * clean n ps := by
  refine signed_leaf_transfer n D ps L F Q _ _ hL hF hQ
    (fun _ _ _ => zero_le_one) (fun _ _ _ => Nat.cast_nonneg _) ?_
  intro _ _ r
  rw [clean_indicator]
  split
  · exact sub_le_self _ (Nat.cast_nonneg _)
  · rename_i h
    obtain ⟨p, hp⟩ := not_forall.mp h
    have hmem : p ∈ r.filter (fun q => decide (q ∣ n)) := by
      simpa only [List.mem_filter, decide_eq_true_eq, not_imp, not_not] using hp
    have hlen : 1 ≤ (r.filter (fun q => decide (q ∣ n))).length :=
      List.length_pos_of_mem hmem
    rw [sub_nonpos]
    exact_mod_cast hlen

end GoldbachCircleToolkitExamples.RosserFirstFailure
