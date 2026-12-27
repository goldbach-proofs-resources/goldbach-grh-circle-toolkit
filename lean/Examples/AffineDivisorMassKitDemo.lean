import GoldbachCircleToolkit.AffineDivisorMassKit

/-! End-to-end interval, obstruction, nonunit, and moving-weight examples. -/

open Finset
open scoped BigOperators Classical
open GoldbachCircleToolkit.AffineDivisorMass

namespace GoldbachCircleToolkit.AffineDivisorMassDemo

theorem insoluble_congruence : hits 6 5 10 100 120 = ∅ := by
  exact hits_eq_empty_of_not_dvd 6 5 10 100 120 (by decide)

theorem nonunit_actual_count : (hits 6 8 10 100 120).card = 4 := by decide

theorem nonunit_budget : budget 6 8 10 100 120 = 5 := by decide

theorem ignoring_gcd_is_invalid : ¬(hits 6 8 10 100 120).card ≤ (120-100)/10+1 := by
  rw [nonunit_actual_count]
  decide

theorem local_window_budget : budget 1 7 37 100 120 = 1 := by decide

theorem empty_window_budget : budget 6 8 10 120 100 = 0 := by decide

theorem moving_joint_weights (A B L U : ℕ) (I D : Finset ℕ)
    (cut : ℕ → ℕ) (keep : ℕ → ℕ → Prop) (c : ℕ → ℕ → ℂ) (w : ℕ → ℝ)
    (hI : I ⊆ Ioc L U) (hD : ∀ d ∈ D, 0 < d) (hw : ∀ d ∈ D, 0 ≤ w d)
    (hc : ∀ q ∈ I, ∀ d ∈ D, ‖c q d‖ ≤ w d) :
    ‖∑ q ∈ I, ∑ d ∈ D,
      if d ≤ cut q ∧ keep q d ∧ Nat.ModEq d (A*q) B then c q d else 0‖ ≤
        ∑ d ∈ D, w d*(budget A B d L U : ℝ) := by
  apply norm_sum_le_budget A B L U I D _ w hI hD hw
  · intro q hq d hd
    split_ifs
    · exact hc q hq d hd
    · rw [norm_zero]
      exact hw d hd
  · intro q _hq d _hd hne
    by_cases hh : d ≤ cut q ∧ keep q d ∧ Nat.ModEq d (A*q) B
    · exact hh.2.2
    · exact False.elim (hne (ite_eq_right hh))

end GoldbachCircleToolkit.AffineDivisorMassDemo
