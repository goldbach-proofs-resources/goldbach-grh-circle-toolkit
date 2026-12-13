/-
Copyright (c) 2026 han-gong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.Gap2DCubicCountingKit

/-!
# Demo: 1D AP & 2D GAP Cubic Counting, Doubling Preimage, and Quantitative Moment Barriers

End-to-end instantiations of `GoldbachCircleToolkit.Gap2DCubicCounting`:

* `apCubesRangeDemo`: invokes `ap_cubes_range_card_le` at `ε = 1/10`;
* `gap2DCubesSqrtDemo`: invokes `gap2d_cubes_sqrt_bound` at `ε = 1/10`;
* `doublingPureCubeDemo`: invokes `doubling_cubic_preimage_bound` on `P(X) = X^3` at `ε = 1/10`;
* `gap2DCubesDiffsEquivDemo`: uses `gap2d_cubes_iff_diffs` to transfer a hypothetical
  power-saving bound past `M^(1/2)` between pure cubes and cube differences in 2D GAPs;
* `metaBarrierFullIntervalCubeDemo`: invokes `meta_barrier_c2_full_interval_lower` on `P(X) = X^3`.
-/

open Finset
open GoldbachCircleToolkit.Gap2DCubicCounting

/-- End-to-end 1D arithmetic-progression cube count bound at `ε = 1/10`. -/
theorem apCubesRangeDemo :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ q : ℕ, 1 ≤ q → q ≤ M ^ 2 → ∀ c : ℤ,
      (((Icc 1 M).filter fun n : ℕ =>
        ∃ t ∈ Finset.range M, (n : ℤ) ^ 3 = c + (q : ℤ) * (t : ℤ)).card : ℝ) ≤
        C * (M : ℝ) ^ ((1 / 3 : ℝ) + (1 / 10 : ℝ)) :=
  ap_cubes_range_card_le (1 / 10) (by norm_num)

/-- End-to-end 2D GAP cubic intersection `M^(1/2 + 1/10)` bound. -/
theorem gap2DCubesSqrtDemo :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ L1 L2 : ℕ, 1 ≤ L1 → 1 ≤ L2 → L1 * L2 ≤ M →
      ∀ c q1 q2 : ℤ, 1 ≤ q1.natAbs → q1.natAbs ≤ M ^ 3 →
        1 ≤ q2.natAbs → q2.natAbs ≤ M ^ 3 →
      (((Icc 1 M).filter fun n : ℕ => (n : ℤ) ^ 3 ∈ gap2D c q1 q2 L1 L2).card : ℝ) ≤
        C * (M : ℝ) ^ ((1 / 2 : ℝ) + (1 / 10 : ℝ)) :=
  gap2d_cubes_sqrt_bound (1 / 10) (by norm_num)

/-- End-to-end `I_4` doubling cubic preimage bound for `P(X) = X^3` at `ε = 1/10`. -/
theorem doublingPureCubeDemo :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ G : Finset ℤ, ∀ K : ℝ, 0 ≤ K →
      ((((G ×ˢ G).image fun p => p.1 + p.2).card : ℝ) ≤ K * (M : ℝ)) →
      (((Icc 1 M).filter fun n : ℕ => (Polynomial.X ^ 3 : Polynomial ℤ).eval (n : ℤ) ∈ G).card : ℝ) ≤
        C * K ^ (1 / 2 : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) + (1 / 10 : ℝ)) :=
  doubling_cubic_preimage_bound (Polynomial.X ^ 3) (Polynomial.natDegree_X_pow 3) (1 / 10) (by norm_num)

/-- Equivalence transfer between 2D GAP pure-cube and cube-difference power savings. -/
theorem gap2DCubesDiffsEquivDemo :
    Gap2DCubicPowerSaving ↔ Gap2DCubeDiffPowerSaving :=
  gap2d_cubes_iff_diffs

/-- Full-interval eighth-moment lower bound `c * M^5` for `P(X) = X^3`. -/
theorem metaBarrierFullIntervalCubeDemo :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 2 ≤ M →
      c * (M : ℝ) ^ 5 ≤
        ∫ t in (0 : ℝ)..1,
          ‖∑ n ∈ Icc 1 M, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((Polynomial.X ^ 3 : Polynomial ℤ).eval (n : ℤ) : ℤ) : ℂ) * (t : ℂ))‖ ^ 8 :=
  meta_barrier_c2_full_interval_lower (Polynomial.X ^ 3) (Polynomial.natDegree_X_pow 3)
