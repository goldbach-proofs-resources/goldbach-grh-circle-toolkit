import Mathlib
import GoldbachCircleToolkit.GammaStripLowerKit

open GoldbachCircleToolkit

/-- 具体条带 `1 <= Re z <= 2`、`|Im z| <= 3` 上 `Γ` 的正下界。
这条条带完全落在右半平面，因此不可能碰到极点 `0, -1, -2, ...`。 -/
theorem gammaStripLowerDemo :
    ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → |z.im| ≤ 3 → d ≤ ‖Complex.Gamma z‖ := by
  have h_away : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → |z.im| ≤ 3 → ∀ n : ℕ, z ≠ -n := by
    intro z h1 h2 h3 n hz
    have hre : (-(n : ℂ)).re = -(n : ℝ) := by simp
    have h1' : (1 : ℝ) ≤ (-(n : ℂ)).re := by rw [← hz]; exact h1
    rw [hre] at h1'
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  exact Gamma_norm_ge_on_compact (a := 1) (b := 2) (R := 3)
    (by norm_num) (by norm_num) h_away

/-- 同一区域上模平方形式：`Gamma_normSq_ge_on_compact` 的下界是模形式下界的平方。 -/
theorem gammaStripLowerDemo_normSq :
    ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → |z.im| ≤ 3 →
      d ≤ Complex.normSq (Complex.Gamma z) := by
  have h_away : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → |z.im| ≤ 3 → ∀ n : ℕ, z ≠ -n := by
    intro z h1 h2 h3 n hz
    have hre : (-(n : ℂ)).re = -(n : ℝ) := by simp
    have h1' : (1 : ℝ) ≤ (-(n : ℂ)).re := by rw [← hz]; exact h1
    rw [hre] at h1'
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  exact Gamma_normSq_ge_on_compact (a := 1) (b := 2) (R := 3)
    (by norm_num) (by norm_num) h_away

/-- 下界与上界并存：同一条带上既压得住上界（`GammaStripDecayKit`），又有正下界。
这里只用本模块，展示下界可当 `d > 0` 的显式常数取出。 -/
theorem gammaStripLowerDemo_pos (z : ℂ) (h1 : 1 ≤ z.re) (h2 : z.re ≤ 2) (h3 : |z.im| ≤ 3) :
    ∃ d : ℝ, 0 < d ∧ d ≤ ‖Complex.Gamma z‖ := by
  obtain ⟨d, hd, hle⟩ := gammaStripLowerDemo
  exact ⟨d, hd, hle z h1 h2 h3⟩
