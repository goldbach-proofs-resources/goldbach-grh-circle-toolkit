import Mathlib

/-!
# 近线分母下界

设复数 `z` 的实部不小于 1，`w` 落在以 `z` 为圆心、半径不超过 `1/4` 的闭圆盘内。
则 `w` 与 `w + 1` 都非零，并且有二次下界

  `(|z.im| + 2) ^ 2 ≤ 16 * ‖w‖ * ‖w + 1‖`.

证明思路：圆盘条件只用来给出两条一维估计。实部方向得到 `re w ≥ 3/4`，于是
`‖w‖ ≥ 3/4`、`‖w + 1‖ ≥ 7/4`，非零性一并得到；虚部方向由三角不等式得到
`|z.im| - 1/4 ≤ |w.im|`，而 `|w.im|` 同时被 `‖w‖` 与 `‖w + 1‖` 控制。
最后分 `|z.im| ≤ 1` 与 `|z.im| ≥ 1` 两支比较二次式。
-/

namespace GoldbachCircleToolkit.NearLineDenominator

/-- 圆盘条件给出的实部下界：`re w ≥ 3 / 4`。 -/
private lemma three_quarters_le_re {z w : ℂ} (hz : 1 ≤ z.re) (hdist : ‖z - w‖ ≤ 1 / 4) :
    3 / 4 ≤ w.re := by
  have hproj : |(z - w).re| ≤ ‖z - w‖ := Complex.abs_re_le_norm (z - w)
  have hsub : (z - w).re = z.re - w.re := by simp
  have hdev : |z.re - w.re| ≤ 1 / 4 := by
    calc
      |z.re - w.re| = |(z - w).re| := by rw [hsub]
      _ ≤ ‖z - w‖ := hproj
      _ ≤ 1 / 4 := hdist
  have hb := abs_le.mp hdev
  linarith [hb.1, hb.2, hz]

/-- 圆盘条件给出的虚部偏差：`|z.im - w.im| ≤ 1 / 4`。 -/
private lemma im_deviation_le {z w : ℂ} (hdist : ‖z - w‖ ≤ 1 / 4) :
    |z.im - w.im| ≤ 1 / 4 := by
  have hproj : |(z - w).im| ≤ ‖z - w‖ := Complex.abs_im_le_norm (z - w)
  have hsub : (z - w).im = z.im - w.im := by simp
  calc
    |z.im - w.im| = |(z - w).im| := by rw [hsub]
    _ ≤ ‖z - w‖ := hproj
    _ ≤ 1 / 4 := hdist

/-- 由虚部偏差反推 `|z.im| - 1 / 4 ≤ |w.im|`。 -/
private lemma im_abs_lower {z w : ℂ} (hdev : |z.im - w.im| ≤ 1 / 4) :
    |z.im| - 1 / 4 ≤ |w.im| := by
  have hsplit : |z.im| ≤ |w.im| + |z.im - w.im| := by
    calc
      |z.im| = |w.im + (z.im - w.im)| := by
        congr 1
        ring
      _ ≤ |w.im| + |z.im - w.im| := abs_add_le _ _
  linarith

/-- 实部下界转成范数下界。 -/
private lemma norm_lower_of_re {w : ℂ} (hw : 3 / 4 ≤ w.re) : 3 / 4 ≤ ‖w‖ := by
  have hproj : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have habs : |w.re| = w.re := abs_of_nonneg (by linarith)
  linarith

/-- `re w ≥ 3 / 4` 时 `w + 1` 的范数下界。 -/
private lemma norm_add_one_lower {w : ℂ} (hw : 3 / 4 ≤ w.re) : 7 / 4 ≤ ‖w + 1‖ := by
  have hproj : (w + 1).re ≤ ‖w + 1‖ := Complex.re_le_norm (w + 1)
  have hre : (w + 1).re = w.re + 1 := by simp
  linarith

/-- 范数有正下界则非零。 -/
private lemma ne_zero_of_norm_ge {x : ℂ} {c : ℝ} (hc : 0 < c) (h : c ≤ ‖x‖) : x ≠ 0 := by
  intro hx
  rw [hx, norm_zero] at h
  linarith

/-- 主定理：近线圆盘内 `w`、`w + 1` 非零，且分母乘积有二次下界。 -/
theorem near_line_denominator {z w : ℂ} {r : ℝ} (hz : 1 ≤ z.re) (hr : r ≤ 1 / 4)
    (hw : w ∈ Metric.closedBall z r) :
    w ≠ 0 ∧ w + 1 ≠ 0 ∧ (|z.im| + 2) ^ 2 ≤ 16 * ‖w‖ * ‖w + 1‖ := by
  have hdist : ‖z - w‖ ≤ 1 / 4 := by
    have hmem : dist z w ≤ r := Metric.mem_closedBall'.mp hw
    have hdist_eq : dist z w = ‖z - w‖ := Complex.dist_eq z w
    linarith
  have hwre : 3 / 4 ≤ w.re := three_quarters_le_re hz hdist
  have hnw : 3 / 4 ≤ ‖w‖ := norm_lower_of_re hwre
  have hnw1 : 7 / 4 ≤ ‖w + 1‖ := norm_add_one_lower hwre
  have hdev : |z.im - w.im| ≤ 1 / 4 := im_deviation_le hdist
  have him : |z.im| - 1 / 4 ≤ |w.im| := im_abs_lower hdev
  have hMw : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have hMw1 : |w.im| ≤ ‖w + 1‖ := by
    have hproj : |(w + 1).im| ≤ ‖w + 1‖ := Complex.abs_im_le_norm (w + 1)
    have him_eq : (w + 1).im = w.im := by simp
    rwa [him_eq] at hproj
  have hb1 : |z.im| - 1 / 4 ≤ ‖w‖ := le_trans him hMw
  have hb2 : |z.im| - 1 / 4 ≤ ‖w + 1‖ := le_trans him hMw1
  refine ⟨ne_zero_of_norm_ge (by norm_num) hnw, ne_zero_of_norm_ge (by norm_num) hnw1, ?_⟩
  generalize hM : |z.im| = M at hb1 hb2 ⊢
  have hMn : 0 ≤ M := by
    have := abs_nonneg z.im
    linarith
  rcases le_total M 1 with hle | hge
  · have hsq : (M + 2) ^ 2 ≤ 9 := by
      have h1 : M - 1 ≤ 0 := by linarith
      have h2 : 0 ≤ M + 5 := by linarith
      have h3 := mul_nonpos_of_nonpos_of_nonneg h1 h2
      nlinarith [h3]
    have hprod : (3 / 4 : ℝ) * (7 / 4) ≤ ‖w‖ * ‖w + 1‖ :=
      mul_le_mul hnw hnw1 (by norm_num) (Complex.norm_nonneg w)
    have hrhs : (9 : ℝ) ≤ 16 * (‖w‖ * ‖w + 1‖) := by nlinarith [hprod]
    nlinarith [hsq, hrhs]
  · have hquarter : 0 ≤ M - 1 / 4 := by linarith
    have hprod : (M - 1 / 4) * (M - 1 / 4) ≤ ‖w‖ * ‖w + 1‖ :=
      mul_le_mul hb1 hb2 hquarter (Complex.norm_nonneg w)
    have hprod16 : 16 * (M - 1 / 4) ^ 2 ≤ 16 * (‖w‖ * ‖w + 1‖) := by nlinarith [hprod]
    have hkey : (M + 2) ^ 2 ≤ 16 * (M - 1 / 4) ^ 2 := by
      have h1 : 0 ≤ M - 1 := by linarith
      have h2 : 0 ≤ 5 * M + 1 := by linarith
      have h3 : 0 ≤ 3 * (5 * M + 1) * (M - 1) := by nlinarith [mul_nonneg h2 h1]
      have h4 : 3 * (5 * M + 1) * (M - 1) = 16 * (M - 1 / 4) ^ 2 - (M + 2) ^ 2 := by ring
      linarith
    nlinarith [hkey, hprod16]

end GoldbachCircleToolkit.NearLineDenominator
