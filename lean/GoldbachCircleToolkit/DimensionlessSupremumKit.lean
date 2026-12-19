/-
Copyright (c) 2026 goldbach-desk contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 toolkit for two dimensionless facts used when bounding
the error term of the reciprocal stationary-phase (van der Corput B-process) expansion:

1. rpow/sqrt bridges on `ℝ≥0`:  `x * √x = x^(3/2)` and its monotone / quotient forms.
   Mathlib has `Real.rpow` and `Real.sqrt` but no direct bridge between `x * √x`
   and `x^(3/2)`.
2. Supremum bounds for the dimensionless error profile
   `g t = (√t + 2√2) * (1 + log (6 + t)) / (1 + t)` on `t > 0`:
   a rational upper bound `g t ≤ 25/3` with about 2.2 percent slack, and an independent crude bound `g t ≤ 10`.

Both bounds are proved independently, so a consumer can trade certificate size
against constant quality. `25/3` is a rational upper bound with about 2.2 percent
slack: the one-sided limit is `g (0+) = 2 * sqrt 2 * (1 + log 6)`, roughly 7.8963, and the
supremum is attained in the interior, roughly 8.1504 at `t` near 0.0334 (see the docstrings
on the two theorems below). The crude `10` has slack roughly a factor 1.2 and is far shorter
to check.

Depends ONLY on Mathlib (zero external assumptions; standard kernel foundations).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib

namespace GoldbachCircleToolkit

/-- `x * sqrt x = x^(3/2)` 对 `x ≥ 0`。

这是 `ZetaZeroDensityFoundation.mul_sqrt_eq_rpow_three_halves`（在
`ZetaGlobalZerosGrowthKit.lean`）的**严格推广**：那条要求 `0 < u`，本条允许 `x = 0`
（此时两边都是 `0`）。取名不同的原因是定义域不同，而不是重述。 -/
theorem mul_sqrt_eq_rpow {x : ℝ} (hx : 0 ≤ x) : x * Real.sqrt x = x ^ (3/2 : ℝ) := by
  rcases lt_or_eq_of_le hx with h | h
  · calc x * Real.sqrt x = x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = x ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add h 1 (1 / 2)).symm
      _ = x ^ (3 / 2 : ℝ) := by norm_num
  · subst h
    norm_num

/-- `s * sqrt s ≤ t * sqrt t` 对 `0 ≤ s ≤ t`（`x ↦ x sqrt x` 单调）。

与 `MajorArcGRH.sqrt_le_two_mul`（在 `MajorArcSingular.lean`）形状相近但不同：
那条给的是 `sqrt t ≤ 2 * sqrt s` 型的**两点比较**，本条给的是 `x * sqrt x` 的**单调性**。 -/
theorem mul_sqrt_le_mul_sqrt {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    s * Real.sqrt s ≤ t * Real.sqrt t := by
  rw [mul_sqrt_eq_rpow hs, mul_sqrt_eq_rpow (le_trans hs hst)]
  exact Real.rpow_le_rpow hs hst (by norm_num)

/-- 比值形式：`(t√t)/(s√s) = (t/s)^(3/2)` 对 `0 < s`、`0 ≤ t`。-/
theorem mul_sqrt_div_mul_sqrt {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    (t * Real.sqrt t) / (s * Real.sqrt s) = (t / s) ^ (3/2 : ℝ) := by
  rw [mul_sqrt_eq_rpow ht, mul_sqrt_eq_rpow hs.le, ← Real.div_rpow ht hs.le]

/-!
# 单变量上确界：`hstat` 形状的粗界

`(√t + 2√2)(1+log(6+t))/(1+t)` 在 `t > 0` 上的数值上确界约 8.1504，取到点 `t ≈ 0.0334`；
本文件给出机器验证的上界 `25/3`（余量约百分之二）。

路线：换元 `u = √t`（即 `t = u²`），按 `u ≤ 2` 与 `2 ≤ u` 分段。

* 左段（`u ≤ 2`）：由对数凹性 `log(1 + x) ≤ x` 把 `log(6+t)` 压成 `log 6 + t/6`，
  再用 `log 6 ≤ 1.83`（由 `3 log 2 - log(4/3)` 夹出），只剩下一个三次多项式不等式。
* 右段（`u ≥ 2`）：`log(6+t) ≤ log 6 + log(1+t) ≤ log 6 + log(5/4) + log(u²)`，
  再用 `log(u²) = 2 log u ≤ 2u - 2`，于是只剩常数乘 `(2u² + u)/(1+u²)`。
-/

/-- `√2` 的数值上界。 -/
private lemma hstat_sqrt_two_le : Real.sqrt 2 ≤ 1.4143 :=
  (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)

/-- `log 6 ≤ 1.83`：由恒等式 `log 6 = 3 log 2 - log(4/3)` 夹出。 -/
private lemma hstat_log_six_le : Real.log 6 ≤ 1.83 := by
  have hmul : Real.log 8 = Real.log 6 + Real.log (4 / 3) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hpow : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hinv : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    norm_num at h
    linarith
  linarith [Real.log_two_lt_d9]

/-- 对数凹性：`log(6 + x) ≤ log 6 + x/6`。 -/
private lemma hstat_log_six_add (x : ℝ) (hx : 0 ≤ x) :
    Real.log (6 + x) ≤ Real.log 6 + x / 6 := by
  have hmul : Real.log (6 + x) = Real.log 6 + Real.log (1 + x / 6) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    field_simp
  rw [hmul]
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + x / 6 by positivity)
  linarith

/-- 单变量上确界：`t > 0` 时 `(√t + 2√2)(1+log(6+t))/(1+t) ≤ 25/3`。
    数值上确界 8.1504，`25/3 = 8.3333`，余量约百分之二。 -/
theorem hstat_sup_bound {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t + 2 * Real.sqrt 2) * (1 + Real.log (6 + t)) / (1 + t) ≤ 25 / 3 := by
  set u := Real.sqrt t with hu_def
  have hu_pos : 0 < u := by
    rw [hu_def]
    exact Real.sqrt_pos.mpr ht
  have hu_sq : u * u = t := by
    rw [hu_def]
    exact Real.mul_self_sqrt ht.le
  rw [← hu_sq]
  have hden : (0 : ℝ) < 1 + u * u := by nlinarith [sq_nonneg u]
  have hsq0 : (0 : ℝ) ≤ u * u := by linarith
  by_cases h2 : u ≤ 2
  · -- 左段：`u ≤ 2`
    have hlog : 1 + Real.log (6 + u * u) ≤ 2.83 + u * u / 6 := by
      have h := hstat_log_six_add (u * u) hsq0
      linarith [h, hstat_log_six_le]
    have hfac0 : (0 : ℝ) ≤ u + 2 * Real.sqrt 2 := by positivity
    have h1 : (u + 2 * Real.sqrt 2) * (1 + Real.log (6 + u * u))
        ≤ (u + 2 * Real.sqrt 2) * (2.83 + u * u / 6) :=
      mul_le_mul_of_nonneg_left hlog hfac0
    have h2' : (u + 2 * Real.sqrt 2) * (2.83 + u * u / 6)
        ≤ (u + 2 * 1.4143) * (2.83 + u * u / 6) :=
      mul_le_mul_of_nonneg_right (by linarith [hstat_sqrt_two_le]) (by positivity)
    have hcube : u ^ 3 ≤ 2 * u ^ 2 := by
      have hsq : (0 : ℝ) ≤ u * u := hsq0
      have hle : (0 : ℝ) ≤ 2 - u := by linarith
      have h := mul_nonneg hsq hle
      nlinarith [h]
    have h3 : (u + 2 * 1.4143) * (2.83 + u * u / 6) ≤ 25 / 3 * (1 + u * u) := by
      nlinarith [hcube, sq_nonneg (u - 0.19)]
    have hmain : (u + 2 * Real.sqrt 2) * (1 + Real.log (6 + u * u))
        ≤ 25 / 3 * (1 + u * u) := le_trans h1 (le_trans h2' h3)
    rw [div_le_iff₀ hden]
    exact hmain
  · -- 右段：`u ≥ 2`
    have hu2 : 2 ≤ u := by linarith
    have hsq4 : 4 ≤ u * u := by nlinarith [sq_nonneg (u - 2)]
    have hsum : u + 2 * Real.sqrt 2 ≤ 2.4143 * u := by
      have hv : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      have h1 : 2 * Real.sqrt 2 ≤ u * Real.sqrt 2 := mul_le_mul_of_nonneg_right hu2 hv
      have h2' : u * Real.sqrt 2 ≤ u * 1.4143 :=
        mul_le_mul_of_nonneg_left hstat_sqrt_two_le (le_of_lt hu_pos)
      linarith [h1, h2']
    have hlogB : 1 + Real.log (6 + u * u) ≤ 1.08 + 2 * u := by
      have hle1 : Real.log (6 + u * u) ≤ Real.log 6 + Real.log (1 + u * u) := by
        have h := Real.log_le_log (x := 6 + u * u) (y := 6 * (1 + u * u))
          (by linarith) (by nlinarith [hsq0])
        rw [Real.log_mul (by norm_num) (by positivity)] at h
        exact h
      have hle2 : Real.log (1 + u * u) ≤ Real.log (5 / 4) + Real.log (u * u) := by
        have h := Real.log_le_log (x := 1 + u * u) (y := 5 / 4 * (u * u))
          (by linarith) (by nlinarith [hsq4])
        rw [Real.log_mul (by norm_num) (by positivity)] at h
        exact h
      have h54 : Real.log (5 / 4) ≤ 1 / 4 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
        linarith
      have hpow : Real.log (u ^ 2) = 2 * Real.log u := by
        rw [Real.log_pow]
        norm_num
      have hlogu : Real.log (u * u) ≤ 2 * u - 2 := by
        have h := Real.log_le_sub_one_of_pos hu_pos
        have hsq : u * u = u ^ 2 := by ring
        rw [hsq, hpow]
        linarith
      linarith [hstat_log_six_le, hle1, hle2, h54, hlogu]
    have hlogpos : (0 : ℝ) ≤ 1 + Real.log (6 + u * u) := by
      have h : (0 : ℝ) < Real.log (6 + u * u) := Real.log_pos (by nlinarith [hsq0])
      linarith
    have hB0 : (0 : ℝ) ≤ 2.4143 * u := by linarith
    have s1 : (u + 2 * Real.sqrt 2) * (1 + Real.log (6 + u * u))
        ≤ 2.4143 * u * (1 + Real.log (6 + u * u)) :=
      mul_le_mul_of_nonneg_right hsum hlogpos
    have s2 : 2.4143 * u * (1 + Real.log (6 + u * u))
        ≤ 2.4143 * u * (1.08 + 2 * u) := mul_le_mul_of_nonneg_left hlogB hB0
    have hfin : 2.4143 * u * (1.08 + 2 * u) ≤ 25 / 3 * (1 + u * u) := by
      nlinarith [sq_nonneg (u - 1)]
    have hmain : (u + 2 * Real.sqrt 2) * (1 + Real.log (6 + u * u))
        ≤ 25 / 3 * (1 + u * u) := le_trans (le_trans s1 s2) hfin
    rw [div_le_iff₀ hden]
    exact hmain

/-!
粗版上确界：`t > 0` 时 `(√t + 2√2)(1+log(6+t))/(1+t) ≤ 10`。

真值上确界约 8.1504，本文件故意用粗界（`10`，余量约百分之二十二）换简单的证明。
全程不引入导数：只有两条初等粗界

* `2√2 ≤ 3`、`√2 ≤ 3/2`（平方即可）；
* `log x ≤ 2√x - 2`（`x ≥ 1`，由 `log(√x) ≤ √x - 1` 得到）；
* `log 7 ≤ 2`、`log 10 ≤ 3`（由 `Real.exp_one_gt_d9` 平方、立方得到）。

换元 `u = √t` 后按 `u ≤ 1`、`1 ≤ u ≤ 2`、`2 ≤ u` 三段，每段只剩一个有理不等式，
`nlinarith` 用配方直接收尾。
-/

private lemma hstat_crude_exp_two_gt_seven : (7 : ℝ) < Real.exp 2 := by
  have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  rw [h2]
  nlinarith

private lemma hstat_crude_exp_three_gt_ten : (10 : ℝ) < Real.exp 3 := by
  have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.exp_add]
  rw [h3]
  have h2 : (7 : ℝ) < Real.exp 2 := hstat_crude_exp_two_gt_seven
  nlinarith

private lemma hstat_crude_log_seven_le : Real.log 7 ≤ 2 :=
  (Real.log_le_iff_le_exp (by norm_num)).mpr hstat_crude_exp_two_gt_seven.le

private lemma hstat_crude_log_ten_le : Real.log 10 ≤ 3 :=
  (Real.log_le_iff_le_exp (by norm_num)).mpr hstat_crude_exp_three_gt_ten.le

private lemma hstat_crude_log_le_two_sqrt (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ≤ 2 * Real.sqrt x - 2 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hs : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx0.le
  linarith

private lemma hstat_crude_sqrt_two_le : Real.sqrt 2 ≤ 3 / 2 := by
  rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  norm_num

/-- 粗版上确界：`t > 0` 时 `(√t + 2√2)(1+log(6+t))/(1+t) ≤ 10`。
    真值上确界 8.15，所以 `10` 有百分之二十二的余量——故意用粗界换容易证。 -/
theorem hstat_sup_crude {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t + 2 * Real.sqrt 2) * (1 + Real.log (6 + t)) / (1 + t) ≤ 10 := by
  set u := Real.sqrt t with hu_def
  have hu_pos : 0 < u := Real.sqrt_pos.mpr ht
  have hu_sq : u * u = t := Real.mul_self_sqrt ht.le
  have hu0 : (0 : ℝ) ≤ u := hu_pos.le
  have hsq0 : (0 : ℝ) ≤ u * u := by nlinarith
  have hden : (0 : ℝ) < 1 + u * u := by nlinarith
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := hstat_crude_sqrt_two_le
  rw [← hu_sq]
  rw [div_le_iff₀ hden]
  rcases le_or_gt u 1 with hle1 | hgt1
  · -- 段一：`u ≤ 1`，此时 `log(6+u²) ≤ log 7 ≤ 2`，`2√2 ≤ 3` 化作纯有理式
    have h6 : (0 : ℝ) < 6 + u * u := by nlinarith
    have hlog : 1 + Real.log (6 + u * u) ≤ 3 := by
      have hle : Real.log (6 + u * u) ≤ Real.log 7 := Real.log_le_log h6 (by nlinarith)
      linarith [hstat_crude_log_seven_le]
    have hlog0 : (0 : ℝ) ≤ 1 + Real.log (6 + u * u) := by
      have hp : (0 : ℝ) < Real.log (6 + u * u) := Real.log_pos (by nlinarith)
      linarith
    have hsum : u + 2 * Real.sqrt 2 ≤ u + 3 := by linarith
    have hsum0 : (0 : ℝ) ≤ u + 3 := by linarith
    have hmul : (u + 2 * Real.sqrt 2) * (1 + Real.log (6 + u * u)) ≤ (u + 3) * 3 :=
      mul_le_mul hsum hlog hlog0 hsum0
    have hfin : (u + 3) * 3 ≤ 10 * (1 + u * u) := by nlinarith [sq_nonneg (u - 3 / 20)]
    linarith
  · rcases le_or_gt u 2 with hle2 | hgt2
    · -- 段二：`1 ≤ u ≤ 2`，此时 `log(6+u²) ≤ log 10 ≤ 3`，`u + 2√2 ≤ 5`
      have hu1 : (1 : ℝ) ≤ u := le_of_lt hgt1
      have h6 : (0 : ℝ) < 6 + u * u := by nlinarith
      have hlog : 1 + Real.log (6 + u * u) ≤ 4 := by
        have hle : Real.log (6 + u * u) ≤ Real.log 10 := Real.log_le_log h6 (by nlinarith)
        linarith [hstat_crude_log_ten_le]
      have hlog0 : (0 : ℝ) ≤ 1 + Real.log (6 + u * u) := by
        have hp : (0 : ℝ) < Real.log (6 + u * u) := Real.log_pos (by nlinarith)
        linarith
      have hsum : u + 2 * Real.sqrt 2 ≤ 5 := by linarith
      have hmul : (u + 2 * Real.sqrt 2) * (1 + Real.log (6 + u * u)) ≤ 5 * 4 :=
        mul_le_mul hsum hlog hlog0 (by norm_num)
      have hfin : (5 : ℝ) * 4 ≤ 10 * (1 + u * u) := by nlinarith
      linarith
    · -- 段三：`2 ≤ u`，用 `log x ≤ 2√x - 2` 与 `√(6+u²) ≤ u + 5/2`，
      -- 于是 `1 + log(6+u²) ≤ 2u + 4`，再配 `√t ≤ t/2` 的等价形式
      have hu2 : (2 : ℝ) ≤ u := le_of_lt hgt2
      have h6 : (1 : ℝ) ≤ 6 + u * u := by nlinarith
      have hlog : 1 + Real.log (6 + u * u) ≤ 2 * u + 4 := by
        have h1 : Real.log (6 + u * u) ≤ 2 * Real.sqrt (6 + u * u) - 2 :=
          hstat_crude_log_le_two_sqrt (6 + u * u) h6
        have h2 : Real.sqrt (6 + u * u) ≤ u + 5 / 2 := by
          rw [Real.sqrt_le_left (by linarith : (0 : ℝ) ≤ u + 5 / 2)]
          nlinarith
        linarith
      have hlog0 : (0 : ℝ) ≤ 1 + Real.log (6 + u * u) := by
        have hp : (0 : ℝ) < Real.log (6 + u * u) := Real.log_pos (by linarith)
        linarith
      have hsum : u + 2 * Real.sqrt 2 ≤ u + 3 := by linarith
      have hsum0 : (0 : ℝ) ≤ u + 3 := by linarith
      have hmul : (u + 2 * Real.sqrt 2) * (1 + Real.log (6 + u * u)) ≤ (u + 3) * (2 * u + 4) :=
        mul_le_mul hsum hlog hlog0 hsum0
      have hfin : (u + 3) * (2 * u + 4) ≤ 10 * (1 + u * u) := by
        have hkey : (0 : ℝ) ≤ (u - 2) * (8 * u + 6) :=
          mul_nonneg (by linarith) (by nlinarith)
        nlinarith
      linarith

end GoldbachCircleToolkit
