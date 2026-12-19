/- Copyright (c) 2026 the goldbach-grh-circle-toolkit contributors. Released under Apache-2.0. -/
import Mathlib
import GoldbachCircleToolkit.PolynomialSectorGrowthKit

/-!
# 多项式在格点扇形上的原始展开与条带计数

面向「多项式在自然数格点扇形上诱导单射 / 双射」这类计数论证的两族工具。

* **原始展开（`strip_raw_*`）**：设 `Q = sliceOne (homogeneousComponent d f)` 在 `r` 处有
  `j` 重根，`u := n - r * m`，`t := n / m - r`。把 `f(m, n)` 按 `m` 的幂次展开到指定阶，
  并把余项统一控制成 `(Σ B_k |u|^k + C₀) * m ^ (d - k)` 的形状。共 8 个阶数：

  | 阶数 | 引理 | 条件 |
  |---|---|---|
  | `m^(d-1)` | `strip_raw_d1_gen` | `Q = (X - C r) * R`（单根） |
  | `m^(d-2)` 下界 | `strip_raw_d2_gen` | `Q = (X - C r)^2 * R`，`P₁ = (X - C r) * S₁` |
  | `m^(d-2)` 上界 | `strip_raw_d2_upper` | 同上 |
  | `m^(d-2)` 归一化 | `strip_raw_d2` | 同上，加 `φ` 下界 |
  | `m^(d-3)` 下界 | `strip_raw_d3_gen` | 同上 |
  | `m^(d-3)` 下界（`u⁴` 正号） | `strip_raw_d3_gen_pos` | `R = (X - C r)^2 * S₅`，`S₅ ≥ ε` |
  | `m^(d-3)` 下界（`u³` 正号） | `strip_raw_d3_gen_cube` | `R = (X - C r) * S₉`，`S₉ ≥ ε`，`u ≥ 0` |
  | `m^(d-4)` 下界 | `strip_raw_d4_gen` | 同 `d2` |

* **条带计数（`strip_card_le_*`）**：在扇形 `{z | z.2 ≤ α * z.1}` 上，对
  `{z | f(z) ≤ N}` 与一条带 `{z | |z.2 - r * z.1| < w}` 的交给出 `O(N ^ β)` 上界。
  条带宽度 `w` 取固定值 `η`、`K m^(1/3)`、`K √m` 或 `δ m`，指数 `β` 从 `1/(d-1)`
  到 `3/4` 不等，共 15 个宽度/条件组合。`strip_card_le_d2_far_d4` 与
  `strip_card_le_d2_pos_d4` 用几何平均 `min(a,b) ≤ √(ab)` 把 `d = 4` 的外区域计数从
  `O(N)` 降到 `O(N^(3/4))`。

辅助基础设施：`sectorLe`、`sectorInv`、`sectorInv_spec`、`exists_bound_Icc`、
`card_Icc_strip_le`、`card_strip_finset_le`、`strip_mem_bounds`、
`sum_Icc_inv_sqrt_le`、`sqrt_add_le`、`sliceOne_top_nonneg`。

本模块建立在 `GoldbachCircleToolkit.PolynomialSectorGrowthKit` 之上，复用其
`sliceOne`、`sliceOne_eval`、`eval_homogeneous_ray` 与 `eval_eq_sum_pow_mul_slice`。
公理恰为 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace GoldbachCircleToolkit.SectorStripCount

open Filter
open Finset
open MvPolynomial
open GoldbachCircleToolkit.PolynomialSectorGrowth


noncomputable def sectorInv {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ))) (n : ℕ) : ℕ × ℕ :=
  Classical.choose (hbij.surjOn (Set.mem_range.mpr ⟨n, rfl⟩))

theorem sectorInv_spec {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ))) (n : ℕ) :
    sectorInv f hbij n ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1} ∧
      MvPolynomial.eval ![((sectorInv f hbij n).1 : ℝ), ((sectorInv f hbij n).2 : ℝ)] f
        = (n : ℝ) :=
  Classical.choose_spec (hbij.surjOn (Set.mem_range.mpr ⟨n, rfl⟩))

noncomputable def sectorLe {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ))) (N : ℕ) :
    Finset (ℕ × ℕ) :=
  (Finset.range (N + 1)).image (sectorInv f hbij)

theorem strip_lower_bound_refined (f : MvPolynomial (Fin 2) ℝ)
    {r : ℝ} {j : ℕ} (hjeven : Even j) (hjd : j ≤ f.totalDegree)
    {R : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ j * R)
    (hR : 0 < R.eval r)
    (hP : 0 < (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)).eval r)
    (hd : 3 ≤ f.totalDegree) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ m n : ℕ, 1 ≤ m → (n : ℝ) ≤ α * (m : ℝ) →
        |(n : ℝ) - r * (m : ℝ)| < δ * (m : ℝ) →
        (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)).eval r / 2
            * (m : ℝ) ^ (f.totalDegree - 1)
          + R.eval r / 2 * |(n : ℝ) - r * (m : ℝ)| ^ j * (m : ℝ) ^ (f.totalDegree - j)
          - C * (m : ℝ) ^ (f.totalDegree - 2)
        ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
  set d := f.totalDegree
  set P : ℕ → Polynomial ℝ := fun i => sliceOne (MvPolynomial.homogeneousComponent i f)
  set c₁ : ℝ := (P (d - 1)).eval r
  set c₂ : ℝ := R.eval r
  have hc₁ : 0 < c₁ := hP
  have hc₂ : 0 < c₂ := hR
  obtain ⟨δ₁, hδ₁, hcont₁⟩ := Metric.continuousAt_iff.mp
    (P (d - 1)).continuous.continuousAt (ε := c₁ / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, hcont₂⟩ := Metric.continuousAt_iff.mp
    R.continuous.continuousAt (ε := c₂ / 2) (by positivity)
  set δ : ℝ := min (min δ₁ δ₂) 1
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) zero_lt_one
  have hBex : ∀ i, ∃ Bi : ℝ, 0 ≤ Bi ∧ ∀ s ∈ Set.Icc (0 : ℝ) α, |(P i).eval s| ≤ Bi := by
    intro i
    obtain ⟨Bi, hBi⟩ := isCompact_Icc.exists_bound_of_continuousOn (P i).continuous.continuousOn
    refine ⟨max Bi 0, le_max_right _ _, fun s hs => ?_⟩
    have h1 := hBi s hs
    have h2 : |(P i).eval s| ≤ Bi := by simpa [Real.norm_eq_abs] using h1
    exact le_trans h2 (le_max_left _ _)
  choose B hB0 hB using hBex
  set C : ℝ := ∑ i ∈ Finset.range (d - 1), B i
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun i _ => hB0 i)
  refine ⟨δ, C, hδ, hC0, fun m n hm hn hstrip => ?_⟩
  have hmp : (0 : ℝ) < (m : ℝ) := by positivity
  set s : ℝ := (n : ℝ) / (m : ℝ)
  have hs0 : 0 ≤ s := by positivity
  have hsα : s ≤ α := by
    simp only [s]; rw [div_le_iff₀ hmp]; linarith
  have hsr : |s - r| < δ := by
    simp only [s]
    have h1 : (n : ℝ) / (m : ℝ) - r = ((n : ℝ) - r * (m : ℝ)) / (m : ℝ) := by field_simp
    rw [h1, abs_div, abs_of_pos hmp, div_lt_iff₀ hmp]
    linarith
  have hδle₁ : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδle₂ : δ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hPnear : (P (d - 1)).eval s ≥ c₁ / 2 := by
    have h1 := hcont₁ (x := s) (by simpa [Real.dist_eq] using lt_of_lt_of_le hsr hδle₁)
    have h2 : |(P (d - 1)).eval s - c₁| < c₁ / 2 := by simpa [Real.dist_eq, c₁] using h1
    have h3 := (abs_lt.mp h2).1
    linarith
  have hRnear : R.eval s ≥ c₂ / 2 := by
    have h1 := hcont₂ (x := s) (by simpa [Real.dist_eq] using lt_of_lt_of_le hsr hδle₂)
    have h2 : |R.eval s - c₂| < c₂ / 2 := by simpa [Real.dist_eq, c₂] using h1
    have h3 := (abs_lt.mp h2).1
    linarith
  have hsplit : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f
      = (m : ℝ) ^ d * (P d).eval s + (m : ℝ) ^ (d - 1) * (P (d - 1)).eval s
        + ∑ i ∈ Finset.range (d - 1), (m : ℝ) ^ i * (P i).eval s := by
    rw [eval_eq_sum_pow_mul_slice f m n (by omega)]
    have h1 : d + 1 = (d - 1) + 1 + 1 := by omega
    have h2 : (d - 1) + 1 = d := by omega
    conv_lhs => rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [h2, s, P]
    ring
  have hQterm : (m : ℝ) ^ d * (P d).eval s
      ≥ c₂ / 2 * |(n : ℝ) - r * (m : ℝ)| ^ j * (m : ℝ) ^ (d - j) := by
    have hQ' : P d = (Polynomial.X - Polynomial.C r) ^ j * R := hQ
    have h1 : (P d).eval s = (s - r) ^ j * R.eval s := by
      rw [hQ']; simp
    rw [h1]
    have h2 : (s - r) ^ j = ((n : ℝ) - r * (m : ℝ)) ^ j / (m : ℝ) ^ j := by
      simp only [s]
      have h2a : (n : ℝ) / (m : ℝ) - r = ((n : ℝ) - r * (m : ℝ)) / (m : ℝ) := by field_simp
      rw [h2a, div_pow]
    rw [h2]
    have h3 : (m : ℝ) ^ d * (((n : ℝ) - r * (m : ℝ)) ^ j / (m : ℝ) ^ j * R.eval s)
        = ((n : ℝ) - r * (m : ℝ)) ^ j * (m : ℝ) ^ (d - j) * R.eval s := by
      have h3a : (m : ℝ) ^ d = (m : ℝ) ^ (d - j) * (m : ℝ) ^ j := by
        have : d = (d - j) + j := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h3a]
      field_simp
    rw [h3]
    have h4 : ((n : ℝ) - r * (m : ℝ)) ^ j = |(n : ℝ) - r * (m : ℝ)| ^ j := by
      rw [← abs_pow, abs_of_nonneg (Even.pow_nonneg hjeven _)]
    rw [h4]
    have h5 : 0 ≤ |(n : ℝ) - r * (m : ℝ)| ^ j * (m : ℝ) ^ (d - j) := by positivity
    have h6 := mul_le_mul_of_nonneg_left hRnear h5
    linarith
  have hPterm : (m : ℝ) ^ (d - 1) * (P (d - 1)).eval s ≥ c₁ / 2 * (m : ℝ) ^ (d - 1) := by
    have h1 : 0 ≤ (m : ℝ) ^ (d - 1) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hPnear h1
    linarith
  have hlow : -(C * (m : ℝ) ^ (d - 2))
      ≤ ∑ i ∈ Finset.range (d - 1), (m : ℝ) ^ i * (P i).eval s := by
    have h1 : |∑ i ∈ Finset.range (d - 1), (m : ℝ) ^ i * (P i).eval s|
        ≤ ∑ i ∈ Finset.range (d - 1), |(m : ℝ) ^ i * (P i).eval s| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i ∈ Finset.range (d - 1), |(m : ℝ) ^ i * (P i).eval s| ≤ C * (m : ℝ) ^ (d - 2) := by
      simp only [C]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ d - 2 := by have := Finset.mem_range.mp hi; omega
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have h3 : |(P i).eval s| ≤ B i := hB i s ⟨hs0, hsα⟩
      have h4 : (m : ℝ) ^ i ≤ (m : ℝ) ^ (d - 2) :=
        pow_le_pow_right₀ (by exact_mod_cast hm) hi'
      calc (m : ℝ) ^ i * |(P i).eval s| ≤ (m : ℝ) ^ i * B i :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ (m : ℝ) ^ (d - 2) * B i := mul_le_mul_of_nonneg_right h4 (hB0 i)
        _ = B i * (m : ℝ) ^ (d - 2) := by ring
    have h3 := (abs_le.mp (le_trans h1 h2)).1
    linarith
  linarith [hsplit, hQterm, hPterm, hlow]

theorem sum_Icc_inv_sqrt_le (M : ℕ) :
    (∑ m ∈ Finset.Icc 1 M, (1 / Real.sqrt (m : ℝ))) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hstep : 1 / Real.sqrt ((M + 1 : ℕ) : ℝ)
        ≤ 2 * (Real.sqrt ((M + 1 : ℕ) : ℝ) - Real.sqrt (M : ℝ)) := by
      set a : ℝ := Real.sqrt ((M + 1 : ℕ) : ℝ)
      set b : ℝ := Real.sqrt (M : ℝ)
      have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
      have hb : 0 ≤ b := Real.sqrt_nonneg _
      have hsq : a ^ 2 - b ^ 2 = 1 := by
        simp only [a, b]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        push_cast
        ring
      have hba : b ≤ a := Real.sqrt_le_sqrt (by push_cast; linarith)
      have hprod : (a - b) * (a + b) = 1 := by nlinarith
      have hsum : 0 < a + b := by linarith
      have hdiff : a - b = 1 / (a + b) := by
        rw [eq_div_iff (ne_of_gt hsum)]
        linarith
      have h1 : 1 / (2 * a) ≤ 1 / (a + b) :=
        one_div_le_one_div_of_le hsum (by linarith)
      have h2 : 1 / (2 * a) = (1 / a) / 2 := by ring
      have h4 : 1 / a = 1 / Real.sqrt ((M + 1 : ℕ) : ℝ) := rfl
      rw [hdiff]
      linarith
    have hmono : Real.sqrt (M : ℝ) ≤ Real.sqrt ((M + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hstep hmono ⊢
    linarith

theorem card_Icc_strip_le {x U : ℝ} (hx : 0 ≤ x) (hU : 0 ≤ U) :
    ((Finset.Icc (Nat.floor (x - U)) (Nat.ceil (x + U))).card : ℝ) ≤ 2 * U + 3 := by
  rw [Nat.card_Icc]
  have h1 : Nat.floor (x - U) ≤ Nat.ceil (x + U) + 1 := by
    have h1a : Nat.floor (x - U) ≤ Nat.floor (max 0 (x - U)) :=
      Nat.floor_mono (le_max_right 0 (x - U))
    have h1b : (Nat.floor (max 0 (x - U)) : ℝ) ≤ max 0 (x - U) :=
      Nat.floor_le (le_max_left 0 (x - U))
    have h1c : max 0 (x - U) ≤ x + U := max_le (by linarith) (by linarith)
    have h1d : x + U ≤ (Nat.ceil (x + U) : ℝ) := Nat.le_ceil _
    have h1e : (Nat.floor (x - U) : ℝ) ≤ (Nat.ceil (x + U) : ℝ) := by
      have : (Nat.floor (x - U) : ℝ) ≤ (Nat.floor (max 0 (x - U)) : ℝ) := by exact_mod_cast h1a
      linarith
    have h1f : Nat.floor (x - U) ≤ Nat.ceil (x + U) := by exact_mod_cast h1e
    omega
  have h2 : ((Nat.ceil (x + U) + 1 - Nat.floor (x - U) : ℕ) : ℝ)
      = (Nat.ceil (x + U) : ℝ) + 1 - (Nat.floor (x - U) : ℝ) := by
    rw [Nat.cast_sub h1]
    push_cast
    ring
  rw [h2]
  have h3 : (Nat.ceil (x + U) : ℝ) < x + U + 1 := Nat.ceil_lt_add_one (by linarith)
  have h4 : x - U < (Nat.floor (x - U) : ℝ) + 1 := Nat.lt_floor_add_one (x - U)
  linarith

theorem card_strip_finset_le {M₂ : ℕ} {U : ℕ → ℝ} {r K₁ δ M₀ : ℝ} {N : ℕ} {d : ℕ}
    (hr : 0 ≤ r) (hK₁ : 0 ≤ K₁) (hδ : 0 ≤ δ) (hM₀ : 0 ≤ M₀) (hd : 3 ≤ d)
    (hM₂ : 1 ≤ M₂)
    (hU : ∀ m, U m = K₁ * Real.sqrt (N : ℝ) / Real.sqrt ((m : ℝ) ^ (d - 2)) + δ * M₀) :
    (((Finset.Icc 1 M₂).biUnion (fun m =>
      ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - U m)) (Nat.ceil (r * (m : ℝ) + U m)))).card : ℝ)
      ≤ 4 * K₁ * Real.sqrt (N : ℝ) * Real.sqrt (M₂ : ℝ)
        + (2 * δ * M₀ + 3) * (M₂ : ℝ) := by
  have hcard : (((Finset.Icc 1 M₂).biUnion (fun m =>
      ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - U m)) (Nat.ceil (r * (m : ℝ) + U m)))).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 M₂, (2 * U m + 3) := by
    have h1a := Finset.card_biUnion_le (s := Finset.Icc 1 M₂)
      (t := fun m => ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - U m)) (Nat.ceil (r * (m : ℝ) + U m)))
    have h1b : (((Finset.Icc 1 M₂).biUnion (fun m =>
        ({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - U m)) (Nat.ceil (r * (m : ℝ) + U m)))).card : ℝ)
        ≤ ((∑ m ∈ Finset.Icc 1 M₂, (({m} : Finset ℕ) ×ˢ Finset.Icc
            (Nat.floor (r * (m : ℝ) - U m)) (Nat.ceil (r * (m : ℝ) + U m))).card : ℕ) : ℝ) := by
      exact_mod_cast h1a
    refine le_trans h1b ?_
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro m hm
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      have : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      exact_mod_cast this
    have hUm : 0 ≤ U m := by
      rw [hU m]
      have h1 : 0 ≤ K₁ * Real.sqrt (N : ℝ) / Real.sqrt ((m : ℝ) ^ (d - 2)) := by positivity
      have h2 : 0 ≤ δ * M₀ := by positivity
      linarith
    exact card_Icc_strip_le (by positivity) hUm
  have hsum : ∑ m ∈ Finset.Icc 1 M₂, (2 * U m + 3)
      = 2 * K₁ * Real.sqrt (N : ℝ) * ∑ m ∈ Finset.Icc 1 M₂, (1 / Real.sqrt ((m : ℝ) ^ (d - 2)))
        + (2 * δ * M₀ + 3) * (M₂ : ℝ) := by
    have h1 : ∑ m ∈ Finset.Icc 1 M₂, (2 * U m + 3)
        = ∑ m ∈ Finset.Icc 1 M₂, (2 * K₁ * Real.sqrt (N : ℝ) * (1 / Real.sqrt ((m : ℝ) ^ (d - 2))))
          + ∑ _m ∈ Finset.Icc 1 M₂, (2 * δ * M₀ + 3) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      rw [hU m]
      ring
    have h2 : ∑ m ∈ Finset.Icc 1 M₂, (2 * K₁ * Real.sqrt (N : ℝ) * (1 / Real.sqrt ((m : ℝ) ^ (d - 2))))
        = 2 * K₁ * Real.sqrt (N : ℝ) * ∑ m ∈ Finset.Icc 1 M₂, (1 / Real.sqrt ((m : ℝ) ^ (d - 2))) := by
      rw [Finset.mul_sum]
    have h3 : ∑ _m ∈ Finset.Icc 1 M₂, (2 * δ * M₀ + 3) = (2 * δ * M₀ + 3) * (M₂ : ℝ) := by
      have h3a : (Finset.Icc 1 M₂).card = M₂ := by rw [Nat.card_Icc]; omega
      rw [Finset.sum_const, h3a]
      simp only [nsmul_eq_mul]
      ring
    linarith
  have hinv : ∑ m ∈ Finset.Icc 1 M₂, (1 / Real.sqrt ((m : ℝ) ^ (d - 2)))
      ≤ 2 * Real.sqrt (M₂ : ℝ) := by
    have h1 : ∑ m ∈ Finset.Icc 1 M₂, (1 / Real.sqrt ((m : ℝ) ^ (d - 2)))
        ≤ ∑ m ∈ Finset.Icc 1 M₂, (1 / Real.sqrt (m : ℝ)) := by
      apply Finset.sum_le_sum
      intro m hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
        have : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        exact_mod_cast this
      have h2 : (m : ℝ) ≤ (m : ℝ) ^ (d - 2) := by
        have h2a : (m : ℝ) ^ 1 ≤ (m : ℝ) ^ (d - 2) := pow_le_pow_right₀ hm1 (by omega)
        rwa [pow_one] at h2a
      have h3 : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) ^ (d - 2)) := Real.sqrt_le_sqrt h2
      exact one_div_le_one_div_of_le (by positivity) h3
    exact le_trans h1 (sum_Icc_inv_sqrt_le M₂)
  have hmul : 2 * K₁ * Real.sqrt (N : ℝ) * ∑ m ∈ Finset.Icc 1 M₂, (1 / Real.sqrt ((m : ℝ) ^ (d - 2)))
      ≤ 4 * K₁ * Real.sqrt (N : ℝ) * Real.sqrt (M₂ : ℝ) := by
    have h1 : 0 ≤ 2 * K₁ * Real.sqrt (N : ℝ) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hinv h1
    linarith
  linarith [hcard, hsum, hmul]

theorem strip_mem_bounds {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 3 ≤ f.totalDegree)
    {r c₁ c₂ δ C K₁ : ℝ} {M₀ : ℕ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ : 0 < δ) (hK₁ : 0 ≤ K₁)
    (hK₁def : K₁ = Real.sqrt (2 / c₂))
    (hM₀ : 4 * C / c₁ ≤ (M₀ : ℝ))
    (hlow : ∀ m n : ℕ, 1 ≤ m → (n : ℝ) ≤ α * (m : ℝ) →
      |(n : ℝ) - r * (m : ℝ)| < δ * (m : ℝ) →
      c₁ / 2 * (m : ℝ) ^ (f.totalDegree - 1)
        + c₂ / 2 * |(n : ℝ) - r * (m : ℝ)| ^ 2 * (m : ℝ) ^ (f.totalDegree - 2)
        - C * (m : ℝ) ^ (f.totalDegree - 2)
      ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f)
    {N : ℕ} (hN : 1 ≤ N) {z : ℕ × ℕ}
    (hz : z ∈ (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
        |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))) :
    1 ≤ z.1 ∧ z.1 ≤ max M₀ (Nat.floor (Real.sqrt (4 * (N : ℝ) / c₁))) ∧
      |(z.2 : ℝ) - r * (z.1 : ℝ)| ≤
        K₁ * Real.sqrt (N : ℝ) / Real.sqrt ((z.1 : ℝ) ^ (f.totalDegree - 2)) + δ * (M₀ : ℝ) := by
  set d := f.totalDegree
  obtain ⟨hzL, hzS⟩ := Finset.mem_filter.mp hz
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzL
  obtain ⟨hzSec, hzf⟩ := sectorInv_spec f hbij k
  have hkN : (k : ℝ) ≤ (N : ℝ) := by
    have : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact_mod_cast this
  set m : ℕ := (sectorInv f hbij k).1
  set n : ℕ := (sectorInv f hbij k).2
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    have hzS' : |(n : ℝ) - r * (m : ℝ)| < δ * (m : ℝ) := hzS
    rw [hm0'] at hzS'
    simp only [Nat.cast_zero, mul_zero, sub_zero] at hzS'
    have hposn : 0 ≤ |(n : ℝ)| := abs_nonneg _
    linarith
  have hmn : (n : ℝ) ≤ α * (m : ℝ) := hzSec
  have hstrip : |(n : ℝ) - r * (m : ℝ)| < δ * (m : ℝ) := hzS
  have hlowm := hlow m n hm1 hmn hstrip
  have hfN : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f ≤ (N : ℝ) := by rw [hzf]; exact hkN
  have hmp : (0 : ℝ) < (m : ℝ) := by positivity
  have hpos2 : 0 ≤ c₂ / 2 * |(n : ℝ) - r * (m : ℝ)| ^ 2 * (m : ℝ) ^ (d - 2) := by positivity
  by_cases hM₀m : M₀ ≤ m
  · have hCterm : C * (m : ℝ) ^ (d - 2) ≤ c₁ / 4 * (m : ℝ) ^ (d - 1) := by
      have h1 : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 2) * (m : ℝ) := by
        have h2 : d - 1 = (d - 2) + 1 := by omega
        conv_lhs => rw [h2]
        exact pow_succ _ _
      have h2 : 0 ≤ (m : ℝ) ^ (d - 2) := by positivity
      have h3 : C ≤ c₁ / 4 * (m : ℝ) := by
        have h4 := (div_le_iff₀ hc₁).mp hM₀
        have h5 : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM₀m
        have h6 : (M₀ : ℝ) * c₁ ≤ (m : ℝ) * c₁ := mul_le_mul_of_nonneg_right h5 (le_of_lt hc₁)
        linarith
      rw [h1]
      calc C * (m : ℝ) ^ (d - 2) ≤ c₁ / 4 * (m : ℝ) * (m : ℝ) ^ (d - 2) :=
            mul_le_mul_of_nonneg_right h3 h2
        _ = c₁ / 4 * ((m : ℝ) ^ (d - 2) * (m : ℝ)) := by ring
    have hsq : c₂ / 2 * |(n : ℝ) - r * (m : ℝ)| ^ 2 * (m : ℝ) ^ (d - 2)
        ≤ (N : ℝ) - c₁ / 4 * (m : ℝ) ^ (d - 1) := by
      linarith [hlowm, hfN, hCterm]
    have hm2 : (m : ℝ) ^ 2 ≤ 4 * (N : ℝ) / c₁ := by
      have h1 : c₁ / 4 * (m : ℝ) ^ (d - 1) ≤ (N : ℝ) := by linarith
      have h2 : (m : ℝ) ^ (d - 1) ≤ 4 * (N : ℝ) / c₁ := by
        rw [le_div_iff₀ hc₁]; linarith
      have h3 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ (d - 1) :=
        pow_le_pow_right₀ (by exact_mod_cast hm1) (by omega)
      linarith
    have hmM₂ : m ≤ Nat.floor (Real.sqrt (4 * (N : ℝ) / c₁)) := by
      have h1 : (m : ℝ) ≤ Real.sqrt (4 * (N : ℝ) / c₁) := by
        have h2 := Real.sqrt_le_sqrt hm2
        rwa [Real.sqrt_sq (by positivity)] at h2
      exact Nat.le_floor h1
    have hU : |(n : ℝ) - r * (m : ℝ)|
        ≤ K₁ * Real.sqrt (N : ℝ) / Real.sqrt ((m : ℝ) ^ (d - 2)) := by
      have h1 : |(n : ℝ) - r * (m : ℝ)| ^ 2 ≤ 2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - 2)) := by
        rw [le_div_iff₀ (by positivity)]
        calc |(n : ℝ) - r * (m : ℝ)| ^ 2 * (c₂ * (m : ℝ) ^ (d - 2))
            = c₂ * (m : ℝ) ^ (d - 2) * |(n : ℝ) - r * (m : ℝ)| ^ 2 := by ring
          _ = 2 * (c₂ / 2 * |(n : ℝ) - r * (m : ℝ)| ^ 2 * (m : ℝ) ^ (d - 2)) := by ring
          _ ≤ 2 * ((N : ℝ) - c₁ / 4 * (m : ℝ) ^ (d - 1)) :=
              mul_le_mul_of_nonneg_left hsq (by norm_num)
          _ ≤ 2 * (N : ℝ) := by
              have h1c : 0 ≤ c₁ / 4 * (m : ℝ) ^ (d - 1) := by positivity
              linarith
      have h2 : |(n : ℝ) - r * (m : ℝ)|
          ≤ Real.sqrt (2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - 2))) := by
        have h2a := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (abs_nonneg _)] at h2a
      have h3 : Real.sqrt (2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - 2)))
          = K₁ * Real.sqrt (N : ℝ) / Real.sqrt ((m : ℝ) ^ (d - 2)) := by
        have h3a : 2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - 2))
            = (2 / c₂) * (N : ℝ) / (m : ℝ) ^ (d - 2) := by
          have hc₂' : c₂ ≠ 0 := ne_of_gt hc₂
          have hm' : (m : ℝ) ^ (d - 2) ≠ 0 := by positivity
          field_simp
        rw [h3a, hK₁def, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
      linarith
    refine ⟨hm1, le_trans hmM₂ (le_max_right _ _), ?_⟩
    have h4 : 0 ≤ δ * (M₀ : ℝ) := by positivity
    linarith
  · have hmM₀ : m < M₀ := Nat.lt_of_not_le hM₀m
    refine ⟨hm1, le_trans (le_of_lt hmM₀) (le_max_left _ _), ?_⟩
    have h1 : δ * (m : ℝ) ≤ δ * (M₀ : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_lt hmM₀)) (le_of_lt hδ)
    have h2 : 0 ≤ K₁ * Real.sqrt (N : ℝ) / Real.sqrt ((m : ℝ) ^ (d - 2)) := by positivity
    linarith

theorem sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h1 : (Real.sqrt a + Real.sqrt b) ^ 2
      = a + b + 2 * Real.sqrt a * Real.sqrt b := by
    have h1a : (Real.sqrt a + Real.sqrt b) ^ 2
        = Real.sqrt a ^ 2 + 2 * Real.sqrt a * Real.sqrt b + Real.sqrt b ^ 2 := by ring
    rw [h1a, Real.sq_sqrt ha, Real.sq_sqrt hb]
    ring
  have h2 : Real.sqrt (a + b) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), h1]
    have h3 : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
    linarith
  have h3 : 0 ≤ Real.sqrt (a + b) := Real.sqrt_nonneg _
  have h4 : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
  nlinarith

theorem strip_card_le_two {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 3 ≤ f.totalDegree)
    {r : ℝ} (hr0 : 0 ≤ r) {R : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hR : 0 < R.eval r)
    (hP : 0 < (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)).eval r) :
    ∃ (δ K : ℝ), 0 < δ ∧ 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
        ≤ K * (N : ℝ) ^ (3 / 4 : ℝ) := by
  set d := f.totalDegree
  set c₁ : ℝ := (sliceOne (MvPolynomial.homogeneousComponent (d - 1) f)).eval r
  set c₂ : ℝ := R.eval r
  have hc₁ : 0 < c₁ := hP
  have hc₂ : 0 < c₂ := hR
  obtain ⟨δ, C, hδ, hC0, hlow⟩ :=
    strip_lower_bound_refined f (j := 2) (by decide) (by omega) hQ hR hP hd
  set M₀ : ℕ := Nat.ceil (4 * C / c₁) + 1
  have hM₀ : 4 * C / c₁ ≤ (M₀ : ℝ) := by
    have h1 : 4 * C / c₁ ≤ (Nat.ceil (4 * C / c₁) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 * C / c₁) : ℝ) + 1 ≤ (M₀ : ℝ) := by
      simp only [M₀]; push_cast; linarith
    linarith
  have hM₀1 : 1 ≤ M₀ := by simp only [M₀]; omega
  set K₁ : ℝ := Real.sqrt (2 / c₂)
  have hK₁ : 0 ≤ K₁ := Real.sqrt_nonneg _
  set A : ℝ := 4 * K₁ * Real.sqrt (M₀ : ℝ) + 4 * K₁ * Real.sqrt (Real.sqrt (4 / c₁))
    + (2 * δ * (M₀ : ℝ) + 3) * ((M₀ : ℝ) + 2 * Real.sqrt (4 / c₁)) + 1
  have hA0 : 0 ≤ A := by
    have h1 : 0 ≤ Real.sqrt (M₀ : ℝ) := Real.sqrt_nonneg _
    have h2 : 0 ≤ Real.sqrt (Real.sqrt (4 / c₁)) := Real.sqrt_nonneg _
    have h3 : 0 ≤ Real.sqrt (4 / c₁) := Real.sqrt_nonneg _
    have h4 : 0 ≤ δ * (M₀ : ℝ) := by positivity
    positivity
  refine ⟨δ, A, hδ, hA0, fun N hN => ?_⟩
  set M₂ : ℕ := M₀ + Nat.floor (Real.sqrt (4 * (N : ℝ) / c₁))
  have hM₂1 : 1 ≤ M₂ := by omega
  set U : ℕ → ℝ := fun m => K₁ * Real.sqrt (N : ℝ) / Real.sqrt ((m : ℝ) ^ (d - 2)) + δ * (M₀ : ℝ)
  have hsub : (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ)) ⊆
      (Finset.Icc 1 M₂).biUnion (fun m =>
        ({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - U m)) (Nat.ceil (r * (m : ℝ) + U m))) := by
    intro z hz
    obtain ⟨hm1, hmM₂, hU⟩ := strip_mem_bounds f hbij hd hc₁ hc₂ hδ hK₁ rfl hM₀ hlow hN hz
    have hmM₂' : z.1 ≤ M₂ := by
      have h1 : max M₀ (Nat.floor (Real.sqrt (4 * (N : ℝ) / c₁))) ≤ M₂ := by
        simp only [M₂]; omega
      exact le_trans hmM₂ h1
    refine Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_Icc.mpr ⟨hm1, hmM₂'⟩, ?_⟩
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    have hlo : Nat.floor (r * (z.1 : ℝ) - U z.1) ≤ z.2 := by
      have h1 : r * (z.1 : ℝ) - U z.1 ≤ (z.2 : ℝ) := by linarith [(abs_le.mp hU).1]
      have h2 : Nat.floor (r * (z.1 : ℝ) - U z.1) ≤ Nat.floor (z.2 : ℝ) := Nat.floor_mono h1
      have h3 : Nat.floor (z.2 : ℝ) = z.2 := by simp
      omega
    have hhi : z.2 ≤ Nat.ceil (r * (z.1 : ℝ) + U z.1) := by
      have h1 : (z.2 : ℝ) ≤ r * (z.1 : ℝ) + U z.1 := by linarith [(abs_le.mp hU).2]
      have h2 : (z.2 : ℝ) ≤ (Nat.ceil (r * (z.1 : ℝ) + U z.1) : ℝ) :=
        le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    exact ⟨rfl, hlo, hhi⟩
  have hcard := card_strip_finset_le (M₂ := M₂) (U := U) (r := r) (K₁ := K₁) (δ := δ)
    (M₀ := (M₀ : ℝ)) (N := N) (d := d) hr0 hK₁ (le_of_lt hδ) (by positivity) (by omega) hM₂1
    (fun _ => rfl)
  have hM₂le : (M₂ : ℝ) ≤ (M₀ : ℝ) + Real.sqrt (4 * (N : ℝ) / c₁) := by
    have h1 : (M₂ : ℝ) = (M₀ : ℝ) + ((Nat.floor (Real.sqrt (4 * (N : ℝ) / c₁)) : ℕ) : ℝ) := by
      simp only [M₂]; push_cast; ring
    have h2 : ((Nat.floor (Real.sqrt (4 * (N : ℝ) / c₁)) : ℕ) : ℝ)
        ≤ Real.sqrt (4 * (N : ℝ) / c₁) := Nat.floor_le (by positivity)
    linarith
  have hsqrt4N : Real.sqrt (4 * (N : ℝ) / c₁) = Real.sqrt (4 / c₁) * Real.sqrt (N : ℝ) := by
    have h1 : 4 * (N : ℝ) / c₁ = (4 / c₁) * (N : ℝ) := by ring
    rw [h1, Real.sqrt_mul (by positivity)]
  have hM₂sq : Real.sqrt (M₂ : ℝ)
      ≤ Real.sqrt (M₀ : ℝ) + Real.sqrt (Real.sqrt (4 / c₁)) * Real.sqrt (Real.sqrt (N : ℝ)) := by
    have h1 : Real.sqrt (M₂ : ℝ)
        ≤ Real.sqrt ((M₀ : ℝ) + Real.sqrt (4 / c₁) * Real.sqrt (N : ℝ)) := by
      rw [← hsqrt4N]; exact Real.sqrt_le_sqrt hM₂le
    have h2 := sqrt_add_le (b := Real.sqrt (4 / c₁) * Real.sqrt (N : ℝ))
      (show (0 : ℝ) ≤ M₀ by positivity) (by positivity)
    have h3 : Real.sqrt (Real.sqrt (4 / c₁) * Real.sqrt (N : ℝ))
        = Real.sqrt (Real.sqrt (4 / c₁)) * Real.sqrt (Real.sqrt (N : ℝ)) := by
      rw [Real.sqrt_mul (by positivity)]
    linarith
  have h1 : 4 * K₁ * Real.sqrt (N : ℝ) * Real.sqrt (M₂ : ℝ)
      ≤ 4 * K₁ * Real.sqrt (M₀ : ℝ) * Real.sqrt (N : ℝ)
        + 4 * K₁ * Real.sqrt (Real.sqrt (4 / c₁))
          * (Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ))) := by
    have h1a : 0 ≤ 4 * K₁ * Real.sqrt (N : ℝ) := by positivity
    have h1b := mul_le_mul_of_nonneg_left hM₂sq h1a
    linarith
  have h2 : (2 * δ * (M₀ : ℝ) + 3) * (M₂ : ℝ)
      ≤ (2 * δ * (M₀ : ℝ) + 3) * ((M₀ : ℝ) + 2 * Real.sqrt (4 / c₁) * Real.sqrt (N : ℝ)) := by
    have h2a : 0 ≤ 2 * δ * (M₀ : ℝ) + 3 := by positivity
    have h2b : (M₂ : ℝ) ≤ (M₀ : ℝ) + 2 * Real.sqrt (4 / c₁) * Real.sqrt (N : ℝ) := by
      rw [hsqrt4N] at hM₂le
      have h2c : 0 ≤ Real.sqrt (4 / c₁) * Real.sqrt (N : ℝ) := by positivity
      linarith
    exact mul_le_mul_of_nonneg_left h2b h2a
  have h3 : Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    have h3a : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
    rw [h3a]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)
  have h4 : Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) = (N : ℝ) ^ (3 / 4 : ℝ) := by
    have h4a : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
    have h4b : Real.sqrt (Real.sqrt (N : ℝ)) = (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h4c : Real.sqrt (Real.sqrt (N : ℝ)) = (Real.sqrt (N : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.sqrt_eq_rpow (Real.sqrt (N : ℝ))
      rw [h4c, h4a, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h4b, h4a, ← Real.rpow_add (by positivity)]
    norm_num
  have h5 : 1 ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have h6 : 4 * K₁ * Real.sqrt (Real.sqrt (4 / c₁))
      * (Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)))
      = 4 * K₁ * Real.sqrt (Real.sqrt (4 / c₁)) * (N : ℝ) ^ (3 / 4 : ℝ) := by rw [h4]
  have h7 : (2 * δ * (M₀ : ℝ) + 3) * 2 * Real.sqrt (4 / c₁) * Real.sqrt (N : ℝ)
      ≤ (2 * δ * (M₀ : ℝ) + 3) * 2 * Real.sqrt (4 / c₁) * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have h7a : 0 ≤ (2 * δ * (M₀ : ℝ) + 3) * 2 * Real.sqrt (4 / c₁) := by positivity
    exact mul_le_mul_of_nonneg_left h3 h7a
  have h8 : 4 * K₁ * Real.sqrt (M₀ : ℝ) * Real.sqrt (N : ℝ)
      ≤ 4 * K₁ * Real.sqrt (M₀ : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have h8a : 0 ≤ 4 * K₁ * Real.sqrt (M₀ : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left h3 h8a
  have hfinal : (((Finset.Icc 1 M₂).biUnion (fun m =>
      ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - U m)) (Nat.ceil (r * (m : ℝ) + U m)))).card : ℝ)
      ≤ A * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have h9 : (2 * δ * (M₀ : ℝ) + 3) * ((M₀ : ℝ) + 2 * Real.sqrt (4 / c₁) * Real.sqrt (N : ℝ))
        = (2 * δ * (M₀ : ℝ) + 3) * (M₀ : ℝ)
          + (2 * δ * (M₀ : ℝ) + 3) * 2 * Real.sqrt (4 / c₁) * Real.sqrt (N : ℝ) := by ring
    have h10 : (2 * δ * (M₀ : ℝ) + 3) * (M₀ : ℝ)
        ≤ (2 * δ * (M₀ : ℝ) + 3) * (M₀ : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
      have h10a : 0 ≤ (2 * δ * (M₀ : ℝ) + 3) * (M₀ : ℝ) := by positivity
      nlinarith
    have h11 : (2 * δ * (M₀ : ℝ) + 3) * ((M₀ : ℝ) + 2 * Real.sqrt (4 / c₁))
        = (2 * δ * (M₀ : ℝ) + 3) * (M₀ : ℝ)
          + (2 * δ * (M₀ : ℝ) + 3) * 2 * Real.sqrt (4 / c₁) := by ring
    simp only [A]
    linarith [hcard, h1, h2, h6, h7, h8, h9, h10, h11, h5]
  have hle : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
      ≤ (((Finset.Icc 1 M₂).biUnion (fun m =>
          ({m} : Finset ℕ) ×ˢ Finset.Icc
            (Nat.floor (r * (m : ℝ) - U m)) (Nat.ceil (r * (m : ℝ) + U m)))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans hle hfinal

theorem sliceOne_top_nonneg {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 1 ≤ f.totalDegree) :
    ∀ s ∈ Set.Icc (0 : ℝ) α,
      0 ≤ (sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)).eval s := by
  set d := f.totalDegree
  set P : ℕ → Polynomial ℝ := fun i => sliceOne (MvPolynomial.homogeneousComponent i f)
  set Q := P d
  have hBex : ∀ i, ∃ Bi : ℝ, 0 ≤ Bi ∧ ∀ s ∈ Set.Icc (0 : ℝ) α, |(P i).eval s| ≤ Bi := by
    intro i
    obtain ⟨Bi, hBi⟩ := isCompact_Icc.exists_bound_of_continuousOn (P i).continuous.continuousOn
    refine ⟨max Bi 0, le_max_right _ _, fun s hs => ?_⟩
    have h1 := hBi s hs
    have h2 : |(P i).eval s| ≤ Bi := by simpa [Real.norm_eq_abs] using h1
    exact le_trans h2 (le_max_left _ _)
  choose B hB0 hB using hBex
  set B' : ℝ := ∑ i ∈ Finset.range d, B i
  have hB'0 : 0 ≤ B' := Finset.sum_nonneg (fun i _ => hB0 i)
  intro s hs
  by_contra hneg
  have hneg' : Q.eval s < 0 := lt_of_not_ge hneg
  set c : ℝ := -(Q.eval s)
  have hc : 0 < c := by simp only [c]; linarith
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
    Q.continuous.continuousAt (ε := c / 2) (by positivity)
  set M₀ : ℕ := max (Nat.ceil (2 * B' / c) + 1) (Nat.ceil (1 / δ) + 1)
  set m : ℕ := M₀
  have hM₀a : 2 * B' / c < (m : ℝ) := by
    have h1 : 2 * B' / c ≤ (Nat.ceil (2 * B' / c) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (2 * B' / c) + 1 ≤ M₀ := le_max_left _ _
    have h3 : (Nat.ceil (2 * B' / c) : ℝ) + 1 ≤ (M₀ : ℝ) := by exact_mod_cast h2
    linarith
  have hM₀b : 1 / δ < (m : ℝ) := by
    have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (1 / δ) + 1 ≤ M₀ := le_max_right _ _
    have h3 : (Nat.ceil (1 / δ) : ℝ) + 1 ≤ (M₀ : ℝ) := by exact_mod_cast h2
    linarith
  have hm1 : 1 ≤ m := by
    have : Nat.ceil (1 / δ) + 1 ≤ M₀ := le_max_right _ _
    omega
  have hmp : (0 : ℝ) < (m : ℝ) := by positivity
  set n : ℕ := Nat.floor (s * (m : ℝ))
  have hs0 : 0 ≤ s := hs.1
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnm : (n : ℝ) ≤ s * (m : ℝ) := Nat.floor_le (mul_nonneg hs0 (le_of_lt hmp))
  have hsαm : s * (m : ℝ) ≤ α * (m : ℝ) := mul_le_mul_of_nonneg_right hs.2 (le_of_lt hmp)
  have hmem : (m, n) ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * (z.1 : ℝ)} := by
    show (n : ℝ) ≤ α * (m : ℝ)
    linarith
  set t : ℝ := (n : ℝ) / (m : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have htα : t ≤ α := by
    simp only [t]; rw [div_le_iff₀ hmp]; linarith
  have hts : |t - s| ≤ 1 / (m : ℝ) := by
    simp only [t]
    have h1 : (n : ℝ) / (m : ℝ) - s = ((n : ℝ) - s * (m : ℝ)) / (m : ℝ) := by field_simp
    have h1s : (n : ℝ) / (m : ℝ) - s = ((n : ℝ) - s * (m : ℝ)) / (m : ℝ) := h1
    rw [h1s, abs_div, abs_of_pos hmp, div_le_iff₀ hmp]
    have h1' : (1 / (m : ℝ)) * (m : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hmp)
    rw [h1']
    have h2 : 0 ≤ s * (m : ℝ) - (n : ℝ) := by linarith
    have h3 : s * (m : ℝ) - (n : ℝ) < 1 := by
      have h3a : s * (m : ℝ) < (n : ℝ) + 1 := by
        have h3b := Nat.lt_floor_add_one (s * (m : ℝ))
        simpa [n] using h3b
      linarith
    have h4 : |(n : ℝ) - s * (m : ℝ)| = s * (m : ℝ) - (n : ℝ) := by
      rw [abs_of_nonpos (by linarith)]; ring
    linarith
  have htδ : |t - s| < δ := by
    have h1 : 1 / (m : ℝ) ≤ 1 / (M₀ : ℝ) :=
      one_div_le_one_div_of_le (by positivity) le_rfl
    have h2 : 1 / (M₀ : ℝ) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have h3 := (div_lt_iff₀ hδ).mp hM₀b
      linarith
    linarith
  have hQt : Q.eval t ≤ -c / 2 := by
    have h1 := hcont (x := t) (by simpa [Real.dist_eq] using htδ)
    have h2 : |Q.eval t - Q.eval s| < c / 2 := by simpa [Real.dist_eq] using h1
    have h3 := (abs_lt.mp h2).2
    simp only [c] at h3 ⊢
    linarith
  have hsplit : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f
      = (m : ℝ) ^ d * Q.eval t + ∑ i ∈ Finset.range d, (m : ℝ) ^ i * (P i).eval t := by
    rw [eval_eq_sum_pow_mul_slice f m n (by omega)]
    rw [Finset.sum_range_succ]
    simp only [t, Q, P]
    ring
  have hlow : ∑ i ∈ Finset.range d, (m : ℝ) ^ i * (P i).eval t ≤ B' * (m : ℝ) ^ (d - 1) := by
    simp only [B']
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i ≤ d - 1 := by have := Finset.mem_range.mp hi; omega
    have h1 : (P i).eval t ≤ B i := le_trans (le_abs_self _) (hB i t ⟨ht0, htα⟩)
    have h2 : (m : ℝ) ^ i ≤ (m : ℝ) ^ (d - 1) :=
      pow_le_pow_right₀ (by exact_mod_cast hm1) hi'
    calc (m : ℝ) ^ i * (P i).eval t ≤ (m : ℝ) ^ i * B i :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (m : ℝ) ^ (d - 1) * B i := mul_le_mul_of_nonneg_right h2 (hB0 i)
      _ = B i * (m : ℝ) ^ (d - 1) := by ring
  have hQt' : (m : ℝ) ^ d * Q.eval t ≤ -(c / 2) * (m : ℝ) ^ d := by
    have h1 : 0 ≤ (m : ℝ) ^ d := by positivity
    have h2 := mul_le_mul_of_nonneg_left hQt h1
    linarith
  have htot : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f
      ≤ -(c / 2) * (m : ℝ) ^ d + B' * (m : ℝ) ^ (d - 1) := by
    linarith [hsplit, hQt', hlow]
  have hneg'' : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f < 0 := by
    have h1 : -(c / 2) * (m : ℝ) ^ d + B' * (m : ℝ) ^ (d - 1)
        = (m : ℝ) ^ (d - 1) * (B' - c / 2 * (m : ℝ)) := by
      have h2 : (m : ℝ) ^ d = (m : ℝ) ^ (d - 1) * (m : ℝ) := by
        have h3 : d = (d - 1) + 1 := by omega
        conv_lhs => rw [h3]
        exact pow_succ _ _
      rw [h2]
      ring
    have h2 : B' - c / 2 * (m : ℝ) < 0 := by
      have h3 := (div_lt_iff₀ hc).mp hM₀a
      linarith
    have h3 : 0 < (m : ℝ) ^ (d - 1) := by positivity
    have h4 : (m : ℝ) ^ (d - 1) * (B' - c / 2 * (m : ℝ)) < 0 := mul_neg_of_pos_of_neg h3 h2
    linarith
  obtain ⟨k, hk⟩ := hbij.mapsTo hmem
  have hk0 : (0 : ℝ) ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
    have h1 : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f = (k : ℝ) := hk.symm
    rw [h1]
    exact Nat.cast_nonneg k
  linarith

theorem strip_card_le_even {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 3 ≤ f.totalDegree)
    {r : ℝ} (hr0 : 0 ≤ r) {j : ℕ} (hj : 4 ≤ j) (hjeven : Even j) (hjd : j ≤ f.totalDegree)
    {R : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ j * R)
    (hR : 0 < R.eval r)
    (hP : 0 < (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)).eval r) :
    ∃ (δ K : ℝ), 0 < δ ∧ 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
        ≤ K * (N : ℝ) ^ (3 / 4 : ℝ) := by
  set d := f.totalDegree
  set c₁ : ℝ := (sliceOne (MvPolynomial.homogeneousComponent (d - 1) f)).eval r
  set c₂ : ℝ := R.eval r
  have hc₁ : 0 < c₁ := hP
  have hc₂ : 0 < c₂ := hR
  obtain ⟨δ, C, hδ, hC0, hlow⟩ :=
    strip_lower_bound_refined f (j := j) hjeven hjd hQ hR hP hd
  set M₀ : ℕ := Nat.ceil (4 * C / c₁) + 1
  have hM₀ : 4 * C / c₁ ≤ (M₀ : ℝ) := by
    have h1 : 4 * C / c₁ ≤ (Nat.ceil (4 * C / c₁) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 * C / c₁) : ℝ) + 1 ≤ (M₀ : ℝ) := by
      simp only [M₀]; push_cast; linarith
    linarith
  set K' : ℝ := (M₀ : ℝ) + Real.sqrt (4 / c₁)
  have hK'0 : 0 ≤ K' := by
    have h1 : 0 ≤ Real.sqrt (4 / c₁) := Real.sqrt_nonneg _
    positivity
  set A : ℝ := 2 * K' * (2 / c₂) ^ (1 / (j : ℝ)) + K' * (2 * δ * (M₀ : ℝ) + 3)
  have hA0 : 0 ≤ A := by
    have h1 : 0 ≤ (2 / c₂) ^ (1 / (j : ℝ)) := by positivity
    have h2 : 0 ≤ δ * (M₀ : ℝ) := by positivity
    positivity
  refine ⟨δ, A, hδ, hA0, fun N hN => ?_⟩
  set M₂ : ℕ := M₀ + Nat.floor (Real.sqrt (4 * (N : ℝ) / c₁))
  set U : ℕ → ℝ := fun m =>
    (2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - j))) ^ (1 / (j : ℝ)) + δ * (M₀ : ℝ)
  have hmem : ∀ z ∈ (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ)),
      1 ≤ z.1 ∧ z.1 ≤ M₂ ∧ |(z.2 : ℝ) - r * (z.1 : ℝ)| ≤ U z.1 := by
    intro z hz
    obtain ⟨hzL, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzL
    obtain ⟨hzSec, hzf⟩ := sectorInv_spec f hbij k
    have hkN : (k : ℝ) ≤ (N : ℝ) := by
      have : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact_mod_cast this
    set m : ℕ := (sectorInv f hbij k).1
    set n : ℕ := (sectorInv f hbij k).2
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hm0' : m = 0 := by omega
      have hzS' : |(n : ℝ) - r * (m : ℝ)| < δ * (m : ℝ) := hzS
      rw [hm0'] at hzS'
      simp only [Nat.cast_zero, mul_zero, sub_zero] at hzS'
      have hposn : 0 ≤ |(n : ℝ)| := abs_nonneg _
      linarith
    have hmn : (n : ℝ) ≤ α * (m : ℝ) := hzSec
    have hstrip : |(n : ℝ) - r * (m : ℝ)| < δ * (m : ℝ) := hzS
    have hlowm := hlow m n hm1 hmn hstrip
    have hfN : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f ≤ (N : ℝ) := by rw [hzf]; exact hkN
    by_cases hM₀m : M₀ ≤ m
    · have hCterm : C * (m : ℝ) ^ (d - 2) ≤ c₁ / 4 * (m : ℝ) ^ (d - 1) := by
        have h1 : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 2) * (m : ℝ) := by
          have h2 : d - 1 = (d - 2) + 1 := by omega
          conv_lhs => rw [h2]
          exact pow_succ _ _
        have h2 : 0 ≤ (m : ℝ) ^ (d - 2) := by positivity
        have h3 : C ≤ c₁ / 4 * (m : ℝ) := by
          have h4 := (div_le_iff₀ hc₁).mp hM₀
          have h5 : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM₀m
          have h6 : (M₀ : ℝ) * c₁ ≤ (m : ℝ) * c₁ := mul_le_mul_of_nonneg_right h5 (le_of_lt hc₁)
          linarith
        rw [h1]
        calc C * (m : ℝ) ^ (d - 2) ≤ c₁ / 4 * (m : ℝ) * (m : ℝ) ^ (d - 2) :=
              mul_le_mul_of_nonneg_right h3 h2
          _ = c₁ / 4 * ((m : ℝ) ^ (d - 2) * (m : ℝ)) := by ring
      have hsq : c₂ / 2 * |(n : ℝ) - r * (m : ℝ)| ^ j * (m : ℝ) ^ (d - j)
          ≤ (N : ℝ) - c₁ / 4 * (m : ℝ) ^ (d - 1) := by
        linarith [hlowm, hfN, hCterm]
      have hm2 : (m : ℝ) ^ 2 ≤ 4 * (N : ℝ) / c₁ := by
        have h1 : c₁ / 4 * (m : ℝ) ^ (d - 1) ≤ (N : ℝ) := by
          have h2 : 0 ≤ c₂ / 2 * |(n : ℝ) - r * (m : ℝ)| ^ j * (m : ℝ) ^ (d - j) := by positivity
          linarith
        have h2 : (m : ℝ) ^ (d - 1) ≤ 4 * (N : ℝ) / c₁ := by
          rw [le_div_iff₀ hc₁]; linarith
        have h3 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ (d - 1) :=
          pow_le_pow_right₀ (by exact_mod_cast hm1) (by omega)
        linarith
      have hmM₂ : m ≤ M₂ := by
        have h1 : (m : ℝ) ≤ Real.sqrt (4 * (N : ℝ) / c₁) := by
          have h2 := Real.sqrt_le_sqrt hm2
          rwa [Real.sqrt_sq (by positivity)] at h2
        have h3 : m ≤ Nat.floor (Real.sqrt (4 * (N : ℝ) / c₁)) := Nat.le_floor h1
        simp only [M₂]; omega
      have hU : |(n : ℝ) - r * (m : ℝ)| ≤ U m := by
        have h1 : |(n : ℝ) - r * (m : ℝ)| ^ j ≤ 2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - j)) := by
          rw [le_div_iff₀ (by positivity)]
          calc |(n : ℝ) - r * (m : ℝ)| ^ j * (c₂ * (m : ℝ) ^ (d - j))
              = c₂ * (m : ℝ) ^ (d - j) * |(n : ℝ) - r * (m : ℝ)| ^ j := by ring
            _ = 2 * (c₂ / 2 * |(n : ℝ) - r * (m : ℝ)| ^ j * (m : ℝ) ^ (d - j)) := by ring
            _ ≤ 2 * ((N : ℝ) - c₁ / 4 * (m : ℝ) ^ (d - 1)) :=
                mul_le_mul_of_nonneg_left hsq (by norm_num)
            _ ≤ 2 * (N : ℝ) := by
                have h1c : 0 ≤ c₁ / 4 * (m : ℝ) ^ (d - 1) := by positivity
                linarith
        have h2 : |(n : ℝ) - r * (m : ℝ)|
            ≤ (2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - j))) ^ (1 / (j : ℝ)) := by
          have h2a : (|(n : ℝ) - r * (m : ℝ)| ^ j) ^ (1 / (j : ℝ))
              ≤ (2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - j))) ^ (1 / (j : ℝ)) :=
            Real.rpow_le_rpow (by positivity) h1 (by positivity)
          have h2b : (|(n : ℝ) - r * (m : ℝ)| ^ j) ^ (1 / (j : ℝ)) = |(n : ℝ) - r * (m : ℝ)| := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            have h2c : ((j : ℕ) : ℝ) * (1 / (j : ℝ)) = 1 := by
              have h2d : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
              field_simp
            rw [h2c, Real.rpow_one]
          rw [h2b] at h2a
          exact h2a
        have h3 : 0 ≤ δ * (M₀ : ℝ) := by positivity
        have h6 : 0 ≤ δ * (M₀ : ℝ) := by positivity
        simp only [U]
        linarith
      exact ⟨hm1, hmM₂, hU⟩
    · have hmM₀ : m < M₀ := Nat.lt_of_not_le hM₀m
      refine ⟨hm1, by simp only [M₂]; omega, ?_⟩
      have h1 : δ * (m : ℝ) ≤ δ * (M₀ : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_lt hmM₀)) (le_of_lt hδ)
      have h2 : 0 ≤ (2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - j))) ^ (1 / (j : ℝ)) := by positivity
      simp only [U]
      linarith
  have hsub : (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ)) ⊆
      (Finset.Icc 1 M₂).biUnion (fun m =>
        ({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - U m)) (Nat.ceil (r * (m : ℝ) + U m))) := by
    intro z hz
    obtain ⟨hm1, hmM₂, hU⟩ := hmem z hz
    refine Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_Icc.mpr ⟨hm1, hmM₂⟩, ?_⟩
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    have hlo : Nat.floor (r * (z.1 : ℝ) - U z.1) ≤ z.2 := by
      have h1 : r * (z.1 : ℝ) - U z.1 ≤ (z.2 : ℝ) := by linarith [(abs_le.mp hU).1]
      have h2 : Nat.floor (r * (z.1 : ℝ) - U z.1) ≤ Nat.floor (z.2 : ℝ) := Nat.floor_mono h1
      have h3 : Nat.floor (z.2 : ℝ) = z.2 := by simp
      omega
    have hhi : z.2 ≤ Nat.ceil (r * (z.1 : ℝ) + U z.1) := by
      have h1 : (z.2 : ℝ) ≤ r * (z.1 : ℝ) + U z.1 := by linarith [(abs_le.mp hU).2]
      have h2 : (z.2 : ℝ) ≤ (Nat.ceil (r * (z.1 : ℝ) + U z.1) : ℝ) := le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    exact ⟨rfl, hlo, hhi⟩
  have hcard : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 M₂, (2 * U m + 3) := by
    have h1a := Finset.card_biUnion_le (s := Finset.Icc 1 M₂)
      (t := fun m => ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - U m)) (Nat.ceil (r * (m : ℝ) + U m)))
    have h1b : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
        |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
        ≤ ((∑ m ∈ Finset.Icc 1 M₂, (({m} : Finset ℕ) ×ˢ Finset.Icc
            (Nat.floor (r * (m : ℝ) - U m)) (Nat.ceil (r * (m : ℝ) + U m))).card : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) h1a
    refine le_trans h1b ?_
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro m hm
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      have : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      exact_mod_cast this
    have hUm : 0 ≤ U m := by
      simp only [U]
      have h1 : 0 ≤ (2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - j))) ^ (1 / (j : ℝ)) := by positivity
      have h2 : 0 ≤ δ * (M₀ : ℝ) := by positivity
      linarith
    exact card_Icc_strip_le (by positivity) hUm
  have hsum : ∑ m ∈ Finset.Icc 1 M₂, (2 * U m + 3)
      ≤ (M₂ : ℝ) * (2 * (2 / c₂) ^ (1 / (j : ℝ)) * (N : ℝ) ^ (1 / (j : ℝ))
        + 2 * δ * (M₀ : ℝ) + 3) := by
    have h1 : ∑ m ∈ Finset.Icc 1 M₂, (2 * U m + 3)
        ≤ ∑ _m ∈ Finset.Icc 1 M₂, (2 * (2 / c₂) ^ (1 / (j : ℝ)) * (N : ℝ) ^ (1 / (j : ℝ))
            + 2 * δ * (M₀ : ℝ) + 3) := by
      apply Finset.sum_le_sum
      intro m hm
      simp only [U]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
        have : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        exact_mod_cast this
      have h1a : (2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - j))) ^ (1 / (j : ℝ))
          ≤ (2 / c₂) ^ (1 / (j : ℝ)) * (N : ℝ) ^ (1 / (j : ℝ)) := by
        have h1b : 2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - j)) ≤ 2 * (N : ℝ) / c₂ := by
          have h1c : c₂ ≤ c₂ * (m : ℝ) ^ (d - j) := by
            have h1d : 1 ≤ (m : ℝ) ^ (d - j) := one_le_pow₀ hm1
            nlinarith
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1c
        have h1e : (2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - j))) ^ (1 / (j : ℝ))
            ≤ (2 * (N : ℝ) / c₂) ^ (1 / (j : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h1b (by positivity)
        have h1f : (2 * (N : ℝ) / c₂) ^ (1 / (j : ℝ))
            = (2 / c₂) ^ (1 / (j : ℝ)) * (N : ℝ) ^ (1 / (j : ℝ)) := by
          have h1g : 2 * (N : ℝ) / c₂ = (2 / c₂) * (N : ℝ) := by ring
          rw [h1g, Real.mul_rpow (by positivity) (by positivity)]
        rw [h1f] at h1e
        exact h1e
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (Finset.Icc 1 M₂).card = M₂ := by rw [Nat.card_Icc]; omega
    rw [h2] at h1
    linarith
  have hM₂le : (M₂ : ℝ) ≤ K' * Real.sqrt (N : ℝ) := by
    have h1 : (M₂ : ℝ) ≤ (M₀ : ℝ) + Real.sqrt (4 * (N : ℝ) / c₁) := by
      simp only [M₂]; push_cast
      have h2 : ((Nat.floor (Real.sqrt (4 * (N : ℝ) / c₁)) : ℕ) : ℝ)
          ≤ Real.sqrt (4 * (N : ℝ) / c₁) := Nat.floor_le (by positivity)
      linarith
    have h2 : Real.sqrt (4 * (N : ℝ) / c₁) = Real.sqrt (4 / c₁) * Real.sqrt (N : ℝ) := by
      have h3 : 4 * (N : ℝ) / c₁ = (4 / c₁) * (N : ℝ) := by ring
      rw [h3, Real.sqrt_mul (by positivity)]
    have h3 : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
    have h4 : 0 ≤ Real.sqrt (4 / c₁) * Real.sqrt (N : ℝ) := by positivity
    have h5 : (M₀ : ℝ) ≤ (M₀ : ℝ) * Real.sqrt (N : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg M₀) h3
    simp only [K']
    linarith
  have hfinal : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
      ≤ A * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : (M₂ : ℝ) * (2 * (2 / c₂) ^ (1 / (j : ℝ)) * (N : ℝ) ^ (1 / (j : ℝ))
        + 2 * δ * (M₀ : ℝ) + 3)
        ≤ K' * Real.sqrt (N : ℝ) * (2 * (2 / c₂) ^ (1 / (j : ℝ)) * (N : ℝ) ^ (1 / (j : ℝ))
            + 2 * δ * (M₀ : ℝ) + 3) :=
      mul_le_mul_of_nonneg_right hM₂le (by positivity)
    have h2 : K' * Real.sqrt (N : ℝ) * (2 * (2 / c₂) ^ (1 / (j : ℝ)) * (N : ℝ) ^ (1 / (j : ℝ))
        + 2 * δ * (M₀ : ℝ) + 3)
        = 2 * K' * (2 / c₂) ^ (1 / (j : ℝ)) * (Real.sqrt (N : ℝ) * (N : ℝ) ^ (1 / (j : ℝ)))
          + K' * (2 * δ * (M₀ : ℝ) + 3) * Real.sqrt (N : ℝ) := by ring
    have h3 : Real.sqrt (N : ℝ) * (N : ℝ) ^ (1 / (j : ℝ)) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
      have h3a : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
      rw [h3a, ← Real.rpow_add (by positivity)]
      have h3b : (1 / 2 : ℝ) + 1 / (j : ℝ) ≤ 3 / 4 := by
        have h3c : (1 : ℝ) / (j : ℝ) ≤ 1 / 4 := by
          have h3d : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
          have h3e : (0 : ℝ) < (j : ℝ) := by linarith
          exact one_div_le_one_div_of_le (by norm_num) h3d
        linarith
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h3b
    have h4 : Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
      have h4a : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
      rw [h4a]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)
    have h5 : 0 ≤ 2 * K' * (2 / c₂) ^ (1 / (j : ℝ)) := by positivity
    have h6 : 0 ≤ K' * (2 * δ * (M₀ : ℝ) + 3) := by positivity
    have h7 := mul_le_mul_of_nonneg_left h3 h5
    have h8 := mul_le_mul_of_nonneg_left h4 h6
    simp only [A]
    linarith
  exact hfinal

theorem strip_lower_bound_refined_abs (f : MvPolynomial (Fin 2) ℝ)
    {r : ℝ} {j : ℕ} (hjd : j ≤ f.totalDegree)
    {R : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ j * R)
    (hR : R.eval r ≠ 0)
    (hP : 0 < (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)).eval r)
    (hd : 3 ≤ f.totalDegree)
    {α : ℝ}
    (hQnn : ∀ t ∈ Set.Icc (0 : ℝ) α,
      0 ≤ (sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)).eval t) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ m n : ℕ, 1 ≤ m → (n : ℝ) ≤ α * (m : ℝ) →
        |(n : ℝ) - r * (m : ℝ)| < δ * (m : ℝ) →
        (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)).eval r / 2
            * (m : ℝ) ^ (f.totalDegree - 1)
          + |R.eval r| / 2 * |(n : ℝ) - r * (m : ℝ)| ^ j * (m : ℝ) ^ (f.totalDegree - j)
          - C * (m : ℝ) ^ (f.totalDegree - 2)
        ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
  set d := f.totalDegree
  set P : ℕ → Polynomial ℝ := fun i => sliceOne (MvPolynomial.homogeneousComponent i f)
  set c₁ : ℝ := (P (d - 1)).eval r
  set c₂ : ℝ := |R.eval r|
  have hc₁ : 0 < c₁ := hP
  have hc₂ : 0 < c₂ := abs_pos.mpr hR
  obtain ⟨δ₁, hδ₁, hcont₁⟩ := Metric.continuousAt_iff.mp
    (P (d - 1)).continuous.continuousAt (ε := c₁ / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, hcont₂⟩ := Metric.continuousAt_iff.mp
    (continuous_abs.comp R.continuous).continuousAt (ε := c₂ / 2) (by positivity)
  set δ : ℝ := min (min δ₁ δ₂) 1
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) zero_lt_one
  have hBex : ∀ i, ∃ Bi : ℝ, 0 ≤ Bi ∧ ∀ s ∈ Set.Icc (0 : ℝ) α, |(P i).eval s| ≤ Bi := by
    intro i
    obtain ⟨Bi, hBi⟩ := isCompact_Icc.exists_bound_of_continuousOn (P i).continuous.continuousOn
    refine ⟨max Bi 0, le_max_right _ _, fun s hs => ?_⟩
    have h1 := hBi s hs
    have h2 : |(P i).eval s| ≤ Bi := by simpa [Real.norm_eq_abs] using h1
    exact le_trans h2 (le_max_left _ _)
  choose B hB0 hB using hBex
  set C : ℝ := ∑ i ∈ Finset.range (d - 1), B i
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun i _ => hB0 i)
  refine ⟨δ, C, hδ, hC0, fun m n hm hn hstrip => ?_⟩
  have hmp : (0 : ℝ) < (m : ℝ) := by positivity
  set s : ℝ := (n : ℝ) / (m : ℝ)
  have hs0 : 0 ≤ s := by positivity
  have hsα : s ≤ α := by
    simp only [s]; rw [div_le_iff₀ hmp]; linarith
  have hsr : |s - r| < δ := by
    simp only [s]
    have h1 : (n : ℝ) / (m : ℝ) - r = ((n : ℝ) - r * (m : ℝ)) / (m : ℝ) := by field_simp
    rw [h1, abs_div, abs_of_pos hmp, div_lt_iff₀ hmp]
    linarith
  have hδle₁ : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδle₂ : δ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hPnear : (P (d - 1)).eval s ≥ c₁ / 2 := by
    have h1 := hcont₁ (x := s) (by simpa [Real.dist_eq] using lt_of_lt_of_le hsr hδle₁)
    have h2 : |(P (d - 1)).eval s - c₁| < c₁ / 2 := by simpa [Real.dist_eq, c₁] using h1
    have h3 := (abs_lt.mp h2).1
    linarith
  have hRnear : |R.eval s| ≥ c₂ / 2 := by
    have h1 := hcont₂ (x := s) (by simpa [Real.dist_eq] using lt_of_lt_of_le hsr hδle₂)
    simp only [Real.dist_eq] at h1
    have h2 : abs (abs (R.eval s) - c₂) < c₂ / 2 := h1
    have h3 := (abs_lt.mp h2).1
    linarith
  have hsplit : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f
      = (m : ℝ) ^ d * (P d).eval s + (m : ℝ) ^ (d - 1) * (P (d - 1)).eval s
        + ∑ i ∈ Finset.range (d - 1), (m : ℝ) ^ i * (P i).eval s := by
    rw [eval_eq_sum_pow_mul_slice f m n (by omega)]
    have h1 : d + 1 = (d - 1) + 1 + 1 := by omega
    have h2 : (d - 1) + 1 = d := by omega
    conv_lhs => rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [h2, s, P]
    ring
  have hQterm : (m : ℝ) ^ d * (P d).eval s
      ≥ c₂ / 2 * |(n : ℝ) - r * (m : ℝ)| ^ j * (m : ℝ) ^ (d - j) := by
    have hQ' : P d = (Polynomial.X - Polynomial.C r) ^ j * R := hQ
    have h1 : (P d).eval s = (s - r) ^ j * R.eval s := by
      rw [hQ']; simp
    have h2 : (s - r) ^ j = ((n : ℝ) - r * (m : ℝ)) ^ j / (m : ℝ) ^ j := by
      simp only [s]
      have h2a : (n : ℝ) / (m : ℝ) - r = ((n : ℝ) - r * (m : ℝ)) / (m : ℝ) := by field_simp
      rw [h2a, div_pow]
    have h3 : (m : ℝ) ^ d * ((s - r) ^ j * R.eval s)
        = ((n : ℝ) - r * (m : ℝ)) ^ j * (m : ℝ) ^ (d - j) * R.eval s := by
      rw [h2]
      have h3a : (m : ℝ) ^ d = (m : ℝ) ^ (d - j) * (m : ℝ) ^ j := by
        have : d = (d - j) + j := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h3a]
      field_simp
    have h4 : ((n : ℝ) - r * (m : ℝ)) ^ j * (m : ℝ) ^ (d - j) * R.eval s
        = |((n : ℝ) - r * (m : ℝ)) ^ j * (m : ℝ) ^ (d - j) * R.eval s| := by
      have h4a : 0 ≤ ((n : ℝ) - r * (m : ℝ)) ^ j * (m : ℝ) ^ (d - j) * R.eval s := by
        have h4b : (m : ℝ) ^ d * (P d).eval s
            = ((n : ℝ) - r * (m : ℝ)) ^ j * (m : ℝ) ^ (d - j) * R.eval s := by
          rw [h1, h3]
        rw [← h4b]
        exact mul_nonneg (by positivity) (hQnn s ⟨hs0, hsα⟩)
      exact (abs_of_nonneg h4a).symm
    have h5 : |((n : ℝ) - r * (m : ℝ)) ^ j * (m : ℝ) ^ (d - j) * R.eval s|
        = |(n : ℝ) - r * (m : ℝ)| ^ j * (m : ℝ) ^ (d - j) * |R.eval s| := by
      have hmnn : (0 : ℝ) ≤ (m : ℝ) ^ (d - j) := by positivity
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hmnn]
    rw [h1, h3, h4, h5]
    have h6 : 0 ≤ |(n : ℝ) - r * (m : ℝ)| ^ j * (m : ℝ) ^ (d - j) := by positivity
    have h7 := mul_le_mul_of_nonneg_left hRnear h6
    linarith
  have hPterm : (m : ℝ) ^ (d - 1) * (P (d - 1)).eval s ≥ c₁ / 2 * (m : ℝ) ^ (d - 1) := by
    have h1 : 0 ≤ (m : ℝ) ^ (d - 1) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hPnear h1
    linarith
  have hlow : -(C * (m : ℝ) ^ (d - 2))
      ≤ ∑ i ∈ Finset.range (d - 1), (m : ℝ) ^ i * (P i).eval s := by
    have h1 : |∑ i ∈ Finset.range (d - 1), (m : ℝ) ^ i * (P i).eval s|
        ≤ ∑ i ∈ Finset.range (d - 1), |(m : ℝ) ^ i * (P i).eval s| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i ∈ Finset.range (d - 1), |(m : ℝ) ^ i * (P i).eval s| ≤ C * (m : ℝ) ^ (d - 2) := by
      simp only [C]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ d - 2 := by have := Finset.mem_range.mp hi; omega
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have h3 : |(P i).eval s| ≤ B i := hB i s ⟨hs0, hsα⟩
      have h4 : (m : ℝ) ^ i ≤ (m : ℝ) ^ (d - 2) :=
        pow_le_pow_right₀ (by exact_mod_cast hm) hi'
      calc (m : ℝ) ^ i * |(P i).eval s| ≤ (m : ℝ) ^ i * B i :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ (m : ℝ) ^ (d - 2) * B i := mul_le_mul_of_nonneg_right h4 (hB0 i)
        _ = B i * (m : ℝ) ^ (d - 2) := by ring
    have h3 := (abs_le.mp (le_trans h1 h2)).1
    linarith
  linarith [hsplit, hQterm, hPterm, hlow]

theorem strip_card_le_ge3 {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 3 ≤ f.totalDegree)
    {r : ℝ} (hr0 : 0 ≤ r) {j : ℕ} (hj : 3 ≤ j) (hjd : j ≤ f.totalDegree)
    {R : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ j * R)
    (hR : R.eval r ≠ 0)
    (hP : 0 < (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)).eval r) :
    ∃ (δ K : ℝ), 0 < δ ∧ 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
        ≤ K * (N : ℝ) ^ (5 / 6 : ℝ) := by
  set d := f.totalDegree
  set Q := sliceOne (MvPolynomial.homogeneousComponent d f)
  set c₁ : ℝ := (sliceOne (MvPolynomial.homogeneousComponent (d - 1) f)).eval r
  set c₂ : ℝ := |R.eval r|
  have hc₁ : 0 < c₁ := hP
  have hc₂ : 0 < c₂ := abs_pos.mpr hR
  have hQnn : ∀ t ∈ Set.Icc (0 : ℝ) α, 0 ≤ Q.eval t :=
    sliceOne_top_nonneg f hbij (by omega)
  obtain ⟨δ, C, hδ, hC0, hlow⟩ :=
    strip_lower_bound_refined_abs f hjd hQ hR hP hd hQnn
  set M₀ : ℕ := Nat.ceil (4 * C / c₁) + 1
  have hM₀ : 4 * C / c₁ ≤ (M₀ : ℝ) := by
    have h1 : 4 * C / c₁ ≤ (Nat.ceil (4 * C / c₁) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 * C / c₁) : ℝ) + 1 ≤ (M₀ : ℝ) := by
      simp only [M₀]; push_cast; linarith
    linarith
  set K' : ℝ := (M₀ : ℝ) + Real.sqrt (4 / c₁)
  have hK'0 : 0 ≤ K' := by
    have h1 : 0 ≤ Real.sqrt (4 / c₁) := Real.sqrt_nonneg _
    positivity
  set A : ℝ := 2 * K' * (2 / c₂) ^ (1 / (j : ℝ)) + K' * (2 * δ * (M₀ : ℝ) + 3)
  have hA0 : 0 ≤ A := by
    have h1 : 0 ≤ (2 / c₂) ^ (1 / (j : ℝ)) := by positivity
    have h2 : 0 ≤ δ * (M₀ : ℝ) := by positivity
    positivity
  refine ⟨δ, A, hδ, hA0, fun N hN => ?_⟩
  set M₂ : ℕ := M₀ + Nat.floor (Real.sqrt (4 * (N : ℝ) / c₁))
  set U : ℕ → ℝ := fun m =>
    (2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - j))) ^ (1 / (j : ℝ)) + δ * (M₀ : ℝ)
  have hmem : ∀ z ∈ (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ)),
      1 ≤ z.1 ∧ z.1 ≤ M₂ ∧ |(z.2 : ℝ) - r * (z.1 : ℝ)| ≤ U z.1 := by
    intro z hz
    obtain ⟨hzL, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzL
    obtain ⟨hzSec, hzf⟩ := sectorInv_spec f hbij k
    have hkN : (k : ℝ) ≤ (N : ℝ) := by
      have : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact_mod_cast this
    set m : ℕ := (sectorInv f hbij k).1
    set n : ℕ := (sectorInv f hbij k).2
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hm0' : m = 0 := by omega
      have hzS' : |(n : ℝ) - r * (m : ℝ)| < δ * (m : ℝ) := hzS
      rw [hm0'] at hzS'
      simp only [Nat.cast_zero, mul_zero, sub_zero] at hzS'
      have hposn : 0 ≤ |(n : ℝ)| := abs_nonneg _
      linarith
    have hmn : (n : ℝ) ≤ α * (m : ℝ) := hzSec
    have hstrip : |(n : ℝ) - r * (m : ℝ)| < δ * (m : ℝ) := hzS
    have hlowm := hlow m n hm1 hmn hstrip
    have hfN : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f ≤ (N : ℝ) := by rw [hzf]; exact hkN
    by_cases hM₀m : M₀ ≤ m
    · have hCterm : C * (m : ℝ) ^ (d - 2) ≤ c₁ / 4 * (m : ℝ) ^ (d - 1) := by
        have h1 : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 2) * (m : ℝ) := by
          have h2 : d - 1 = (d - 2) + 1 := by omega
          conv_lhs => rw [h2]
          exact pow_succ _ _
        have h2 : 0 ≤ (m : ℝ) ^ (d - 2) := by positivity
        have h3 : C ≤ c₁ / 4 * (m : ℝ) := by
          have h4 := (div_le_iff₀ hc₁).mp hM₀
          have h5 : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM₀m
          have h6 : (M₀ : ℝ) * c₁ ≤ (m : ℝ) * c₁ := mul_le_mul_of_nonneg_right h5 (le_of_lt hc₁)
          linarith
        rw [h1]
        calc C * (m : ℝ) ^ (d - 2) ≤ c₁ / 4 * (m : ℝ) * (m : ℝ) ^ (d - 2) :=
              mul_le_mul_of_nonneg_right h3 h2
          _ = c₁ / 4 * ((m : ℝ) ^ (d - 2) * (m : ℝ)) := by ring
      have hsq : c₂ / 2 * |(n : ℝ) - r * (m : ℝ)| ^ j * (m : ℝ) ^ (d - j)
          ≤ (N : ℝ) - c₁ / 4 * (m : ℝ) ^ (d - 1) := by
        linarith [hlowm, hfN, hCterm]
      have hm2 : (m : ℝ) ^ 2 ≤ 4 * (N : ℝ) / c₁ := by
        have h1 : c₁ / 4 * (m : ℝ) ^ (d - 1) ≤ (N : ℝ) := by
          have h2 : 0 ≤ c₂ / 2 * |(n : ℝ) - r * (m : ℝ)| ^ j * (m : ℝ) ^ (d - j) := by positivity
          linarith
        have h2 : (m : ℝ) ^ (d - 1) ≤ 4 * (N : ℝ) / c₁ := by
          rw [le_div_iff₀ hc₁]; linarith
        have h3 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ (d - 1) :=
          pow_le_pow_right₀ (by exact_mod_cast hm1) (by omega)
        linarith
      have hmM₂ : m ≤ M₂ := by
        have h1 : (m : ℝ) ≤ Real.sqrt (4 * (N : ℝ) / c₁) := by
          have h2 := Real.sqrt_le_sqrt hm2
          rwa [Real.sqrt_sq (by positivity)] at h2
        have h3 : m ≤ Nat.floor (Real.sqrt (4 * (N : ℝ) / c₁)) := Nat.le_floor h1
        simp only [M₂]; omega
      have hU : |(n : ℝ) - r * (m : ℝ)| ≤ U m := by
        have h1 : |(n : ℝ) - r * (m : ℝ)| ^ j ≤ 2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - j)) := by
          rw [le_div_iff₀ (by positivity)]
          calc |(n : ℝ) - r * (m : ℝ)| ^ j * (c₂ * (m : ℝ) ^ (d - j))
              = c₂ * (m : ℝ) ^ (d - j) * |(n : ℝ) - r * (m : ℝ)| ^ j := by ring
            _ = 2 * (c₂ / 2 * |(n : ℝ) - r * (m : ℝ)| ^ j * (m : ℝ) ^ (d - j)) := by ring
            _ ≤ 2 * ((N : ℝ) - c₁ / 4 * (m : ℝ) ^ (d - 1)) :=
                mul_le_mul_of_nonneg_left hsq (by norm_num)
            _ ≤ 2 * (N : ℝ) := by
                have h1c : 0 ≤ c₁ / 4 * (m : ℝ) ^ (d - 1) := by positivity
                linarith
        have h2 : |(n : ℝ) - r * (m : ℝ)|
            ≤ (2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - j))) ^ (1 / (j : ℝ)) := by
          have h2a : (|(n : ℝ) - r * (m : ℝ)| ^ j) ^ (1 / (j : ℝ))
              ≤ (2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - j))) ^ (1 / (j : ℝ)) :=
            Real.rpow_le_rpow (by positivity) h1 (by positivity)
          have h2b : (|(n : ℝ) - r * (m : ℝ)| ^ j) ^ (1 / (j : ℝ)) = |(n : ℝ) - r * (m : ℝ)| := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            have h2c : ((j : ℕ) : ℝ) * (1 / (j : ℝ)) = 1 := by
              have h2d : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
              field_simp
            rw [h2c, Real.rpow_one]
          rw [h2b] at h2a
          exact h2a
        have h3 : 0 ≤ δ * (M₀ : ℝ) := by positivity
        have h6 : 0 ≤ δ * (M₀ : ℝ) := by positivity
        simp only [U]
        linarith
      exact ⟨hm1, hmM₂, hU⟩
    · have hmM₀ : m < M₀ := Nat.lt_of_not_le hM₀m
      refine ⟨hm1, by simp only [M₂]; omega, ?_⟩
      have h1 : δ * (m : ℝ) ≤ δ * (M₀ : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_lt hmM₀)) (le_of_lt hδ)
      have h2 : 0 ≤ (2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - j))) ^ (1 / (j : ℝ)) := by positivity
      simp only [U]
      linarith
  have hsub : (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ)) ⊆
      (Finset.Icc 1 M₂).biUnion (fun m =>
        ({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - U m)) (Nat.ceil (r * (m : ℝ) + U m))) := by
    intro z hz
    obtain ⟨hm1, hmM₂, hU⟩ := hmem z hz
    refine Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_Icc.mpr ⟨hm1, hmM₂⟩, ?_⟩
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    have hlo : Nat.floor (r * (z.1 : ℝ) - U z.1) ≤ z.2 := by
      have h1 : r * (z.1 : ℝ) - U z.1 ≤ (z.2 : ℝ) := by linarith [(abs_le.mp hU).1]
      have h2 : Nat.floor (r * (z.1 : ℝ) - U z.1) ≤ Nat.floor (z.2 : ℝ) := Nat.floor_mono h1
      have h3 : Nat.floor (z.2 : ℝ) = z.2 := by simp
      omega
    have hhi : z.2 ≤ Nat.ceil (r * (z.1 : ℝ) + U z.1) := by
      have h1 : (z.2 : ℝ) ≤ r * (z.1 : ℝ) + U z.1 := by linarith [(abs_le.mp hU).2]
      have h2 : (z.2 : ℝ) ≤ (Nat.ceil (r * (z.1 : ℝ) + U z.1) : ℝ) := le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    exact ⟨rfl, hlo, hhi⟩
  have hcard : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 M₂, (2 * U m + 3) := by
    have h1a := Finset.card_biUnion_le (s := Finset.Icc 1 M₂)
      (t := fun m => ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - U m)) (Nat.ceil (r * (m : ℝ) + U m)))
    have h1b : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
        |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
        ≤ ((∑ m ∈ Finset.Icc 1 M₂, (({m} : Finset ℕ) ×ˢ Finset.Icc
            (Nat.floor (r * (m : ℝ) - U m)) (Nat.ceil (r * (m : ℝ) + U m))).card : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) h1a
    refine le_trans h1b ?_
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro m hm
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      have : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      exact_mod_cast this
    have hUm : 0 ≤ U m := by
      simp only [U]
      have h1 : 0 ≤ (2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - j))) ^ (1 / (j : ℝ)) := by positivity
      have h2 : 0 ≤ δ * (M₀ : ℝ) := by positivity
      linarith
    exact card_Icc_strip_le (by positivity) hUm
  have hsum : ∑ m ∈ Finset.Icc 1 M₂, (2 * U m + 3)
      ≤ (M₂ : ℝ) * (2 * (2 / c₂) ^ (1 / (j : ℝ)) * (N : ℝ) ^ (1 / (j : ℝ))
        + 2 * δ * (M₀ : ℝ) + 3) := by
    have h1 : ∑ m ∈ Finset.Icc 1 M₂, (2 * U m + 3)
        ≤ ∑ _m ∈ Finset.Icc 1 M₂, (2 * (2 / c₂) ^ (1 / (j : ℝ)) * (N : ℝ) ^ (1 / (j : ℝ))
            + 2 * δ * (M₀ : ℝ) + 3) := by
      apply Finset.sum_le_sum
      intro m hm
      simp only [U]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
        have : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        exact_mod_cast this
      have h1a : (2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - j))) ^ (1 / (j : ℝ))
          ≤ (2 / c₂) ^ (1 / (j : ℝ)) * (N : ℝ) ^ (1 / (j : ℝ)) := by
        have h1b : 2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - j)) ≤ 2 * (N : ℝ) / c₂ := by
          have h1c : c₂ ≤ c₂ * (m : ℝ) ^ (d - j) := by
            have h1d : 1 ≤ (m : ℝ) ^ (d - j) := one_le_pow₀ hm1
            nlinarith
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1c
        have h1e : (2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - j))) ^ (1 / (j : ℝ))
            ≤ (2 * (N : ℝ) / c₂) ^ (1 / (j : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h1b (by positivity)
        have h1f : (2 * (N : ℝ) / c₂) ^ (1 / (j : ℝ))
            = (2 / c₂) ^ (1 / (j : ℝ)) * (N : ℝ) ^ (1 / (j : ℝ)) := by
          have h1g : 2 * (N : ℝ) / c₂ = (2 / c₂) * (N : ℝ) := by ring
          rw [h1g, Real.mul_rpow (by positivity) (by positivity)]
        rw [h1f] at h1e
        exact h1e
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (Finset.Icc 1 M₂).card = M₂ := by rw [Nat.card_Icc]; omega
    rw [h2] at h1
    linarith
  have hM₂le : (M₂ : ℝ) ≤ K' * Real.sqrt (N : ℝ) := by
    have h1 : (M₂ : ℝ) ≤ (M₀ : ℝ) + Real.sqrt (4 * (N : ℝ) / c₁) := by
      simp only [M₂]; push_cast
      have h2 : ((Nat.floor (Real.sqrt (4 * (N : ℝ) / c₁)) : ℕ) : ℝ)
          ≤ Real.sqrt (4 * (N : ℝ) / c₁) := Nat.floor_le (by positivity)
      linarith
    have h2 : Real.sqrt (4 * (N : ℝ) / c₁) = Real.sqrt (4 / c₁) * Real.sqrt (N : ℝ) := by
      have h3 : 4 * (N : ℝ) / c₁ = (4 / c₁) * (N : ℝ) := by ring
      rw [h3, Real.sqrt_mul (by positivity)]
    have h3 : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
    have h4 : 0 ≤ Real.sqrt (4 / c₁) * Real.sqrt (N : ℝ) := by positivity
    have h5 : (M₀ : ℝ) ≤ (M₀ : ℝ) * Real.sqrt (N : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg M₀) h3
    simp only [K']
    linarith
  have hfinal : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
      ≤ A * (N : ℝ) ^ (5 / 6 : ℝ) := by
    have h1 : (M₂ : ℝ) * (2 * (2 / c₂) ^ (1 / (j : ℝ)) * (N : ℝ) ^ (1 / (j : ℝ))
        + 2 * δ * (M₀ : ℝ) + 3)
        ≤ K' * Real.sqrt (N : ℝ) * (2 * (2 / c₂) ^ (1 / (j : ℝ)) * (N : ℝ) ^ (1 / (j : ℝ))
            + 2 * δ * (M₀ : ℝ) + 3) :=
      mul_le_mul_of_nonneg_right hM₂le (by positivity)
    have h2 : K' * Real.sqrt (N : ℝ) * (2 * (2 / c₂) ^ (1 / (j : ℝ)) * (N : ℝ) ^ (1 / (j : ℝ))
        + 2 * δ * (M₀ : ℝ) + 3)
        = 2 * K' * (2 / c₂) ^ (1 / (j : ℝ)) * (Real.sqrt (N : ℝ) * (N : ℝ) ^ (1 / (j : ℝ)))
          + K' * (2 * δ * (M₀ : ℝ) + 3) * Real.sqrt (N : ℝ) := by ring
    have h3 : Real.sqrt (N : ℝ) * (N : ℝ) ^ (1 / (j : ℝ)) ≤ (N : ℝ) ^ (5 / 6 : ℝ) := by
      have h3a : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
      rw [h3a, ← Real.rpow_add (by positivity)]
      have h3b : (1 / 2 : ℝ) + 1 / (j : ℝ) ≤ 5 / 6 := by
        have h3c : (1 : ℝ) / (j : ℝ) ≤ 1 / 3 := by
          have h3d : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
          have h3e : (0 : ℝ) < (j : ℝ) := by linarith
          exact one_div_le_one_div_of_le (by norm_num) h3d
        linarith
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h3b
    have h4 : Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (5 / 6 : ℝ) := by
      have h4a : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
      rw [h4a]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)
    have h5 : 0 ≤ 2 * K' * (2 / c₂) ^ (1 / (j : ℝ)) := by positivity
    have h6 : 0 ≤ K' * (2 * δ * (M₀ : ℝ) + 3) := by positivity
    have h7 := mul_le_mul_of_nonneg_left h3 h5
    have h8 := mul_le_mul_of_nonneg_left h4 h6
    simp only [A]
    linarith
  exact hfinal

theorem strip_card_le_one {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 3 ≤ f.totalDegree)
    {r : ℝ} (hr0 : 0 ≤ r) {R : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) * R)
    (hR : R.eval r ≠ 0)
    (hP : 0 < (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)).eval r) :
    ∃ (δ K : ℝ), 0 < δ ∧ 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
        ≤ K * (N : ℝ) ^ ((f.totalDegree : ℝ) / (2 * ((f.totalDegree - 1 : ℕ) : ℝ))) := by
  set d := f.totalDegree
  set Q := sliceOne (MvPolynomial.homogeneousComponent d f)
  set c₁ : ℝ := (sliceOne (MvPolynomial.homogeneousComponent (d - 1) f)).eval r
  set c₂ : ℝ := |R.eval r|
  have hc₁ : 0 < c₁ := hP
  have hc₂ : 0 < c₂ := abs_pos.mpr hR
  have hQnn : ∀ t ∈ Set.Icc (0 : ℝ) α, 0 ≤ Q.eval t :=
    sliceOne_top_nonneg f hbij (by omega)
  have hQ' : Q = (Polynomial.X - Polynomial.C r) ^ 1 * R := by
    rw [hQ]; simp
  obtain ⟨δ, C, hδ, hC0, hlow⟩ :=
    strip_lower_bound_refined_abs f (j := 1) (by omega) hQ' hR hP hd hQnn
  set M₀ : ℕ := Nat.ceil (4 * C / c₁) + 1
  have hM₀ : 4 * C / c₁ ≤ (M₀ : ℝ) := by
    have h1 : 4 * C / c₁ ≤ (Nat.ceil (4 * C / c₁) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 * C / c₁) : ℝ) + 1 ≤ (M₀ : ℝ) := by
      simp only [M₀]; push_cast; linarith
    linarith
  set K' : ℝ := (M₀ : ℝ) + (4 / c₁) ^ (1 / ((d - 1 : ℕ) : ℝ))
  have hK'0 : 0 ≤ K' := by
    have h1 : 0 ≤ (4 / c₁) ^ (1 / ((d - 1 : ℕ) : ℝ)) := by positivity
    positivity
  set A : ℝ := 4 * Real.sqrt (2 * δ / c₂) * Real.sqrt K' + (2 * δ * (M₀ : ℝ) + 3) * K'
  have hA0 : 0 ≤ A := by
    have h1 : 0 ≤ Real.sqrt (2 * δ / c₂) := Real.sqrt_nonneg _
    have h2 : 0 ≤ Real.sqrt K' := Real.sqrt_nonneg _
    positivity
  refine ⟨δ, A, hδ, hA0, fun N hN => ?_⟩
  set M₂ : ℕ := M₀ + Nat.floor ((4 * (N : ℝ) / c₁) ^ (1 / ((d - 1 : ℕ) : ℝ)))
  set U : ℕ → ℝ := fun m =>
    Real.sqrt (2 * δ * (N : ℝ) / c₂) / Real.sqrt ((m : ℝ) ^ (d - 2)) + δ * (M₀ : ℝ)
  have hmem : ∀ z ∈ (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ)),
      1 ≤ z.1 ∧ z.1 ≤ M₂ ∧ |(z.2 : ℝ) - r * (z.1 : ℝ)| ≤ U z.1 := by
    intro z hz
    obtain ⟨hzL, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzL
    obtain ⟨hzSec, hzf⟩ := sectorInv_spec f hbij k
    have hkN : (k : ℝ) ≤ (N : ℝ) := by
      have : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact_mod_cast this
    set m : ℕ := (sectorInv f hbij k).1
    set n : ℕ := (sectorInv f hbij k).2
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hm0' : m = 0 := by omega
      have hzS' : |(n : ℝ) - r * (m : ℝ)| < δ * (m : ℝ) := hzS
      rw [hm0'] at hzS'
      simp only [Nat.cast_zero, mul_zero, sub_zero] at hzS'
      have hposn : 0 ≤ |(n : ℝ)| := abs_nonneg _
      linarith
    have hmn : (n : ℝ) ≤ α * (m : ℝ) := hzSec
    have hstrip : |(n : ℝ) - r * (m : ℝ)| < δ * (m : ℝ) := hzS
    have hlowm := hlow m n hm1 hmn hstrip
    have hfN : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f ≤ (N : ℝ) := by rw [hzf]; exact hkN
    by_cases hM₀m : M₀ ≤ m
    · have hCterm : C * (m : ℝ) ^ (d - 2) ≤ c₁ / 4 * (m : ℝ) ^ (d - 1) := by
        have h1 : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 2) * (m : ℝ) := by
          have h2 : d - 1 = (d - 2) + 1 := by omega
          conv_lhs => rw [h2]
          exact pow_succ _ _
        have h2 : 0 ≤ (m : ℝ) ^ (d - 2) := by positivity
        have h3 : C ≤ c₁ / 4 * (m : ℝ) := by
          have h4 := (div_le_iff₀ hc₁).mp hM₀
          have h5 : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM₀m
          have h6 : (M₀ : ℝ) * c₁ ≤ (m : ℝ) * c₁ := mul_le_mul_of_nonneg_right h5 (le_of_lt hc₁)
          linarith
        rw [h1]
        calc C * (m : ℝ) ^ (d - 2) ≤ c₁ / 4 * (m : ℝ) * (m : ℝ) ^ (d - 2) :=
              mul_le_mul_of_nonneg_right h3 h2
          _ = c₁ / 4 * ((m : ℝ) ^ (d - 2) * (m : ℝ)) := by ring
      have hsq : c₂ / 2 * |(n : ℝ) - r * (m : ℝ)| ^ 1 * (m : ℝ) ^ (d - 1)
          ≤ (N : ℝ) - c₁ / 4 * (m : ℝ) ^ (d - 1) := by
        linarith [hlowm, hfN, hCterm]
      have hmd : (m : ℝ) ^ (d - 1) ≤ 4 * (N : ℝ) / c₁ := by
        have h1 : c₁ / 4 * (m : ℝ) ^ (d - 1) ≤ (N : ℝ) := by
          have h2 : 0 ≤ c₂ / 2 * |(n : ℝ) - r * (m : ℝ)| ^ 1 * (m : ℝ) ^ (d - 1) := by positivity
          linarith
        rw [le_div_iff₀ hc₁]; linarith
      have hmM₂ : m ≤ M₂ := by
        have h1 : (m : ℝ) ≤ (4 * (N : ℝ) / c₁) ^ (1 / ((d - 1 : ℕ) : ℝ)) := by
          have h2 : ((m : ℝ) ^ (d - 1)) ^ (1 / ((d - 1 : ℕ) : ℝ))
              ≤ (4 * (N : ℝ) / c₁) ^ (1 / ((d - 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hmd (by positivity)
          have h3 : ((m : ℝ) ^ (d - 1)) ^ (1 / ((d - 1 : ℕ) : ℝ)) = (m : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            have h4 : ((d - 1 : ℕ) : ℝ) * (1 / ((d - 1 : ℕ) : ℝ)) = 1 := by
              have h5 : ((d - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 1 ≠ 0)
              field_simp
            rw [h4, Real.rpow_one]
          linarith
        have h3 : m ≤ Nat.floor ((4 * (N : ℝ) / c₁) ^ (1 / ((d - 1 : ℕ) : ℝ))) := Nat.le_floor h1
        simp only [M₂]; omega
      have hU : |(n : ℝ) - r * (m : ℝ)| ≤ U m := by
        have h1 : |(n : ℝ) - r * (m : ℝ)| * (m : ℝ) ^ (d - 1) ≤ 2 * (N : ℝ) / c₂ := by
          rw [le_div_iff₀ hc₂]
          have h1c : 0 ≤ c₁ / 4 * (m : ℝ) ^ (d - 1) := by positivity
          have h1a : c₂ / 2 * |(n : ℝ) - r * (m : ℝ)| ^ 1 * (m : ℝ) ^ (d - 1) ≤ (N : ℝ) := by
            linarith
          have h1b : |(n : ℝ) - r * (m : ℝ)| * (m : ℝ) ^ (d - 1) * c₂
              = 2 * (c₂ / 2 * |(n : ℝ) - r * (m : ℝ)| ^ 1 * (m : ℝ) ^ (d - 1)) := by ring
          linarith
        have h2 : |(n : ℝ) - r * (m : ℝ)| ≤ 2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - 1)) := by
          rw [le_div_iff₀ (by positivity)]
          have h2a : |(n : ℝ) - r * (m : ℝ)| * (c₂ * (m : ℝ) ^ (d - 1))
              = |(n : ℝ) - r * (m : ℝ)| * (m : ℝ) ^ (d - 1) * c₂ := by ring
          rw [h2a]
          rw [le_div_iff₀ hc₂] at h1
          exact h1
        have h3 : |(n : ℝ) - r * (m : ℝ)| ^ 2 ≤ 2 * δ * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - 2)) := by
          have h3a : |(n : ℝ) - r * (m : ℝ)| ^ 2
              ≤ δ * (m : ℝ) * (2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - 1))) := by
            have h3b : |(n : ℝ) - r * (m : ℝ)| ≤ δ * (m : ℝ) := le_of_lt hstrip
            have h3c : 0 ≤ |(n : ℝ) - r * (m : ℝ)| := abs_nonneg _
            have h3d : 0 ≤ δ * (m : ℝ) := by positivity
            have h3e := mul_le_mul h3b h2 h3c h3d
            linarith
          have h3f : δ * (m : ℝ) * (2 * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - 1)))
              = 2 * δ * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - 2)) := by
            have h3g : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 2) * (m : ℝ) := by
              have h3h : d - 1 = (d - 2) + 1 := by omega
              conv_lhs => rw [h3h]
              exact pow_succ _ _
            rw [h3g]
            have h3i : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
            have h3j : (m : ℝ) ^ (d - 2) ≠ 0 := by positivity
            have h3k : c₂ ≠ 0 := ne_of_gt hc₂
            field_simp
          linarith
        have h4 : |(n : ℝ) - r * (m : ℝ)| ≤ Real.sqrt (2 * δ * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - 2))) := by
          have h4a := Real.sqrt_le_sqrt h3
          rwa [Real.sqrt_sq (abs_nonneg _)] at h4a
        have h5 : Real.sqrt (2 * δ * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - 2)))
            = Real.sqrt (2 * δ * (N : ℝ) / c₂) / Real.sqrt ((m : ℝ) ^ (d - 2)) := by
          have h5a : 2 * δ * (N : ℝ) / (c₂ * (m : ℝ) ^ (d - 2))
              = (2 * δ * (N : ℝ) / c₂) / (m : ℝ) ^ (d - 2) := by ring
          rw [h5a, Real.sqrt_div (by positivity)]
        have h6 : 0 ≤ δ * (M₀ : ℝ) := by positivity
        simp only [U]
        linarith
      exact ⟨hm1, hmM₂, hU⟩
    · have hmM₀ : m < M₀ := Nat.lt_of_not_le hM₀m
      refine ⟨hm1, by simp only [M₂]; omega, ?_⟩
      have h1 : |(n : ℝ) - r * (m : ℝ)| < δ * (m : ℝ) := hstrip
      have h2 : δ * (m : ℝ) ≤ δ * (M₀ : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_lt hmM₀)) (le_of_lt hδ)
      have h3 : 0 ≤ Real.sqrt (2 * δ * (N : ℝ) / c₂) / Real.sqrt ((m : ℝ) ^ (d - 2)) := by positivity
      simp only [U]
      linarith
  have hsub : (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ)) ⊆
      (Finset.Icc 1 M₂).biUnion (fun m =>
        ({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - U m)) (Nat.ceil (r * (m : ℝ) + U m))) := by
    intro z hz
    obtain ⟨hm1, hmM₂, hU⟩ := hmem z hz
    refine Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_Icc.mpr ⟨hm1, hmM₂⟩, ?_⟩
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    have hlo : Nat.floor (r * (z.1 : ℝ) - U z.1) ≤ z.2 := by
      have h1 : r * (z.1 : ℝ) - U z.1 ≤ (z.2 : ℝ) := by linarith [(abs_le.mp hU).1]
      have h2 : Nat.floor (r * (z.1 : ℝ) - U z.1) ≤ Nat.floor (z.2 : ℝ) := Nat.floor_mono h1
      have h3 : Nat.floor (z.2 : ℝ) = z.2 := by simp
      omega
    have hhi : z.2 ≤ Nat.ceil (r * (z.1 : ℝ) + U z.1) := by
      have h1 : (z.2 : ℝ) ≤ r * (z.1 : ℝ) + U z.1 := by linarith [(abs_le.mp hU).2]
      have h2 : (z.2 : ℝ) ≤ (Nat.ceil (r * (z.1 : ℝ) + U z.1) : ℝ) := le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    exact ⟨rfl, hlo, hhi⟩
  have hcard : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 M₂, (2 * U m + 3) := by
    have h1a := Finset.card_biUnion_le (s := Finset.Icc 1 M₂)
      (t := fun m => ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - U m)) (Nat.ceil (r * (m : ℝ) + U m)))
    have h1b : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
        |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
        ≤ ((∑ m ∈ Finset.Icc 1 M₂, (({m} : Finset ℕ) ×ˢ Finset.Icc
            (Nat.floor (r * (m : ℝ) - U m)) (Nat.ceil (r * (m : ℝ) + U m))).card : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) h1a
    refine le_trans h1b ?_
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro m hm
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    have hUm : 0 ≤ U m := by
      simp only [U]
      have h1 : 0 ≤ Real.sqrt (2 * δ * (N : ℝ) / c₂) / Real.sqrt ((m : ℝ) ^ (d - 2)) := by positivity
      have h2 : 0 ≤ δ * (M₀ : ℝ) := by positivity
      linarith
    exact card_Icc_strip_le (by positivity) hUm
  have hsum : ∑ m ∈ Finset.Icc 1 M₂, (2 * U m + 3)
      ≤ 4 * Real.sqrt (2 * δ * (N : ℝ) / c₂) * Real.sqrt (M₂ : ℝ)
        + (2 * δ * (M₀ : ℝ) + 3) * (M₂ : ℝ) := by
    have h1 : ∑ m ∈ Finset.Icc 1 M₂, (2 * U m + 3)
        = 2 * Real.sqrt (2 * δ * (N : ℝ) / c₂) *
            ∑ m ∈ Finset.Icc 1 M₂, (1 / Real.sqrt ((m : ℝ) ^ (d - 2)))
          + ∑ _m ∈ Finset.Icc 1 M₂, (2 * δ * (M₀ : ℝ) + 3) := by
      have h1a : ∑ m ∈ Finset.Icc 1 M₂, (2 * U m + 3)
          = ∑ m ∈ Finset.Icc 1 M₂, (2 * Real.sqrt (2 * δ * (N : ℝ) / c₂) *
              (1 / Real.sqrt ((m : ℝ) ^ (d - 2))) + (2 * δ * (M₀ : ℝ) + 3)) := by
        apply Finset.sum_congr rfl
        intro m _
        simp only [U]
        ring
      rw [h1a, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ m ∈ Finset.Icc 1 M₂, (1 / Real.sqrt ((m : ℝ) ^ (d - 2)))
        ≤ 2 * Real.sqrt (M₂ : ℝ) := by
      have h2a : ∑ m ∈ Finset.Icc 1 M₂, (1 / Real.sqrt ((m : ℝ) ^ (d - 2)))
          ≤ ∑ m ∈ Finset.Icc 1 M₂, (1 / Real.sqrt (m : ℝ)) := by
        apply Finset.sum_le_sum
        intro m hm
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
          have : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          exact_mod_cast this
        have h2b : (m : ℝ) ≤ (m : ℝ) ^ (d - 2) := by
          have h2b' : (m : ℝ) ^ 1 ≤ (m : ℝ) ^ (d - 2) := pow_le_pow_right₀ hm1 (by omega)
          rwa [pow_one] at h2b'
        have h2c : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) ^ (d - 2)) := Real.sqrt_le_sqrt h2b
        exact one_div_le_one_div_of_le (by positivity) h2c
      exact le_trans h2a (sum_Icc_inv_sqrt_le M₂)
    have h3 : ∑ _m ∈ Finset.Icc 1 M₂, (2 * δ * (M₀ : ℝ) + 3) = (2 * δ * (M₀ : ℝ) + 3) * (M₂ : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have h3a : (Finset.Icc 1 M₂).card = M₂ := by rw [Nat.card_Icc]; omega
      rw [h3a]; ring
    have h4 : 0 ≤ 2 * Real.sqrt (2 * δ * (N : ℝ) / c₂) := by positivity
    have h5 := mul_le_mul_of_nonneg_left h2 h4
    linarith
  have hM₂le : (M₂ : ℝ) ≤ K' * (N : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) := by
    have h1 : (M₂ : ℝ) ≤ (M₀ : ℝ) + (4 * (N : ℝ) / c₁) ^ (1 / ((d - 1 : ℕ) : ℝ)) := by
      simp only [M₂]; push_cast
      have h2 : ((Nat.floor ((4 * (N : ℝ) / c₁) ^ (1 / ((d - 1 : ℕ) : ℝ))) : ℕ) : ℝ)
          ≤ (4 * (N : ℝ) / c₁) ^ (1 / ((d - 1 : ℕ) : ℝ)) := Nat.floor_le (by positivity)
      linarith
    have h2 : (4 * (N : ℝ) / c₁) ^ (1 / ((d - 1 : ℕ) : ℝ))
        = (4 / c₁) ^ (1 / ((d - 1 : ℕ) : ℝ)) * (N : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) := by
      have h3 : 4 * (N : ℝ) / c₁ = (4 / c₁) * (N : ℝ) := by ring
      rw [h3, Real.mul_rpow (by positivity) (by positivity)]
    have h3 : 1 ≤ (N : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
    have h4 : (M₀ : ℝ) ≤ (M₀ : ℝ) * (N : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) :=
      le_mul_of_one_le_right (Nat.cast_nonneg M₀) h3
    simp only [K']
    linarith
  have hfinal : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
      ≤ A * (N : ℝ) ^ ((d : ℝ) / (2 * ((d - 1 : ℕ) : ℝ))) := by
    set e : ℝ := (d : ℝ) / (2 * ((d - 1 : ℕ) : ℝ))
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hk0 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
    have hsqrtM : Real.sqrt (M₂ : ℝ) ≤ Real.sqrt K' * (N : ℝ) ^ (1 / (2 * ((d - 1 : ℕ) : ℝ))) := by
      have h1 : Real.sqrt (M₂ : ℝ) ≤ Real.sqrt (K' * (N : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ))) :=
        Real.sqrt_le_sqrt hM₂le
      have h2 : Real.sqrt (K' * (N : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)))
          = Real.sqrt K' * Real.sqrt ((N : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ))) :=
        Real.sqrt_mul hK'0 _
      have h3 : Real.sqrt ((N : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ))) = (N : ℝ) ^ (1 / (2 * ((d - 1 : ℕ) : ℝ))) := by
        have h3a : Real.sqrt ((N : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)))
            = ((N : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ))) ^ (1 / 2 : ℝ) :=
          Real.sqrt_eq_rpow _
        rw [h3a, ← Real.rpow_mul (by positivity)]
        have h3b : (1 / ((d - 1 : ℕ) : ℝ)) * (1 / 2 : ℝ) = 1 / (2 * ((d - 1 : ℕ) : ℝ)) := by ring
        rw [h3b]
      rw [h2, h3] at h1
      exact h1
    have hNhalf : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / (2 * ((d - 1 : ℕ) : ℝ))) ≤ (N : ℝ) ^ e := by
      rw [← Real.rpow_add (by positivity)]
      have h1 : (1 / 2 : ℝ) + 1 / (2 * ((d - 1 : ℕ) : ℝ)) = e := by
        have h2 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          exact_mod_cast (Nat.cast_sub (by omega : 1 ≤ d))
        have h3 : ((d - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk0
        simp only [e]
        rw [h2]
        have h4 : (d : ℝ) - 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [h1]
    have hNexp : (N : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) ≤ (N : ℝ) ^ e := by
      apply Real.rpow_le_rpow_of_exponent_le hN1
      have h3 : (1 : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) / (2 * ((d - 1 : ℕ) : ℝ)) := by
        rw [div_le_div_iff₀ hk0 (by positivity)]
        have h4 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have h5 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          exact_mod_cast (Nat.cast_sub (by omega : 1 ≤ d))
        rw [h5]
        have h6 : (2 : ℝ) ≤ (d : ℝ) := by linarith
        have h7 : (2 : ℝ) * ((d : ℝ) - 1) ≤ (d : ℝ) * ((d : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right h6 (by linarith)
        linarith
      exact h3
    have hsqN : Real.sqrt (2 * δ * (N : ℝ) / c₂) = Real.sqrt (2 * δ / c₂) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : 2 * δ * (N : ℝ) / c₂ = (2 * δ / c₂) * (N : ℝ) := by ring
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (N : ℝ)]
    have hM₂e : (M₂ : ℝ) ≤ K' * (N : ℝ) ^ e :=
      le_trans hM₂le (mul_le_mul_of_nonneg_left hNexp hK'0)
    calc (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
            |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 M₂, (2 * U m + 3) := hcard
      _ ≤ 4 * Real.sqrt (2 * δ * (N : ℝ) / c₂) * Real.sqrt (M₂ : ℝ)
          + (2 * δ * (M₀ : ℝ) + 3) * (M₂ : ℝ) := hsum
      _ = 4 * (Real.sqrt (2 * δ / c₂) * (N : ℝ) ^ (1 / 2 : ℝ)) * Real.sqrt (M₂ : ℝ)
          + (2 * δ * (M₀ : ℝ) + 3) * (M₂ : ℝ) := by rw [hsqN]
      _ ≤ 4 * (Real.sqrt (2 * δ / c₂) * (N : ℝ) ^ (1 / 2 : ℝ))
          * (Real.sqrt K' * (N : ℝ) ^ (1 / (2 * ((d - 1 : ℕ) : ℝ))))
          + (2 * δ * (M₀ : ℝ) + 3) * (M₂ : ℝ) := by
          have h1 : 0 ≤ 4 * (Real.sqrt (2 * δ / c₂) * (N : ℝ) ^ (1 / 2 : ℝ)) := by positivity
          have h2 := mul_le_mul_of_nonneg_left hsqrtM h1
          have h3 : 0 ≤ (2 * δ * (M₀ : ℝ) + 3) := by positivity
          linarith
      _ = 4 * Real.sqrt (2 * δ / c₂) * Real.sqrt K' *
            ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / (2 * ((d - 1 : ℕ) : ℝ))))
          + (2 * δ * (M₀ : ℝ) + 3) * (M₂ : ℝ) := by ring
      _ ≤ 4 * Real.sqrt (2 * δ / c₂) * Real.sqrt K' * (N : ℝ) ^ e
          + (2 * δ * (M₀ : ℝ) + 3) * (M₂ : ℝ) := by
          have h1 : 0 ≤ 4 * Real.sqrt (2 * δ / c₂) * Real.sqrt K' := by positivity
          have h2 := mul_le_mul_of_nonneg_left hNhalf h1
          linarith
      _ ≤ 4 * Real.sqrt (2 * δ / c₂) * Real.sqrt K' * (N : ℝ) ^ e
          + (2 * δ * (M₀ : ℝ) + 3) * (K' * (N : ℝ) ^ e) := by
          have h1 : 0 ≤ (2 * δ * (M₀ : ℝ) + 3) := by positivity
          have h2 := mul_le_mul_of_nonneg_left hM₂e h1
          linarith
      _ = A * (N : ℝ) ^ e := by simp only [A]; ring
  exact hfinal

theorem exists_bound_Icc (S : Polynomial ℝ) (α : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc (0 : ℝ) α, |S.eval s| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn S.continuous.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun s hs => ?_⟩
  have h1 := hB s hs
  have h2 : |S.eval s| ≤ B := by simpa [Real.norm_eq_abs] using h1
  exact le_trans h2 (le_max_left _ _)

theorem strip_raw_d2_gen (f : MvPolynomial (Fin 2) ℝ)
    {r : ℝ} {R S₁ : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    (hd : 3 ≤ f.totalDegree) (α : ℝ) :
    ∃ (B₄ B₂ B₃ C₀ : ℝ), 0 ≤ B₄ ∧ 0 ≤ B₂ ∧ 0 ≤ B₃ ∧ 0 ≤ C₀ ∧
      ∀ m n : ℕ, 1 ≤ m → (n : ℝ) ≤ α * (m : ℝ) →
        (R.eval r * ((n : ℝ) - r * (m : ℝ)) ^ 2 + S₁.eval r * ((n : ℝ) - r * (m : ℝ))
          + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r)
            * (m : ℝ) ^ (f.totalDegree - 2)
          - (B₄ * |(n : ℝ) - r * (m : ℝ)| ^ 3 + B₂ * ((n : ℝ) - r * (m : ℝ)) ^ 2
              + B₃ * |(n : ℝ) - r * (m : ℝ)| + C₀) * (m : ℝ) ^ (f.totalDegree - 3)
        ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
  set d := f.totalDegree
  set P : ℕ → Polynomial ℝ := fun i => sliceOne (MvPolynomial.homogeneousComponent i f)
  set c₂ : ℝ := R.eval r
  set b₁ : ℝ := S₁.eval r
  set b₂ : ℝ := (P (d - 2)).eval r
  have hBex : ∀ i, ∃ Bi : ℝ, 0 ≤ Bi ∧ ∀ s ∈ Set.Icc (0 : ℝ) α, |(P i).eval s| ≤ Bi := by
    intro i
    obtain ⟨Bi, hBi⟩ := isCompact_Icc.exists_bound_of_continuousOn (P i).continuous.continuousOn
    refine ⟨max Bi 0, le_max_right _ _, fun s hs => ?_⟩
    have h1 := hBi s hs
    have h2 : |(P i).eval s| ≤ Bi := by simpa [Real.norm_eq_abs] using h1
    exact le_trans h2 (le_max_left _ _)
  choose B hB0 hB using hBex
  obtain ⟨S₄, hS₄⟩ : ∃ S₄ : Polynomial ℝ, R = (Polynomial.X - Polynomial.C r) * S₄ + Polynomial.C c₂ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ R - Polynomial.C c₂ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [c₂])
    obtain ⟨S₄, hS₄⟩ := h1
    exact ⟨S₄, by linear_combination hS₄⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂ : Polynomial ℝ, S₁ = (Polynomial.X - Polynomial.C r) * S₂ + Polynomial.C b₁ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ S₁ - Polynomial.C b₁ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [b₁])
    obtain ⟨S₂, hS₂⟩ := h1
    exact ⟨S₂, by linear_combination hS₂⟩
  obtain ⟨S₃, hS₃⟩ : ∃ S₃ : Polynomial ℝ, P (d - 2) = (Polynomial.X - Polynomial.C r) * S₃ + Polynomial.C b₂ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ P (d - 2) - Polynomial.C b₂ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [b₂])
    obtain ⟨S₃, hS₃⟩ := h1
    exact ⟨S₃, by linear_combination hS₃⟩
  obtain ⟨B₄, hB₄0, hB₄⟩ := exists_bound_Icc S₄ α
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_bound_Icc S₂ α
  obtain ⟨B₃, hB₃0, hB₃⟩ := exists_bound_Icc S₃ α
  set C₀ : ℝ := ∑ i ∈ Finset.range (d - 2), B i
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg (fun i _ => hB0 i)
  refine ⟨B₄, B₂, B₃, C₀, hB₄0, hB₂0, hB₃0, hC₀, fun m n hm1 hmn => ?_⟩
  have hmp : (0 : ℝ) < (m : ℝ) := by positivity
  set s : ℝ := (n : ℝ) / (m : ℝ)
  have hs0 : 0 ≤ s := by positivity
  have hsα : s ≤ α := by simp only [s]; rw [div_le_iff₀ hmp]; linarith
  set u : ℝ := (n : ℝ) - r * (m : ℝ)
  set t : ℝ := s - r
  have ht_eq : t = u / (m : ℝ) := by simp only [t, s, u]; field_simp
  have hpm2 : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 3) * (m : ℝ) := by
    have : d - 2 = (d - 3) + 1 := by omega
    conv_lhs => rw [this]
    exact pow_succ _ _
  have hsplit : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f
      = (m : ℝ) ^ d * (P d).eval s + (m : ℝ) ^ (d - 1) * (P (d - 1)).eval s
        + (m : ℝ) ^ (d - 2) * (P (d - 2)).eval s
        + ∑ i ∈ Finset.range (d - 2), (m : ℝ) ^ i * (P i).eval s := by
    rw [eval_eq_sum_pow_mul_slice f m n (by omega)]
    have h1 : d + 1 = (d - 2) + 1 + 1 + 1 := by omega
    have h2 : (d - 2) + 1 = d - 1 := by omega
    have h3 : (d - 2) + 1 + 1 = d := by omega
    conv_lhs => rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [h2, h3, s, P]
    ring
  have hQterm : (m : ℝ) ^ d * (P d).eval s
      ≥ u ^ 2 * (m : ℝ) ^ (d - 2) * c₂ - B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 3) := by
    have hQ' : P d = (Polynomial.X - Polynomial.C r) ^ 2 * R := hQ
    have h1 : (P d).eval s = t ^ 2 * R.eval s := by rw [hQ']; simp [t]
    have h2 : R.eval s = t * S₄.eval s + c₂ := by
      conv_lhs => rw [hS₄]
      simp [t, c₂]
    rw [h1, h2]
    have h3a : (m : ℝ) ^ d * t ^ 3 * S₄.eval s = u ^ 3 * (m : ℝ) ^ (d - 3) * S₄.eval s := by
      have h1' : (m : ℝ) ^ d = (m : ℝ) ^ (d - 3) * (m : ℝ) ^ 3 := by
        have : d = (d - 3) + 3 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 3 ≠ 0 := by positivity
      field_simp
    have h3b : (m : ℝ) ^ d * t ^ 2 * c₂ = u ^ 2 * (m : ℝ) ^ (d - 2) * c₂ := by
      have h1' : (m : ℝ) ^ d = (m : ℝ) ^ (d - 2) * (m : ℝ) ^ 2 := by
        have : d = (d - 2) + 2 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    have h3 : (m : ℝ) ^ d * (t ^ 2 * (t * S₄.eval s + c₂))
        = u ^ 3 * (m : ℝ) ^ (d - 3) * S₄.eval s + u ^ 2 * (m : ℝ) ^ (d - 2) * c₂ := by
      calc (m : ℝ) ^ d * (t ^ 2 * (t * S₄.eval s + c₂))
          = (m : ℝ) ^ d * t ^ 3 * S₄.eval s + (m : ℝ) ^ d * t ^ 2 * c₂ := by ring
        _ = u ^ 3 * (m : ℝ) ^ (d - 3) * S₄.eval s + u ^ 2 * (m : ℝ) ^ (d - 2) * c₂ := by
            rw [h3a, h3b]
    rw [h3]
    have h4 : u ^ 3 * (m : ℝ) ^ (d - 3) * S₄.eval s ≥ -B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 3) := by
      have h4a : |S₄.eval s| ≤ B₄ := hB₄ s ⟨hs0, hsα⟩
      have h4b : |u ^ 3 * (m : ℝ) ^ (d - 3) * S₄.eval s|
          = |u| ^ 3 * (m : ℝ) ^ (d - 3) * |S₄.eval s| := by
        have h4c : |(m : ℝ) ^ (d - 3)| = (m : ℝ) ^ (d - 3) := abs_of_nonneg (by positivity)
        rw [abs_mul, abs_mul, abs_pow, h4c]
      have h4d : |u ^ 3 * (m : ℝ) ^ (d - 3) * S₄.eval s| ≤ B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 3) := by
        rw [h4b]
        have h4e : 0 ≤ |u| ^ 3 * (m : ℝ) ^ (d - 3) := by positivity
        have h4f := mul_le_mul_of_nonneg_left h4a h4e
        linarith
      have h4g := (abs_le.mp h4d).1
      linarith
    linarith
  have hP1term : (m : ℝ) ^ (d - 1) * (P (d - 1)).eval s
      ≥ u * (m : ℝ) ^ (d - 2) * b₁ - B₂ * u ^ 2 * (m : ℝ) ^ (d - 3) := by
    have hP1' : P (d - 1) = (Polynomial.X - Polynomial.C r) * S₁ := hP1
    have h1 : (P (d - 1)).eval s = t * S₁.eval s := by rw [hP1']; simp [t]
    have h2 : S₁.eval s = t * S₂.eval s + b₁ := by
      conv_lhs => rw [hS₂]
      simp [t, b₁]
    rw [h1, h2]
    have h3a : (m : ℝ) ^ (d - 1) * t ^ 2 * S₂.eval s = u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval s := by
      have h1' : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 3) * (m : ℝ) ^ 2 := by
        have : d - 1 = (d - 3) + 2 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    have h3b : (m : ℝ) ^ (d - 1) * t * b₁ = u * (m : ℝ) ^ (d - 2) * b₁ := by
      have h1' : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 2) * (m : ℝ) := by
        have : d - 1 = (d - 2) + 1 := by omega
        conv_lhs => rw [this]
        exact pow_succ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ≠ 0 := ne_of_gt hmp
      field_simp
    have h3 : (m : ℝ) ^ (d - 1) * (t * (t * S₂.eval s + b₁))
        = u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval s + u * (m : ℝ) ^ (d - 2) * b₁ := by
      calc (m : ℝ) ^ (d - 1) * (t * (t * S₂.eval s + b₁))
          = (m : ℝ) ^ (d - 1) * t ^ 2 * S₂.eval s + (m : ℝ) ^ (d - 1) * t * b₁ := by ring
        _ = u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval s + u * (m : ℝ) ^ (d - 2) * b₁ := by
            rw [h3a, h3b]
    rw [h3]
    have h4 : u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval s ≥ -B₂ * u ^ 2 * (m : ℝ) ^ (d - 3) := by
      have h4a : |S₂.eval s| ≤ B₂ := hB₂ s ⟨hs0, hsα⟩
      have h4b : |u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval s|
          = u ^ 2 * (m : ℝ) ^ (d - 3) * |S₂.eval s| := by
        have h4c : |(m : ℝ) ^ (d - 3)| = (m : ℝ) ^ (d - 3) := abs_of_nonneg (by positivity)
        have h4d : |u ^ 2| = u ^ 2 := by rw [abs_pow, sq_abs]
        rw [abs_mul, abs_mul, h4d, h4c]
      have h4e : |u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval s| ≤ B₂ * u ^ 2 * (m : ℝ) ^ (d - 3) := by
        rw [h4b]
        have h4f : 0 ≤ u ^ 2 * (m : ℝ) ^ (d - 3) := by positivity
        have h4g := mul_le_mul_of_nonneg_left h4a h4f
        linarith
      have h4h := (abs_le.mp h4e).1
      linarith
    linarith
  have hP2term : (m : ℝ) ^ (d - 2) * (P (d - 2)).eval s
      ≥ (m : ℝ) ^ (d - 2) * b₂ - B₃ * |u| * (m : ℝ) ^ (d - 3) := by
    have h1 : (P (d - 2)).eval s = t * S₃.eval s + b₂ := by
      conv_lhs => rw [hS₃]
      simp [t, b₂]
    rw [h1]
    have h2 : (m : ℝ) ^ (d - 2) * (t * S₃.eval s + b₂)
        = u * (m : ℝ) ^ (d - 3) * S₃.eval s + (m : ℝ) ^ (d - 2) * b₂ := by
      rw [hpm2, ht_eq]
      have h2b : (m : ℝ) ≠ 0 := ne_of_gt hmp
      field_simp
    rw [h2]
    have h3 : u * (m : ℝ) ^ (d - 3) * S₃.eval s ≥ -B₃ * |u| * (m : ℝ) ^ (d - 3) := by
      have h3a : |S₃.eval s| ≤ B₃ := hB₃ s ⟨hs0, hsα⟩
      have h3b : |u * (m : ℝ) ^ (d - 3) * S₃.eval s| = |u| * (m : ℝ) ^ (d - 3) * |S₃.eval s| := by
        have h3c : |(m : ℝ) ^ (d - 3)| = (m : ℝ) ^ (d - 3) := abs_of_nonneg (by positivity)
        rw [abs_mul, abs_mul, h3c]
      have h3d : |u * (m : ℝ) ^ (d - 3) * S₃.eval s| ≤ B₃ * |u| * (m : ℝ) ^ (d - 3) := by
        rw [h3b]
        have h3e : 0 ≤ |u| * (m : ℝ) ^ (d - 3) := by positivity
        have h3f := mul_le_mul_of_nonneg_left h3a h3e
        linarith
      have h3g := (abs_le.mp h3d).1
      linarith
    linarith
  have hlow : -(C₀ * (m : ℝ) ^ (d - 3))
      ≤ ∑ i ∈ Finset.range (d - 2), (m : ℝ) ^ i * (P i).eval s := by
    have h1 : |∑ i ∈ Finset.range (d - 2), (m : ℝ) ^ i * (P i).eval s|
        ≤ ∑ i ∈ Finset.range (d - 2), |(m : ℝ) ^ i * (P i).eval s| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i ∈ Finset.range (d - 2), |(m : ℝ) ^ i * (P i).eval s| ≤ C₀ * (m : ℝ) ^ (d - 3) := by
      simp only [C₀]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ d - 3 := by have := Finset.mem_range.mp hi; omega
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have h3 : |(P i).eval s| ≤ B i := hB i s ⟨hs0, hsα⟩
      have h4 : (m : ℝ) ^ i ≤ (m : ℝ) ^ (d - 3) :=
        pow_le_pow_right₀ (by exact_mod_cast hm1) hi'
      calc (m : ℝ) ^ i * |(P i).eval s| ≤ (m : ℝ) ^ i * B i :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ (m : ℝ) ^ (d - 3) * B i := mul_le_mul_of_nonneg_right h4 (hB0 i)
        _ = B i * (m : ℝ) ^ (d - 3) := by ring
    have h3 := (abs_le.mp (le_trans h1 h2)).1
    linarith
  have hcomb : (R.eval r * u ^ 2 + S₁.eval r * u + (P (d - 2)).eval r) * (m : ℝ) ^ (d - 2)
      = u ^ 2 * (m : ℝ) ^ (d - 2) * c₂ + u * (m : ℝ) ^ (d - 2) * b₁ + (m : ℝ) ^ (d - 2) * b₂ := by
    simp only [c₂, b₁, b₂]
    ring
  have hcomb2 : (B₄ * |u| ^ 3 + B₂ * u ^ 2 + B₃ * |u| + C₀) * (m : ℝ) ^ (d - 3)
      = B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 3) + B₂ * u ^ 2 * (m : ℝ) ^ (d - 3)
        + B₃ * |u| * (m : ℝ) ^ (d - 3) + C₀ * (m : ℝ) ^ (d - 3) := by ring
  linarith [hsplit, hQterm, hP1term, hP2term, hlow, hcomb, hcomb2]

theorem strip_raw_d2 (f : MvPolynomial (Fin 2) ℝ)
    {r : ℝ} {R S₁ : Polynomial ℝ} {c' : ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    (hφ : ∀ u : ℝ, c' * (1 + u ^ 2) ≤ R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r)
    (hd : 3 ≤ f.totalDegree) (α : ℝ) :
    ∃ (B₄ B₂ B₃ C₀ : ℝ), 0 ≤ B₄ ∧ 0 ≤ B₂ ∧ 0 ≤ B₃ ∧ 0 ≤ C₀ ∧
      ∀ m n : ℕ, 1 ≤ m → (n : ℝ) ≤ α * (m : ℝ) →
        c' * (1 + ((n : ℝ) - r * (m : ℝ)) ^ 2) * (m : ℝ) ^ (f.totalDegree - 2)
          - (B₄ * |(n : ℝ) - r * (m : ℝ)| ^ 3 + B₂ * ((n : ℝ) - r * (m : ℝ)) ^ 2
              + B₃ * |(n : ℝ) - r * (m : ℝ)| + C₀) * (m : ℝ) ^ (f.totalDegree - 3)
        ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
  obtain ⟨B₄, B₂, B₃, C₀, h1, h2, h3, h4, h5⟩ := strip_raw_d2_gen f hQ hP1 hd α
  refine ⟨B₄, B₂, B₃, C₀, h1, h2, h3, h4, fun m n hm hn => ?_⟩
  have h6 := h5 m n hm hn
  have h7 : c' * (1 + ((n : ℝ) - r * (m : ℝ)) ^ 2) * (m : ℝ) ^ (f.totalDegree - 2)
      ≤ (R.eval r * ((n : ℝ) - r * (m : ℝ)) ^ 2 + S₁.eval r * ((n : ℝ) - r * (m : ℝ))
          + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r)
        * (m : ℝ) ^ (f.totalDegree - 2) :=
    mul_le_mul_of_nonneg_right (hφ ((n : ℝ) - r * (m : ℝ))) (by positivity)
  linarith

theorem strip_raw_d2_upper (f : MvPolynomial (Fin 2) ℝ)
    {r : ℝ} {R S₁ : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    (hd : 3 ≤ f.totalDegree) (α : ℝ) :
    ∃ (B₄ B₂ B₃ C₀ : ℝ), 0 ≤ B₄ ∧ 0 ≤ B₂ ∧ 0 ≤ B₃ ∧ 0 ≤ C₀ ∧
      ∀ m n : ℕ, 1 ≤ m → (n : ℝ) ≤ α * (m : ℝ) →
        MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f ≤
          (R.eval r * ((n : ℝ) - r * (m : ℝ)) ^ 2 + S₁.eval r * ((n : ℝ) - r * (m : ℝ))
            + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r)
            * (m : ℝ) ^ (f.totalDegree - 2)
          + (B₄ * |(n : ℝ) - r * (m : ℝ)| ^ 3 + B₂ * ((n : ℝ) - r * (m : ℝ)) ^ 2
              + B₃ * |(n : ℝ) - r * (m : ℝ)| + C₀) * (m : ℝ) ^ (f.totalDegree - 3) := by
  set d := f.totalDegree
  set P : ℕ → Polynomial ℝ := fun i => sliceOne (MvPolynomial.homogeneousComponent i f)
  set c₂ : ℝ := R.eval r
  set b₁ : ℝ := S₁.eval r
  set b₂ : ℝ := (P (d - 2)).eval r
  have hBex : ∀ i, ∃ Bi : ℝ, 0 ≤ Bi ∧ ∀ s ∈ Set.Icc (0 : ℝ) α, |(P i).eval s| ≤ Bi := by
    intro i
    obtain ⟨Bi, hBi⟩ := isCompact_Icc.exists_bound_of_continuousOn (P i).continuous.continuousOn
    refine ⟨max Bi 0, le_max_right _ _, fun s hs => ?_⟩
    have h1 := hBi s hs
    have h2 : |(P i).eval s| ≤ Bi := by simpa [Real.norm_eq_abs] using h1
    exact le_trans h2 (le_max_left _ _)
  choose B hB0 hB using hBex
  obtain ⟨S₄, hS₄⟩ : ∃ S₄ : Polynomial ℝ, R = (Polynomial.X - Polynomial.C r) * S₄ + Polynomial.C c₂ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ R - Polynomial.C c₂ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [c₂])
    obtain ⟨S₄, hS₄⟩ := h1
    exact ⟨S₄, by linear_combination hS₄⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂ : Polynomial ℝ, S₁ = (Polynomial.X - Polynomial.C r) * S₂ + Polynomial.C b₁ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ S₁ - Polynomial.C b₁ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [b₁])
    obtain ⟨S₂, hS₂⟩ := h1
    exact ⟨S₂, by linear_combination hS₂⟩
  obtain ⟨S₃, hS₃⟩ : ∃ S₃ : Polynomial ℝ, P (d - 2) = (Polynomial.X - Polynomial.C r) * S₃ + Polynomial.C b₂ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ P (d - 2) - Polynomial.C b₂ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [b₂])
    obtain ⟨S₃, hS₃⟩ := h1
    exact ⟨S₃, by linear_combination hS₃⟩
  obtain ⟨B₄, hB₄0, hB₄⟩ := exists_bound_Icc S₄ α
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_bound_Icc S₂ α
  obtain ⟨B₃, hB₃0, hB₃⟩ := exists_bound_Icc S₃ α
  set C₀ : ℝ := ∑ i ∈ Finset.range (d - 2), B i
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg (fun i _ => hB0 i)
  refine ⟨B₄, B₂, B₃, C₀, hB₄0, hB₂0, hB₃0, hC₀, fun m n hm1 hmn => ?_⟩
  have hmp : (0 : ℝ) < (m : ℝ) := by positivity
  set s : ℝ := (n : ℝ) / (m : ℝ)
  have hs0 : 0 ≤ s := by positivity
  have hsα : s ≤ α := by simp only [s]; rw [div_le_iff₀ hmp]; linarith
  set u : ℝ := (n : ℝ) - r * (m : ℝ)
  set t : ℝ := s - r
  have ht_eq : t = u / (m : ℝ) := by simp only [t, s, u]; field_simp
  have hpm2 : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 3) * (m : ℝ) := by
    have : d - 2 = (d - 3) + 1 := by omega
    conv_lhs => rw [this]
    exact pow_succ _ _
  have hsplit : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f
      = (m : ℝ) ^ d * (P d).eval s + (m : ℝ) ^ (d - 1) * (P (d - 1)).eval s
        + (m : ℝ) ^ (d - 2) * (P (d - 2)).eval s
        + ∑ i ∈ Finset.range (d - 2), (m : ℝ) ^ i * (P i).eval s := by
    rw [eval_eq_sum_pow_mul_slice f m n (by omega)]
    have h1 : d + 1 = (d - 2) + 1 + 1 + 1 := by omega
    have h2 : (d - 2) + 1 = d - 1 := by omega
    have h3 : (d - 2) + 1 + 1 = d := by omega
    conv_lhs => rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [h2, h3, s, P]
    ring
  have hQterm : (m : ℝ) ^ d * (P d).eval s
      ≤ u ^ 2 * (m : ℝ) ^ (d - 2) * c₂ + B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 3) := by
    have hQ' : P d = (Polynomial.X - Polynomial.C r) ^ 2 * R := hQ
    have h1 : (P d).eval s = t ^ 2 * R.eval s := by rw [hQ']; simp [t]
    have h2 : R.eval s = t * S₄.eval s + c₂ := by
      conv_lhs => rw [hS₄]
      simp [t, c₂]
    rw [h1, h2]
    have h3a : (m : ℝ) ^ d * t ^ 3 * S₄.eval s = u ^ 3 * (m : ℝ) ^ (d - 3) * S₄.eval s := by
      have h1' : (m : ℝ) ^ d = (m : ℝ) ^ (d - 3) * (m : ℝ) ^ 3 := by
        have : d = (d - 3) + 3 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 3 ≠ 0 := by positivity
      field_simp
    have h3b : (m : ℝ) ^ d * t ^ 2 * c₂ = u ^ 2 * (m : ℝ) ^ (d - 2) * c₂ := by
      have h1' : (m : ℝ) ^ d = (m : ℝ) ^ (d - 2) * (m : ℝ) ^ 2 := by
        have : d = (d - 2) + 2 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    have h3 : (m : ℝ) ^ d * (t ^ 2 * (t * S₄.eval s + c₂))
        = u ^ 3 * (m : ℝ) ^ (d - 3) * S₄.eval s + u ^ 2 * (m : ℝ) ^ (d - 2) * c₂ := by
      calc (m : ℝ) ^ d * (t ^ 2 * (t * S₄.eval s + c₂))
          = (m : ℝ) ^ d * t ^ 3 * S₄.eval s + (m : ℝ) ^ d * t ^ 2 * c₂ := by ring
        _ = u ^ 3 * (m : ℝ) ^ (d - 3) * S₄.eval s + u ^ 2 * (m : ℝ) ^ (d - 2) * c₂ := by
            rw [h3a, h3b]
    rw [h3]
    have h4 : u ^ 3 * (m : ℝ) ^ (d - 3) * S₄.eval s ≤ B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 3) := by
      have h4a : |S₄.eval s| ≤ B₄ := hB₄ s ⟨hs0, hsα⟩
      have h4b : |u ^ 3 * (m : ℝ) ^ (d - 3) * S₄.eval s|
          = |u| ^ 3 * (m : ℝ) ^ (d - 3) * |S₄.eval s| := by
        have h4c : |(m : ℝ) ^ (d - 3)| = (m : ℝ) ^ (d - 3) := abs_of_nonneg (by positivity)
        rw [abs_mul, abs_mul, abs_pow, h4c]
      have h4d : |u ^ 3 * (m : ℝ) ^ (d - 3) * S₄.eval s| ≤ B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 3) := by
        rw [h4b]
        have h4e : 0 ≤ |u| ^ 3 * (m : ℝ) ^ (d - 3) := by positivity
        have h4f := mul_le_mul_of_nonneg_left h4a h4e
        linarith
      have h4g := (abs_le.mp h4d).2
      linarith
    linarith
  have hP1term : (m : ℝ) ^ (d - 1) * (P (d - 1)).eval s
      ≤ u * (m : ℝ) ^ (d - 2) * b₁ + B₂ * u ^ 2 * (m : ℝ) ^ (d - 3) := by
    have hP1' : P (d - 1) = (Polynomial.X - Polynomial.C r) * S₁ := hP1
    have h1 : (P (d - 1)).eval s = t * S₁.eval s := by rw [hP1']; simp [t]
    have h2 : S₁.eval s = t * S₂.eval s + b₁ := by
      conv_lhs => rw [hS₂]
      simp [t, b₁]
    rw [h1, h2]
    have h3a : (m : ℝ) ^ (d - 1) * t ^ 2 * S₂.eval s = u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval s := by
      have h1' : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 3) * (m : ℝ) ^ 2 := by
        have : d - 1 = (d - 3) + 2 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    have h3b : (m : ℝ) ^ (d - 1) * t * b₁ = u * (m : ℝ) ^ (d - 2) * b₁ := by
      have h1' : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 2) * (m : ℝ) := by
        have : d - 1 = (d - 2) + 1 := by omega
        conv_lhs => rw [this]
        exact pow_succ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ≠ 0 := ne_of_gt hmp
      field_simp
    have h3 : (m : ℝ) ^ (d - 1) * (t * (t * S₂.eval s + b₁))
        = u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval s + u * (m : ℝ) ^ (d - 2) * b₁ := by
      calc (m : ℝ) ^ (d - 1) * (t * (t * S₂.eval s + b₁))
          = (m : ℝ) ^ (d - 1) * t ^ 2 * S₂.eval s + (m : ℝ) ^ (d - 1) * t * b₁ := by ring
        _ = u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval s + u * (m : ℝ) ^ (d - 2) * b₁ := by
            rw [h3a, h3b]
    rw [h3]
    have h4 : u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval s ≤ B₂ * u ^ 2 * (m : ℝ) ^ (d - 3) := by
      have h4a : |S₂.eval s| ≤ B₂ := hB₂ s ⟨hs0, hsα⟩
      have h4b : |u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval s|
          = u ^ 2 * (m : ℝ) ^ (d - 3) * |S₂.eval s| := by
        have h4c : |(m : ℝ) ^ (d - 3)| = (m : ℝ) ^ (d - 3) := abs_of_nonneg (by positivity)
        have h4d : |u ^ 2| = u ^ 2 := by rw [abs_pow, sq_abs]
        rw [abs_mul, abs_mul, h4d, h4c]
      have h4e : |u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval s| ≤ B₂ * u ^ 2 * (m : ℝ) ^ (d - 3) := by
        rw [h4b]
        have h4f : 0 ≤ u ^ 2 * (m : ℝ) ^ (d - 3) := by positivity
        have h4g := mul_le_mul_of_nonneg_left h4a h4f
        linarith
      have h4h := (abs_le.mp h4e).2
      linarith
    linarith
  have hP2term : (m : ℝ) ^ (d - 2) * (P (d - 2)).eval s
      ≤ (m : ℝ) ^ (d - 2) * b₂ + B₃ * |u| * (m : ℝ) ^ (d - 3) := by
    have h1 : (P (d - 2)).eval s = t * S₃.eval s + b₂ := by
      conv_lhs => rw [hS₃]
      simp [t, b₂]
    rw [h1]
    have h2 : (m : ℝ) ^ (d - 2) * (t * S₃.eval s + b₂)
        = u * (m : ℝ) ^ (d - 3) * S₃.eval s + (m : ℝ) ^ (d - 2) * b₂ := by
      rw [hpm2, ht_eq]
      have h2b : (m : ℝ) ≠ 0 := ne_of_gt hmp
      field_simp
    rw [h2]
    have h3 : u * (m : ℝ) ^ (d - 3) * S₃.eval s ≤ B₃ * |u| * (m : ℝ) ^ (d - 3) := by
      have h3a : |S₃.eval s| ≤ B₃ := hB₃ s ⟨hs0, hsα⟩
      have h3b : |u * (m : ℝ) ^ (d - 3) * S₃.eval s| = |u| * (m : ℝ) ^ (d - 3) * |S₃.eval s| := by
        have h3c : |(m : ℝ) ^ (d - 3)| = (m : ℝ) ^ (d - 3) := abs_of_nonneg (by positivity)
        rw [abs_mul, abs_mul, h3c]
      have h3d : |u * (m : ℝ) ^ (d - 3) * S₃.eval s| ≤ B₃ * |u| * (m : ℝ) ^ (d - 3) := by
        rw [h3b]
        have h3e : 0 ≤ |u| * (m : ℝ) ^ (d - 3) := by positivity
        have h3f := mul_le_mul_of_nonneg_left h3a h3e
        linarith
      have h3g := (abs_le.mp h3d).2
      linarith
    linarith
  have hup : ∑ i ∈ Finset.range (d - 2), (m : ℝ) ^ i * (P i).eval s
      ≤ C₀ * (m : ℝ) ^ (d - 3) := by
    have h1 : |∑ i ∈ Finset.range (d - 2), (m : ℝ) ^ i * (P i).eval s|
        ≤ ∑ i ∈ Finset.range (d - 2), |(m : ℝ) ^ i * (P i).eval s| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i ∈ Finset.range (d - 2), |(m : ℝ) ^ i * (P i).eval s| ≤ C₀ * (m : ℝ) ^ (d - 3) := by
      simp only [C₀]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ d - 3 := by have := Finset.mem_range.mp hi; omega
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have h3 : |(P i).eval s| ≤ B i := hB i s ⟨hs0, hsα⟩
      have h4 : (m : ℝ) ^ i ≤ (m : ℝ) ^ (d - 3) :=
        pow_le_pow_right₀ (by exact_mod_cast hm1) hi'
      calc (m : ℝ) ^ i * |(P i).eval s| ≤ (m : ℝ) ^ i * B i :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ (m : ℝ) ^ (d - 3) * B i := mul_le_mul_of_nonneg_right h4 (hB0 i)
        _ = B i * (m : ℝ) ^ (d - 3) := by ring
    have h3 := (abs_le.mp (le_trans h1 h2)).2
    linarith
  have hcomb : (R.eval r * u ^ 2 + S₁.eval r * u + (P (d - 2)).eval r) * (m : ℝ) ^ (d - 2)
      = u ^ 2 * (m : ℝ) ^ (d - 2) * c₂ + u * (m : ℝ) ^ (d - 2) * b₁ + (m : ℝ) ^ (d - 2) * b₂ := by
    simp only [c₂, b₁, b₂]
    ring
  have hcomb2 : (B₄ * |u| ^ 3 + B₂ * u ^ 2 + B₃ * |u| + C₀) * (m : ℝ) ^ (d - 3)
      = B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 3) + B₂ * u ^ 2 * (m : ℝ) ^ (d - 3)
        + B₃ * |u| * (m : ℝ) ^ (d - 3) + C₀ * (m : ℝ) ^ (d - 3) := by ring
  linarith [hsplit, hQterm, hP1term, hP2term, hup, hcomb, hcomb2]

theorem strip_narrow_d2 (f : MvPolynomial (Fin 2) ℝ)
    {r : ℝ} {R S₁ : Polynomial ℝ} {c' : ℝ} (hc' : 0 < c')
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    (hφ : ∀ u : ℝ, c' * (1 + u ^ 2) ≤ R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r)
    (hd : 3 ≤ f.totalDegree) (α : ℝ) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m n : ℕ, M₀ ≤ m → (n : ℝ) ≤ α * (m : ℝ) →
      |(n : ℝ) - r * (m : ℝ)| < Real.sqrt (m : ℝ) →
      (c' / 2) * (1 + ((n : ℝ) - r * (m : ℝ)) ^ 2) * (m : ℝ) ^ (f.totalDegree - 2)
        ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
  set d := f.totalDegree
  obtain ⟨B₄, B₂, B₃, C₀, hB₄0, hB₂0, hB₃0, hC₀, hraw⟩ := strip_raw_d2 f hQ hP1 hφ hd α
  set Θ : ℝ := max (max (8 * B₂ / c') (8 * C₀ / c')) (max ((8 * B₃ / c') ^ 2) ((8 * B₄ / c') ^ 2))
  set M₀ : ℕ := Nat.ceil Θ + 1
  have hM₀1 : 1 ≤ M₀ := by simp only [M₀]; omega
  have hΘ : Θ ≤ (M₀ : ℝ) := by
    have h1 : Θ ≤ (Nat.ceil Θ : ℝ) := Nat.le_ceil Θ
    have h2 : (Nat.ceil Θ : ℝ) + 1 ≤ (M₀ : ℝ) := by simp only [M₀]; push_cast; linarith
    linarith
  have hM₂ : 8 * B₂ / c' ≤ (M₀ : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hΘ
  have hMC : 8 * C₀ / c' ≤ (M₀ : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hΘ
  have hM₃ : (8 * B₃ / c') ^ 2 ≤ (M₀ : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hΘ
  have hM₄ : (8 * B₄ / c') ^ 2 ≤ (M₀ : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hΘ
  refine ⟨M₀, hM₀1, fun m n hm hn hstrip => ?_⟩
  have hm1 : 1 ≤ m := le_trans hM₀1 hm
  have hmp : (0 : ℝ) < (m : ℝ) := by positivity
  have hmM : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set u : ℝ := (n : ℝ) - r * (m : ℝ)
  have hrawm := hraw m n hm1 hn
  have hu_le : |u| ≤ Real.sqrt (m : ℝ) := le_of_lt hstrip
  have hsq_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
    have h1 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hmp)
    have h2 : 1 ≤ Real.sqrt (m : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hm1)
    nlinarith
  have hpm2 : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 3) * (m : ℝ) := by
    have : d - 2 = (d - 3) + 1 := by omega
    conv_lhs => rw [this]
    exact pow_succ _ _
  have hU4 : B₄ * |u| ≤ c' * (m : ℝ) / 8 := by
    have h1 : 8 * B₄ / c' ≤ Real.sqrt (m : ℝ) := by
      have h1a : (8 * B₄ / c') ^ 2 ≤ (m : ℝ) := le_trans hM₄ hmM
      have h1b : 0 ≤ 8 * B₄ / c' := by positivity
      have h1c := Real.sqrt_le_sqrt h1a
      rwa [Real.sqrt_sq h1b] at h1c
    have h2 : 8 * B₄ ≤ c' * Real.sqrt (m : ℝ) := by
      rw [div_le_iff₀ hc'] at h1
      linarith
    have h3 : 8 * B₄ * |u| ≤ 8 * B₄ * Real.sqrt (m : ℝ) :=
      mul_le_mul_of_nonneg_left hu_le (by positivity)
    have h4 : 8 * B₄ * Real.sqrt (m : ℝ) ≤ c' * Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
      mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    have h5 : c' * Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = c' * (m : ℝ) := by
      calc c' * Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)
          = c' * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
        _ = c' * (m : ℝ) := by rw [Real.mul_self_sqrt (le_of_lt hmp)]
    have h6 : 8 * (B₄ * |u|) ≤ c' * (m : ℝ) := by
      calc 8 * (B₄ * |u|) = 8 * B₄ * |u| := by ring
        _ ≤ c' * (m : ℝ) := by linarith [h3, h4, h5]
    calc B₄ * |u| = (8 * (B₄ * |u|)) / 8 := by ring
      _ ≤ (c' * (m : ℝ)) / 8 := div_le_div_of_nonneg_right h6 (by norm_num)
      _ = c' * (m : ℝ) / 8 := rfl
  have hU3 : B₃ * |u| ≤ c' * (m : ℝ) / 8 := by
    have h1 : 8 * B₃ / c' ≤ Real.sqrt (m : ℝ) := by
      have h1a : (8 * B₃ / c') ^ 2 ≤ (m : ℝ) := le_trans hM₃ hmM
      have h1b : 0 ≤ 8 * B₃ / c' := by positivity
      have h1c := Real.sqrt_le_sqrt h1a
      rwa [Real.sqrt_sq h1b] at h1c
    have h2 : 8 * B₃ ≤ c' * Real.sqrt (m : ℝ) := by
      rw [div_le_iff₀ hc'] at h1
      linarith
    have h3 : 8 * B₃ * |u| ≤ 8 * B₃ * Real.sqrt (m : ℝ) :=
      mul_le_mul_of_nonneg_left hu_le (by positivity)
    have h4 : 8 * B₃ * Real.sqrt (m : ℝ) ≤ c' * Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
      mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    have h5 : c' * Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = c' * (m : ℝ) := by
      calc c' * Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)
          = c' * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
        _ = c' * (m : ℝ) := by rw [Real.mul_self_sqrt (le_of_lt hmp)]
    have h6 : 8 * (B₃ * |u|) ≤ c' * (m : ℝ) := by
      calc 8 * (B₃ * |u|) = 8 * B₃ * |u| := by ring
        _ ≤ c' * (m : ℝ) := by linarith [h3, h4, h5]
    calc B₃ * |u| = (8 * (B₃ * |u|)) / 8 := by ring
      _ ≤ (c' * (m : ℝ)) / 8 := div_le_div_of_nonneg_right h6 (by norm_num)
      _ = c' * (m : ℝ) / 8 := rfl
  have hE1 : B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 3) ≤ (c' / 8) * u ^ 2 * (m : ℝ) ^ (d - 2) := by
    have h1 : |u| ^ 3 = |u| * u ^ 2 := by
      calc |u| ^ 3 = |u| * |u| ^ 2 := by ring
        _ = |u| * u ^ 2 := by rw [sq_abs]
    have h2 : B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 3) = B₄ * |u| * (u ^ 2 * (m : ℝ) ^ (d - 3)) := by
      rw [h1]; ring
    rw [h2, hpm2]
    have h3 : B₄ * |u| * (u ^ 2 * (m : ℝ) ^ (d - 3))
        ≤ (c' * (m : ℝ) / 8) * (u ^ 2 * (m : ℝ) ^ (d - 3)) :=
      mul_le_mul_of_nonneg_right hU4 (by positivity)
    have h4 : (c' * (m : ℝ) / 8) * (u ^ 2 * (m : ℝ) ^ (d - 3))
        = (c' / 8) * u ^ 2 * ((m : ℝ) ^ (d - 3) * (m : ℝ)) := by ring
    linarith
  have hE2 : B₂ * u ^ 2 * (m : ℝ) ^ (d - 3) ≤ (c' / 8) * u ^ 2 * (m : ℝ) ^ (d - 2) := by
    rw [hpm2]
    have h1 : 8 * B₂ / c' ≤ (m : ℝ) := le_trans hM₂ hmM
    rw [div_le_iff₀ hc'] at h1
    have h2 : B₂ ≤ c' * (m : ℝ) / 8 := by linarith
    have h3 : B₂ * (u ^ 2 * (m : ℝ) ^ (d - 3)) ≤ (c' * (m : ℝ) / 8) * (u ^ 2 * (m : ℝ) ^ (d - 3)) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : (c' * (m : ℝ) / 8) * (u ^ 2 * (m : ℝ) ^ (d - 3))
        = (c' / 8) * u ^ 2 * ((m : ℝ) ^ (d - 3) * (m : ℝ)) := by ring
    linarith
  have hE3 : B₃ * |u| * (m : ℝ) ^ (d - 3) ≤ (c' / 8) * (m : ℝ) ^ (d - 2) := by
    rw [hpm2]
    have h3 : B₃ * |u| * (m : ℝ) ^ (d - 3) ≤ (c' * (m : ℝ) / 8) * (m : ℝ) ^ (d - 3) :=
      mul_le_mul_of_nonneg_right hU3 (by positivity)
    have h4 : (c' * (m : ℝ) / 8) * (m : ℝ) ^ (d - 3)
        = (c' / 8) * ((m : ℝ) ^ (d - 3) * (m : ℝ)) := by ring
    linarith
  have hE4 : C₀ * (m : ℝ) ^ (d - 3) ≤ (c' / 8) * (m : ℝ) ^ (d - 2) := by
    rw [hpm2]
    have h1 : 8 * C₀ / c' ≤ (m : ℝ) := le_trans hMC hmM
    rw [div_le_iff₀ hc'] at h1
    have h2 : C₀ ≤ c' * (m : ℝ) / 8 := by linarith
    have h3 : C₀ * (m : ℝ) ^ (d - 3) ≤ (c' * (m : ℝ) / 8) * (m : ℝ) ^ (d - 3) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : (c' * (m : ℝ) / 8) * (m : ℝ) ^ (d - 3)
        = (c' / 8) * ((m : ℝ) ^ (d - 3) * (m : ℝ)) := by ring
    linarith
  have hErr : B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 3) + B₂ * u ^ 2 * (m : ℝ) ^ (d - 3)
      + B₃ * |u| * (m : ℝ) ^ (d - 3) + C₀ * (m : ℝ) ^ (d - 3)
      ≤ (c' / 2) * (1 + u ^ 2) * (m : ℝ) ^ (d - 2) := by
    have h1 : (c' / 8) * u ^ 2 * (m : ℝ) ^ (d - 2) + (c' / 8) * u ^ 2 * (m : ℝ) ^ (d - 2)
        + (c' / 8) * (m : ℝ) ^ (d - 2) + (c' / 8) * (m : ℝ) ^ (d - 2)
        = (c' / 4) * (1 + u ^ 2) * (m : ℝ) ^ (d - 2) := by ring
    have h2 : (c' / 4) * (1 + u ^ 2) * (m : ℝ) ^ (d - 2)
        ≤ (c' / 2) * (1 + u ^ 2) * (m : ℝ) ^ (d - 2) := by
      have h2a : (c' / 4) * (1 + u ^ 2) * (m : ℝ) ^ (d - 2)
          = ((c' / 2) * (1 + u ^ 2) * (m : ℝ) ^ (d - 2)) / 2 := by ring
      rw [h2a]
      have h2b : 0 ≤ (c' / 2) * (1 + u ^ 2) * (m : ℝ) ^ (d - 2) := by positivity
      linarith
    linarith [hE1, hE2, hE3, hE4]
  have hhalf : (c' / 2) * (1 + u ^ 2) * (m : ℝ) ^ (d - 2)
      ≤ c' * (1 + u ^ 2) * (m : ℝ) ^ (d - 2) := by
    have h1 : (c' / 2) * (1 + u ^ 2) * (m : ℝ) ^ (d - 2)
        = (c' * (1 + u ^ 2) * (m : ℝ) ^ (d - 2)) / 2 := by ring
    rw [h1]
    have h2 : 0 ≤ c' * (1 + u ^ 2) * (m : ℝ) ^ (d - 2) := by positivity
    linarith
  linarith

theorem strip_annulus_d2 (f : MvPolynomial (Fin 2) ℝ)
    {r : ℝ} {R S₁ : Polynomial ℝ} {c' : ℝ} (hc' : 0 < c')
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    (hφ : ∀ u : ℝ, c' * (1 + u ^ 2) ≤ R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r)
    (hd : 3 ≤ f.totalDegree) (α : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m n : ℕ, 1 ≤ m → (n : ℝ) ≤ α * (m : ℝ) →
      Real.sqrt (m : ℝ) ≤ |(n : ℝ) - r * (m : ℝ)| →
      |(n : ℝ) - r * (m : ℝ)| < δ * (m : ℝ) →
      (c' / 2) * ((n : ℝ) - r * (m : ℝ)) ^ 2 * (m : ℝ) ^ (f.totalDegree - 2)
        ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
  set d := f.totalDegree
  obtain ⟨B₄, B₂, B₃, C₀, hB₄0, hB₂0, hB₃0, hC₀, hraw⟩ := strip_raw_d2 f hQ hP1 hφ hd α
  set B' : ℝ := B₄ + B₂ + B₃ + C₀
  have hB' : 0 ≤ B' := by positivity
  set δ : ℝ := c' / (2 * (B' + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun m n hm1 hmn hlo hhi => ?_⟩
  have hrawm := hraw m n hm1 hmn
  set u : ℝ := (n : ℝ) - r * (m : ℝ)
  have hu1 : 1 ≤ |u| := by
    have h1 : 1 ≤ Real.sqrt (m : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hm1)
    linarith
  have hpm2 : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 3) * (m : ℝ) := by
    have : d - 2 = (d - 3) + 1 := by omega
    conv_lhs => rw [this]
    exact pow_succ _ _
  have hErr : B₄ * |u| ^ 3 + B₂ * u ^ 2 + B₃ * |u| + C₀ ≤ B' * |u| ^ 3 := by
    have hu2 : 1 ≤ |u| ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hu1 2
      simpa using h
    have hu3 : 1 ≤ |u| ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hu1 3
      simpa using h
    have h1 : u ^ 2 ≤ |u| ^ 3 := by
      calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
        _ = |u| ^ 2 * 1 := by ring
        _ ≤ |u| ^ 2 * |u| := mul_le_mul_of_nonneg_left hu1 (by positivity)
        _ = |u| ^ 3 := by ring
    have h2 : |u| ≤ |u| ^ 3 := by
      calc |u| = |u| * 1 := by ring
        _ ≤ |u| * |u| ^ 2 := mul_le_mul_of_nonneg_left hu2 (abs_nonneg u)
        _ = |u| ^ 3 := by ring
    have h1' : B₂ * u ^ 2 ≤ B₂ * |u| ^ 3 := mul_le_mul_of_nonneg_left h1 hB₂0
    have h2' : B₃ * |u| ≤ B₃ * |u| ^ 3 := mul_le_mul_of_nonneg_left h2 hB₃0
    have h3' : C₀ ≤ C₀ * |u| ^ 3 := by
      calc C₀ = C₀ * 1 := by ring
        _ ≤ C₀ * |u| ^ 3 := mul_le_mul_of_nonneg_left hu3 hC₀
    simp only [B']
    linarith
  have hErr2 : B' * |u| ^ 3 * (m : ℝ) ^ (d - 3) ≤ B' * δ * u ^ 2 * (m : ℝ) ^ (d - 2) := by
    have h2 : |u| ^ 3 ≤ δ * u ^ 2 * (m : ℝ) := by
      have h2a : |u| ^ 3 = |u| * u ^ 2 := by
        calc |u| ^ 3 = |u| * |u| ^ 2 := by ring
          _ = |u| * u ^ 2 := by rw [sq_abs]
      rw [h2a]
      have h2b : |u| ≤ δ * (m : ℝ) := le_of_lt hhi
      have h2c := mul_le_mul_of_nonneg_right h2b (sq_nonneg u)
      linarith
    have h3 : 0 ≤ B' * (m : ℝ) ^ (d - 3) := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    rw [hpm2]
    linarith
  have hBδ : B' * δ ≤ c' / 2 := by
    simp only [δ]
    have h1 : B' * (c' / (2 * (B' + 1))) = (c' / 2) * (B' / (B' + 1)) := by
      have h1a : (2 : ℝ) ≠ 0 := by norm_num
      have h1b : B' + 1 ≠ 0 := by linarith
      field_simp
    rw [h1]
    have h2 : B' / (B' + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ c' / 2)
    linarith
  have h1 : (B₄ * |u| ^ 3 + B₂ * u ^ 2 + B₃ * |u| + C₀) * (m : ℝ) ^ (d - 3)
      ≤ B' * |u| ^ 3 * (m : ℝ) ^ (d - 3) :=
    mul_le_mul_of_nonneg_right hErr (by positivity)
  have h2 : c' * (1 + u ^ 2) * (m : ℝ) ^ (d - 2) - B' * δ * u ^ 2 * (m : ℝ) ^ (d - 2)
      ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by linarith
  have h3 : c' * (1 + u ^ 2) * (m : ℝ) ^ (d - 2) - B' * δ * u ^ 2 * (m : ℝ) ^ (d - 2)
      = (m : ℝ) ^ (d - 2) * (c' + (c' - B' * δ) * u ^ 2) := by ring
  rw [h3] at h2
  have h4 : (c' / 2) * u ^ 2 * (m : ℝ) ^ (d - 2)
      ≤ (m : ℝ) ^ (d - 2) * (c' + (c' - B' * δ) * u ^ 2) := by
    have h4a : (c' / 2) * u ^ 2 ≤ c' + (c' - B' * δ) * u ^ 2 := by
      have h4c : (c' / 2) * u ^ 2 ≤ (c' - B' * δ) * u ^ 2 := by
        have h4d : c' / 2 ≤ c' - B' * δ := by linarith
        exact mul_le_mul_of_nonneg_right h4d (sq_nonneg u)
      linarith
    have h4e : 0 ≤ (m : ℝ) ^ (d - 2) := by positivity
    have h4f := mul_le_mul_of_nonneg_left h4a h4e
    linarith
  linarith

theorem strip_card_le_d2 {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 4 ≤ f.totalDegree)
    {r : ℝ} (hr0 : 0 ≤ r) {R S₁ : Polynomial ℝ} {c' : ℝ} (hc' : 0 < c')
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    (hφ : ∀ u : ℝ, c' * (1 + u ^ 2) ≤ R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < Real.sqrt (z.1 : ℝ))).card : ℝ)
        ≤ K * (N : ℝ) ^ (3 / 4 : ℝ) := by
  set d := f.totalDegree
  obtain ⟨M₀, hM₀1, hlow⟩ := strip_narrow_d2 f hc' hQ hP1 hφ (by omega) α
  set C₁ : ℝ := (M₀ : ℝ) + (2 / c') ^ (1 / ((d - 2 : ℕ) : ℝ))
  have hC₁ : 0 ≤ C₁ := by
    have h1 : 0 ≤ (2 / c') ^ (1 / ((d - 2 : ℕ) : ℝ)) := by positivity
    positivity
  refine ⟨5 * C₁ ^ (3 / 2 : ℝ), by positivity, fun N hN => ?_⟩
  set M : ℕ := M₀ + Nat.floor ((2 * (N : ℝ) / c') ^ (1 / ((d - 2 : ℕ) : ℝ)))
  have hM1 : 1 ≤ M := by simp only [M]; omega
  set U : ℕ → ℝ := fun m => Real.sqrt (m : ℝ)
  have hmem : ∀ z ∈ (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < Real.sqrt (z.1 : ℝ)),
      1 ≤ z.1 ∧ z.1 ≤ M ∧ |(z.2 : ℝ) - r * (z.1 : ℝ)| ≤ U z.1 := by
    intro z hz
    obtain ⟨hzL, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzL
    obtain ⟨hzSec, hzf⟩ := sectorInv_spec f hbij k
    have hkN : (k : ℝ) ≤ (N : ℝ) := by
      have : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact_mod_cast this
    set m : ℕ := (sectorInv f hbij k).1
    set n : ℕ := (sectorInv f hbij k).2
    have hmn : (n : ℝ) ≤ α * (m : ℝ) := hzSec
    have hstrip : |(n : ℝ) - r * (m : ℝ)| < Real.sqrt (m : ℝ) := hzS
    have hfN : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f ≤ (N : ℝ) := by rw [hzf]; exact hkN
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hm0' : m = 0 := by omega
      have hzS' : |(n : ℝ) - r * (m : ℝ)| < Real.sqrt (m : ℝ) := hstrip
      rw [hm0'] at hzS'
      simp only [Nat.cast_zero, mul_zero, sub_zero, Real.sqrt_zero] at hzS'
      have hposn : 0 ≤ |(n : ℝ)| := abs_nonneg _
      linarith
    by_cases hM₀m : M₀ ≤ m
    · have hlowm := hlow m n hM₀m hmn hstrip
      have h1 : (c' / 2) * (m : ℝ) ^ (d - 2) ≤ (N : ℝ) := by
        have h1a : (c' / 2) * (m : ℝ) ^ (d - 2)
            ≤ (c' / 2) * (1 + ((n : ℝ) - r * (m : ℝ)) ^ 2) * (m : ℝ) ^ (d - 2) := by
          have h1b : 1 ≤ 1 + ((n : ℝ) - r * (m : ℝ)) ^ 2 := by
            have h1b' : 0 ≤ ((n : ℝ) - r * (m : ℝ)) ^ 2 := sq_nonneg _
            linarith
          have h1c : 0 ≤ (c' / 2) * (m : ℝ) ^ (d - 2) := by positivity
          have h1d := mul_le_mul_of_nonneg_left h1b h1c
          linarith
        linarith
      have h2 : (m : ℝ) ^ (d - 2) ≤ 2 * (N : ℝ) / c' := by
        rw [le_div_iff₀ hc']; linarith
      have h3 : (m : ℝ) ≤ (2 * (N : ℝ) / c') ^ (1 / ((d - 2 : ℕ) : ℝ)) := by
        have h3a : ((m : ℝ) ^ (d - 2)) ^ (1 / ((d - 2 : ℕ) : ℝ))
            ≤ (2 * (N : ℝ) / c') ^ (1 / ((d - 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
        have h3b : ((m : ℝ) ^ (d - 2)) ^ (1 / ((d - 2 : ℕ) : ℝ)) = (m : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have h3c : ((d - 2 : ℕ) : ℝ) * (1 / ((d - 2 : ℕ) : ℝ)) = 1 := by
            have h3d : ((d - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 2 ≠ 0)
            field_simp
          rw [h3c, Real.rpow_one]
        linarith
      have h4 : m ≤ Nat.floor ((2 * (N : ℝ) / c') ^ (1 / ((d - 2 : ℕ) : ℝ))) := Nat.le_floor h3
      exact ⟨hm1, by simp only [M]; omega, le_of_lt hstrip⟩
    · exact ⟨hm1, by simp only [M]; omega, le_of_lt hstrip⟩
  have hsub : (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < Real.sqrt (z.1 : ℝ)) ⊆
      (Finset.Icc 1 M).biUnion (fun m =>
        ({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - U m)) (Nat.ceil (r * (m : ℝ) + U m))) := by
    intro z hz
    obtain ⟨hm1, hmM₂, hU⟩ := hmem z hz
    refine Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_Icc.mpr ⟨hm1, hmM₂⟩, ?_⟩
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    have hlo : Nat.floor (r * (z.1 : ℝ) - U z.1) ≤ z.2 := by
      have h1 : r * (z.1 : ℝ) - U z.1 ≤ (z.2 : ℝ) := by linarith [(abs_le.mp hU).1]
      have h2 : Nat.floor (r * (z.1 : ℝ) - U z.1) ≤ Nat.floor (z.2 : ℝ) := Nat.floor_mono h1
      have h3 : Nat.floor (z.2 : ℝ) = z.2 := by simp
      omega
    have hhi : z.2 ≤ Nat.ceil (r * (z.1 : ℝ) + U z.1) := by
      have h1 : (z.2 : ℝ) ≤ r * (z.1 : ℝ) + U z.1 := by linarith [(abs_le.mp hU).2]
      have h2 : (z.2 : ℝ) ≤ (Nat.ceil (r * (z.1 : ℝ) + U z.1) : ℝ) := le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    exact ⟨rfl, hlo, hhi⟩
  have hcard : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < Real.sqrt (z.1 : ℝ))).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 M, (2 * U m + 3) := by
    have h1a := Finset.card_biUnion_le (s := Finset.Icc 1 M)
      (t := fun m => ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - U m)) (Nat.ceil (r * (m : ℝ) + U m)))
    have h1b : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
        |(z.2 : ℝ) - r * (z.1 : ℝ)| < Real.sqrt (z.1 : ℝ))).card : ℝ)
        ≤ ((∑ m ∈ Finset.Icc 1 M, (({m} : Finset ℕ) ×ˢ Finset.Icc
            (Nat.floor (r * (m : ℝ) - U m)) (Nat.ceil (r * (m : ℝ) + U m))).card : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) h1a
    refine le_trans h1b ?_
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro m hm
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    have hUm : 0 ≤ U m := Real.sqrt_nonneg _
    exact card_Icc_strip_le (mul_nonneg hr0 (Nat.cast_nonneg m)) hUm
  have hsum : ∑ m ∈ Finset.Icc 1 M, (2 * U m + 3) ≤ 5 * (M : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 : ∑ m ∈ Finset.Icc 1 M, (2 * U m + 3)
        ≤ ∑ _m ∈ Finset.Icc 1 M, (2 * Real.sqrt (M : ℝ) + 3) := by
      apply Finset.sum_le_sum
      intro m hm
      have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
      have h1a : Real.sqrt (m : ℝ) ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt hmM
      simp only [U]
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (Finset.Icc 1 M).card = M := by rw [Nat.card_Icc]; omega
    rw [h2] at h1
    have h3 : (M : ℝ) ^ (3 / 2 : ℝ) = (M : ℝ) * Real.sqrt (M : ℝ) := by
      have h3a : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [h3a, Real.rpow_add (by positivity), Real.rpow_one, Real.sqrt_eq_rpow]
    have h4 : 1 ≤ Real.sqrt (M : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hM1)
    have h5 : (M : ℝ) * (2 * Real.sqrt (M : ℝ) + 3) ≤ (M : ℝ) * (5 * Real.sqrt (M : ℝ)) := by
      have h5a : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
      have h5b : 2 * Real.sqrt (M : ℝ) + 3 ≤ 5 * Real.sqrt (M : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_left h5b h5a
    rw [h3]
    linarith
  have hMle : (M : ℝ) ≤ C₁ * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (M : ℝ) ≤ (M₀ : ℝ) + (2 * (N : ℝ) / c') ^ (1 / ((d - 2 : ℕ) : ℝ)) := by
      simp only [M]; push_cast
      have h2 : ((Nat.floor ((2 * (N : ℝ) / c') ^ (1 / ((d - 2 : ℕ) : ℝ))) : ℕ) : ℝ)
          ≤ (2 * (N : ℝ) / c') ^ (1 / ((d - 2 : ℕ) : ℝ)) := Nat.floor_le (by positivity)
      linarith
    have h2 : (2 * (N : ℝ) / c') ^ (1 / ((d - 2 : ℕ) : ℝ))
        = (2 / c') ^ (1 / ((d - 2 : ℕ) : ℝ)) * (N : ℝ) ^ (1 / ((d - 2 : ℕ) : ℝ)) := by
      have h3 : 2 * (N : ℝ) / c' = (2 / c') * (N : ℝ) := by ring
      rw [h3, Real.mul_rpow (by positivity) (by positivity)]
    have h3 : (N : ℝ) ^ (1 / ((d - 2 : ℕ) : ℝ)) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
      have h4 : (1 : ℝ) / ((d - 2 : ℕ) : ℝ) ≤ 1 / 2 := by
        have h5 : (2 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d - 2)
        exact one_div_le_one_div_of_le (by norm_num) h5
      exact h4
    have h4 : (M₀ : ℝ) ≤ (M₀ : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg M₀)
        (Real.one_le_rpow (by exact_mod_cast hN) (by norm_num))
    have h5 : 0 ≤ (2 / c') ^ (1 / ((d - 2 : ℕ) : ℝ)) := by positivity
    have h6 := mul_le_mul_of_nonneg_left h3 h5
    simp only [C₁]
    linarith
  have hMpow : (M : ℝ) ^ (3 / 2 : ℝ) ≤ C₁ ^ (3 / 2 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : (M : ℝ) ^ (3 / 2 : ℝ) ≤ (C₁ * (N : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hMle (by positivity)
    have h2 : (C₁ * (N : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) = C₁ ^ (3 / 2 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow hC₁ (by positivity), ← Real.rpow_mul (by positivity)]
      have h3 : (1 / 2 : ℝ) * (3 / 2 : ℝ) = 3 / 4 := by norm_num
      rw [h3]
    linarith
  linarith

theorem strip_card_le_d2_lin {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 4 ≤ f.totalDegree)
    {r : ℝ} (hr0 : 0 ≤ r) {R S₁ : Polynomial ℝ} {c' : ℝ} (hc' : 0 < c')
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    (hφ : ∀ u : ℝ, c' * (1 + u ^ 2) ≤ R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r) :
    ∃ (δ K : ℝ), 0 < δ ∧ 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
        ≤ K * (N : ℝ) ^ (3 / 4 : ℝ) := by
  set d := f.totalDegree
  obtain ⟨K₁, hK₁0, hK₁⟩ := strip_card_le_d2 f hbij hd hr0 hc' hQ hP1 hφ
  obtain ⟨δ, hδ, hann⟩ := strip_annulus_d2 f hc' hQ hP1 hφ (by omega) α
  set M₁ : ℕ := Nat.ceil (1 / δ ^ 2) + 1
  set C₁ : ℝ := (M₁ : ℝ) * (2 * δ * (M₁ : ℝ) + 3)
  set C₃ : ℝ := (2 * δ + 3) * (2 / c') ^ (2 / ((d - 1 : ℕ) : ℝ))
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₃ : 0 ≤ C₃ := by
    have h1 : 0 ≤ (2 / c') ^ (2 / ((d - 1 : ℕ) : ℝ)) := by positivity
    positivity
  refine ⟨δ, C₁ + K₁ + C₃, hδ, by positivity, fun N hN => ?_⟩
  set T := (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))
  set T₁ := T.filter (fun z : ℕ × ℕ => z.1 < M₁)
  set T₂ := T.filter (fun z : ℕ × ℕ =>
      M₁ ≤ z.1 ∧ |(z.2 : ℝ) - r * (z.1 : ℝ)| < Real.sqrt (z.1 : ℝ))
  set T₃ := T.filter (fun z : ℕ × ℕ =>
      M₁ ≤ z.1 ∧ Real.sqrt (z.1 : ℝ) ≤ |(z.2 : ℝ) - r * (z.1 : ℝ)|)
  set M' : ℕ := Nat.floor ((2 * (N : ℝ) / c') ^ (1 / ((d - 1 : ℕ) : ℝ)))
  have hsub : T ⊆ T₁ ∪ T₂ ∪ T₃ := by
    intro z hz
    rw [Finset.mem_union, Finset.mem_union]
    by_cases h1 : z.1 < M₁
    · left; left
      exact Finset.mem_filter.mpr ⟨hz, h1⟩
    · by_cases h2 : |(z.2 : ℝ) - r * (z.1 : ℝ)| < Real.sqrt (z.1 : ℝ)
      · left; right
        exact Finset.mem_filter.mpr ⟨hz, not_lt.mp h1, h2⟩
      · right
        exact Finset.mem_filter.mpr ⟨hz, not_lt.mp h1, not_lt.mp h2⟩
  have hcard : (T.card : ℝ) ≤ (T₁.card : ℝ) + (T₂.card : ℝ) + (T₃.card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (T₁ ∪ T₂) T₃
    have h3 := Finset.card_union_le T₁ T₂
    have h4 : (T.card : ℝ) ≤ ((T₁ ∪ T₂ ∪ T₃).card : ℝ) := by exact_mod_cast h1
    have h5 : ((T₁ ∪ T₂ ∪ T₃).card : ℝ) ≤ ((T₁ ∪ T₂).card : ℝ) + (T₃.card : ℝ) := by
      exact_mod_cast h2
    have h6 : ((T₁ ∪ T₂).card : ℝ) ≤ (T₁.card : ℝ) + (T₂.card : ℝ) := by exact_mod_cast h3
    linarith
  have hT₂ : T₂ ⊆ (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < Real.sqrt (z.1 : ℝ)) := by
    intro z hz
    obtain ⟨hz1, _, hz2⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz3, _⟩ := Finset.mem_filter.mp hz1
    exact Finset.mem_filter.mpr ⟨hz3, hz2⟩
  have hT₂c : (T₂.card : ℝ) ≤ K₁ * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 := Finset.card_le_card hT₂
    have h2 : (T₂.card : ℝ) ≤ (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
        |(z.2 : ℝ) - r * (z.1 : ℝ)| < Real.sqrt (z.1 : ℝ))).card : ℝ) := by exact_mod_cast h1
    exact le_trans h2 (hK₁ N hN)
  have hT₁c : (T₁.card : ℝ) ≤ C₁ := by
    have h1 : T₁ ⊆ (Finset.Icc 1 M₁).biUnion (fun m =>
        ({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - δ * (m : ℝ))) (Nat.ceil (r * (m : ℝ) + δ * (m : ℝ)))) := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz3, hz4⟩ := Finset.mem_filter.mp hz1
      have hz1' : 1 ≤ z.1 := by
        by_contra h0
        have h0' : z.1 = 0 := by omega
        rw [h0'] at hz4
        simp only [Nat.cast_zero, mul_zero, sub_zero] at hz4
        have hposn : 0 ≤ |(z.2 : ℝ)| := abs_nonneg _
        linarith
      refine Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_Icc.mpr ⟨hz1', le_of_lt hz2⟩, ?_⟩
      rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
      have hlo : Nat.floor (r * (z.1 : ℝ) - δ * (z.1 : ℝ)) ≤ z.2 := by
        have h1 : r * (z.1 : ℝ) - δ * (z.1 : ℝ) ≤ (z.2 : ℝ) := by
          linarith [(abs_le.mp (le_of_lt hz4)).1]
        have h2 : Nat.floor (r * (z.1 : ℝ) - δ * (z.1 : ℝ)) ≤ Nat.floor (z.2 : ℝ) :=
          Nat.floor_mono h1
        have h3 : Nat.floor (z.2 : ℝ) = z.2 := by simp
        omega
      have hhi : z.2 ≤ Nat.ceil (r * (z.1 : ℝ) + δ * (z.1 : ℝ)) := by
        have h1 : (z.2 : ℝ) ≤ r * (z.1 : ℝ) + δ * (z.1 : ℝ) := by
          linarith [(abs_le.mp (le_of_lt hz4)).2]
        have h2 : (z.2 : ℝ) ≤ (Nat.ceil (r * (z.1 : ℝ) + δ * (z.1 : ℝ)) : ℝ) :=
          le_trans h1 (Nat.le_ceil _)
        exact_mod_cast h2
      exact ⟨rfl, hlo, hhi⟩
    have h2 := Finset.card_biUnion_le (s := Finset.Icc 1 M₁)
      (t := fun m => ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - δ * (m : ℝ))) (Nat.ceil (r * (m : ℝ) + δ * (m : ℝ))))
    have h3 : (T₁.card : ℝ) ≤ ∑ m ∈ Finset.Icc 1 M₁, (2 * δ * (m : ℝ) + 3) := by
      have h3a : (T₁.card : ℝ) ≤ ((∑ m ∈ Finset.Icc 1 M₁, (({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - δ * (m : ℝ))) (Nat.ceil (r * (m : ℝ) + δ * (m : ℝ)))).card : ℕ) : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card h1) h2
      refine le_trans h3a ?_
      rw [Nat.cast_sum]
      apply Finset.sum_le_sum
      intro m hm
      rw [Finset.card_product, Finset.card_singleton, one_mul]
      have hUm : 0 ≤ δ * (m : ℝ) := by positivity
      have hcard' := card_Icc_strip_le (mul_nonneg hr0 (Nat.cast_nonneg m)) hUm
      have heq : 2 * (δ * (m : ℝ)) + 3 = 2 * δ * (m : ℝ) + 3 := by ring
      linarith
    have h4 : ∑ m ∈ Finset.Icc 1 M₁, (2 * δ * (m : ℝ) + 3) ≤ C₁ := by
      have h4a : ∑ m ∈ Finset.Icc 1 M₁, (2 * δ * (m : ℝ) + 3)
          ≤ ∑ _m ∈ Finset.Icc 1 M₁, (2 * δ * (M₁ : ℝ) + 3) := by
        apply Finset.sum_le_sum
        intro m hm
        have hmM : (m : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
        have h4b : 0 ≤ 2 * δ := by positivity
        have h4c := mul_le_mul_of_nonneg_left hmM h4b
        linarith
      rw [Finset.sum_const, nsmul_eq_mul] at h4a
      have h4d : (Finset.Icc 1 M₁).card = M₁ := by rw [Nat.card_Icc]; omega
      rw [h4d] at h4a
      simp only [C₁]
      linarith
    linarith
  have hT₃c : (T₃.card : ℝ) ≤ C₃ * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hmem : ∀ z ∈ T₃, 1 ≤ z.1 ∧ z.1 ≤ M' ∧ |(z.2 : ℝ) - r * (z.1 : ℝ)| ≤ δ * (z.1 : ℝ) := by
      intro z hz
      obtain ⟨hz1, hz2, hz3⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz4, hz5⟩ := Finset.mem_filter.mp hz1
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz4
      obtain ⟨hzSec, hzf⟩ := sectorInv_spec f hbij k
      have hkN : (k : ℝ) ≤ (N : ℝ) := by
        have : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact_mod_cast this
      set m : ℕ := (sectorInv f hbij k).1
      set n : ℕ := (sectorInv f hbij k).2
      have hmn : (n : ℝ) ≤ α * (m : ℝ) := hzSec
      have hstrip : |(n : ℝ) - r * (m : ℝ)| < δ * (m : ℝ) := hz5
      have hlo : Real.sqrt (m : ℝ) ≤ |(n : ℝ) - r * (m : ℝ)| := hz3
      have hfN : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f ≤ (N : ℝ) := by rw [hzf]; exact hkN
      have hm1 : 1 ≤ m := by
        by_contra h0
        have h0' : m = 0 := by omega
        have hlo' : Real.sqrt (m : ℝ) ≤ |(n : ℝ) - r * (m : ℝ)| := hlo
        have hst' : |(n : ℝ) - r * (m : ℝ)| < δ * (m : ℝ) := hstrip
        rw [h0'] at hlo' hst'
        simp only [Nat.cast_zero, mul_zero, sub_zero, Real.sqrt_zero] at hlo' hst'
        have hposn : 0 ≤ |(n : ℝ)| := abs_nonneg _
        linarith
      have hannm := hann m n hm1 hmn hlo hstrip
      have h1 : (m : ℝ) ≤ ((n : ℝ) - r * (m : ℝ)) ^ 2 := by
        have h1a : Real.sqrt (m : ℝ) ^ 2 ≤ |(n : ℝ) - r * (m : ℝ)| ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hlo 2
        rw [Real.sq_sqrt (Nat.cast_nonneg m), sq_abs] at h1a
        exact h1a
      have h2 : (c' / 2) * (m : ℝ) ^ (d - 1) ≤ (N : ℝ) := by
        have h2a : (c' / 2) * (m : ℝ) ^ (d - 1) = (c' / 2) * (m : ℝ) * (m : ℝ) ^ (d - 2) := by
          have h2b : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 2) * (m : ℝ) := by
            have : d - 1 = (d - 2) + 1 := by omega
            conv_lhs => rw [this]
            exact pow_succ _ _
          rw [h2b]; ring
        rw [h2a]
        have h2c : 0 ≤ (c' / 2) * (m : ℝ) ^ (d - 2) := by positivity
        have h2d := mul_le_mul_of_nonneg_left h1 h2c
        linarith
      have h3 : (m : ℝ) ^ (d - 1) ≤ 2 * (N : ℝ) / c' := by
        rw [le_div_iff₀ hc']; linarith
      have h4 : (m : ℝ) ≤ (2 * (N : ℝ) / c') ^ (1 / ((d - 1 : ℕ) : ℝ)) := by
        have h4a : ((m : ℝ) ^ (d - 1)) ^ (1 / ((d - 1 : ℕ) : ℝ))
            ≤ (2 * (N : ℝ) / c') ^ (1 / ((d - 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h3 (by positivity)
        have h4b : ((m : ℝ) ^ (d - 1)) ^ (1 / ((d - 1 : ℕ) : ℝ)) = (m : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have h4c : ((d - 1 : ℕ) : ℝ) * (1 / ((d - 1 : ℕ) : ℝ)) = 1 := by
            have h4d : ((d - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 1 ≠ 0)
            field_simp
          rw [h4c, Real.rpow_one]
        linarith
      have h5 : m ≤ M' := Nat.le_floor h4
      exact ⟨hm1, h5, le_of_lt hstrip⟩
    have hsub3 : T₃ ⊆ (Finset.Icc 1 M').biUnion (fun m =>
        ({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - δ * (m : ℝ))) (Nat.ceil (r * (m : ℝ) + δ * (m : ℝ)))) := by
      intro z hz
      obtain ⟨hm1, hmM', hU⟩ := hmem z hz
      refine Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_Icc.mpr ⟨hm1, hmM'⟩, ?_⟩
      rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
      have hlo : Nat.floor (r * (z.1 : ℝ) - δ * (z.1 : ℝ)) ≤ z.2 := by
        have h1 : r * (z.1 : ℝ) - δ * (z.1 : ℝ) ≤ (z.2 : ℝ) := by linarith [(abs_le.mp hU).1]
        have h2 : Nat.floor (r * (z.1 : ℝ) - δ * (z.1 : ℝ)) ≤ Nat.floor (z.2 : ℝ) :=
          Nat.floor_mono h1
        have h3 : Nat.floor (z.2 : ℝ) = z.2 := by simp
        omega
      have hhi : z.2 ≤ Nat.ceil (r * (z.1 : ℝ) + δ * (z.1 : ℝ)) := by
        have h1 : (z.2 : ℝ) ≤ r * (z.1 : ℝ) + δ * (z.1 : ℝ) := by linarith [(abs_le.mp hU).2]
        have h2 : (z.2 : ℝ) ≤ (Nat.ceil (r * (z.1 : ℝ) + δ * (z.1 : ℝ)) : ℝ) :=
          le_trans h1 (Nat.le_ceil _)
        exact_mod_cast h2
      exact ⟨rfl, hlo, hhi⟩
    have h1 := Finset.card_biUnion_le (s := Finset.Icc 1 M')
      (t := fun m => ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - δ * (m : ℝ))) (Nat.ceil (r * (m : ℝ) + δ * (m : ℝ))))
    have h2 : (T₃.card : ℝ) ≤ ∑ m ∈ Finset.Icc 1 M', (2 * δ * (m : ℝ) + 3) := by
      have h2a : (T₃.card : ℝ) ≤ ((∑ m ∈ Finset.Icc 1 M', (({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - δ * (m : ℝ))) (Nat.ceil (r * (m : ℝ) + δ * (m : ℝ)))).card : ℕ) : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub3) h1
      refine le_trans h2a ?_
      rw [Nat.cast_sum]
      apply Finset.sum_le_sum
      intro m hm
      rw [Finset.card_product, Finset.card_singleton, one_mul]
      have hUm : 0 ≤ δ * (m : ℝ) := by positivity
      have hcard' := card_Icc_strip_le (mul_nonneg hr0 (Nat.cast_nonneg m)) hUm
      have heq : 2 * (δ * (m : ℝ)) + 3 = 2 * δ * (m : ℝ) + 3 := by ring
      linarith
    have h3 : ∑ m ∈ Finset.Icc 1 M', (2 * δ * (m : ℝ) + 3) ≤ (2 * δ + 3) * ((M' : ℝ) ^ 2) := by
      have h3a : ∑ m ∈ Finset.Icc 1 M', (2 * δ * (m : ℝ) + 3)
          ≤ ∑ m ∈ Finset.Icc 1 M', ((2 * δ + 3) * (m : ℝ)) := by
        apply Finset.sum_le_sum
        intro m hm
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
          have : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          exact_mod_cast this
        have h3b : 0 ≤ 2 * δ := by positivity
        linarith
      have h3c : ∑ m ∈ Finset.Icc 1 M', ((2 * δ + 3) * (m : ℝ))
          = (2 * δ + 3) * ∑ m ∈ Finset.Icc 1 M', (m : ℝ) := by rw [← Finset.mul_sum]
      rw [h3c] at h3a
      have h3d : ∑ m ∈ Finset.Icc 1 M', (m : ℝ) ≤ (M' : ℝ) ^ 2 := by
        have h3e : ∑ m ∈ Finset.Icc 1 M', (m : ℝ) ≤ ∑ _m ∈ Finset.Icc 1 M', (M' : ℝ) := by
          apply Finset.sum_le_sum
          intro m hm
          exact_mod_cast (Finset.mem_Icc.mp hm).2
        rw [Finset.sum_const, nsmul_eq_mul] at h3e
        have h3f : (Finset.Icc 1 M').card = M' := by rw [Nat.card_Icc]; omega
        rw [h3f] at h3e
        have h3g : (M' : ℝ) * (M' : ℝ) = (M' : ℝ) ^ 2 := by ring
        linarith
      have h3h : 0 ≤ 2 * δ + 3 := by positivity
      have h3i := mul_le_mul_of_nonneg_left h3d h3h
      linarith
    have h4 : (M' : ℝ) ^ 2 ≤ (2 / c') ^ (2 / ((d - 1 : ℕ) : ℝ)) * (N : ℝ) ^ (3 / 4 : ℝ) := by
      have h4a : (M' : ℝ) ≤ (2 * (N : ℝ) / c') ^ (1 / ((d - 1 : ℕ) : ℝ)) :=
        Nat.floor_le (by positivity)
      have h4b : (M' : ℝ) ^ 2 ≤ ((2 * (N : ℝ) / c') ^ (1 / ((d - 1 : ℕ) : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg M') h4a 2
      have h4c : ((2 * (N : ℝ) / c') ^ (1 / ((d - 1 : ℕ) : ℝ))) ^ 2
          = (2 * (N : ℝ) / c') ^ (2 / ((d - 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        push_cast
        ring
      rw [h4c] at h4b
      have h4e : (2 * (N : ℝ) / c') ^ (2 / ((d - 1 : ℕ) : ℝ))
          = (2 / c') ^ (2 / ((d - 1 : ℕ) : ℝ)) * (N : ℝ) ^ (2 / ((d - 1 : ℕ) : ℝ)) := by
        have h4f : 2 * (N : ℝ) / c' = (2 / c') * (N : ℝ) := by ring
        rw [h4f, Real.mul_rpow (by positivity) (by positivity)]
      rw [h4e] at h4b
      have h4g : (N : ℝ) ^ (2 / ((d - 1 : ℕ) : ℝ)) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
        have h4h : (2 : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ 3 / 4 := by
          have h4i : (3 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ d - 1)
          have h4j : (2 : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ 2 / 3 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4i
          linarith
        exact h4h
      have h4k : 0 ≤ (2 / c') ^ (2 / ((d - 1 : ℕ) : ℝ)) := by positivity
      have h4l := mul_le_mul_of_nonneg_left h4g h4k
      linarith
    have h5 : (2 * δ + 3) * ((M' : ℝ) ^ 2) ≤ C₃ * (N : ℝ) ^ (3 / 4 : ℝ) := by
      have h5a : 0 ≤ 2 * δ + 3 := by positivity
      have h5b := mul_le_mul_of_nonneg_left h4 h5a
      simp only [C₃]
      linarith
    linarith
  have hN1 : 1 ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have hC₁N : C₁ ≤ C₁ * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hN1 hC₁
    linarith
  have hK : (C₁ + K₁ + C₃) * (N : ℝ) ^ (3 / 4 : ℝ)
      = C₁ * (N : ℝ) ^ (3 / 4 : ℝ) + K₁ * (N : ℝ) ^ (3 / 4 : ℝ) + C₃ * (N : ℝ) ^ (3 / 4 : ℝ) := by ring
  linarith

theorem strip_card_le_d2_const {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 4 ≤ f.totalDegree)
    {r : ℝ} (hr0 : 0 ≤ r) {R S₁ : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hφ : ∀ u : ℝ, |u| ≤ η → ε ≤ R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < η)).card : ℝ) ≤ K * (N : ℝ) ^ (1 / 2 : ℝ) := by
  set d := f.totalDegree
  obtain ⟨B₄, B₂, B₃, C₀, hB₄0, hB₂0, hB₃0, hC₀0, hraw⟩ :=
    strip_raw_d2_gen f hQ hP1 (by omega) α
  set E₀ : ℝ := B₄ * η ^ 3 + B₂ * η ^ 2 + B₃ * η + C₀
  have hE₀ : 0 ≤ E₀ := by positivity
  set M₀ : ℕ := Nat.ceil (2 * E₀ / ε) + 1
  have hM₀1 : 1 ≤ M₀ := by simp only [M₀]; omega
  set C₁ : ℝ := (M₀ : ℝ) + (1 + 2 / ε) ^ (1 / 2 : ℝ)
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨(2 * η + 3) * (C₁ + 1), by positivity, fun N hN => ?_⟩
  set M : ℕ := M₀ + Nat.floor ((2 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ)))
  have hmem : ∀ z ∈ (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η), z.1 ≤ M := by
    intro z hz
    obtain ⟨hzL, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzL
    obtain ⟨hzSec, hzf⟩ := sectorInv_spec f hbij k
    have hkN : (k : ℝ) ≤ (N : ℝ) := by
      have : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact_mod_cast this
    set m : ℕ := (sectorInv f hbij k).1
    set n : ℕ := (sectorInv f hbij k).2
    have hmn : (n : ℝ) ≤ α * (m : ℝ) := hzSec
    have hstrip : |(n : ℝ) - r * (m : ℝ)| < η := hzS
    have hfN : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f ≤ (N : ℝ) := by rw [hzf]; exact hkN
    by_cases hM₀m : M₀ ≤ m
    · have hm1 : 1 ≤ m := le_trans hM₀1 hM₀m
      have hrawm := hraw m n hm1 hmn
      set u : ℝ := (n : ℝ) - r * (m : ℝ)
      have huη : |u| ≤ η := le_of_lt hstrip
      have hφu : ε ≤ R.eval r * u ^ 2 + S₁.eval r * u
          + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).eval r := hφ u huη
      have hE : B₄ * |u| ^ 3 + B₂ * u ^ 2 + B₃ * |u| + C₀ ≤ E₀ := by
        have h1 : |u| ^ 3 ≤ η ^ 3 := pow_le_pow_left₀ (abs_nonneg u) huη 3
        have h2 : u ^ 2 ≤ η ^ 2 := by
          have h2a : |u| ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (abs_nonneg u) huη 2
          rw [sq_abs] at h2a
          exact h2a
        have h3 : B₄ * |u| ^ 3 ≤ B₄ * η ^ 3 := mul_le_mul_of_nonneg_left h1 hB₄0
        have h4 : B₂ * u ^ 2 ≤ B₂ * η ^ 2 := mul_le_mul_of_nonneg_left h2 hB₂0
        have h5 : B₃ * |u| ≤ B₃ * η := mul_le_mul_of_nonneg_left huη hB₃0
        simp only [E₀]
        linarith
      have hmbig : 2 * E₀ / ε < (m : ℝ) := by
        have h1 : 2 * E₀ / ε ≤ (Nat.ceil (2 * E₀ / ε) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (2 * E₀ / ε) : ℝ) + 1 = (M₀ : ℝ) := by
          simp only [M₀]; push_cast; ring
        have h3 : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM₀m
        linarith
      have h2E : 2 * E₀ < ε * (m : ℝ) := by
        have h1 := mul_lt_mul_of_pos_right hmbig hε
        have h2 : 2 * E₀ / ε * ε = 2 * E₀ := div_mul_cancel₀ (2 * E₀) (ne_of_gt hε)
        linarith
      have hlow : (ε / 2) * (m : ℝ) ^ (d - 2) ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
        have h1 : ε * (m : ℝ) ^ (d - 2)
            ≤ (R.eval r * u ^ 2 + S₁.eval r * u
                + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).eval r)
              * (m : ℝ) ^ (d - 2) :=
          mul_le_mul_of_nonneg_right hφu (by positivity)
        have h2 : (B₄ * |u| ^ 3 + B₂ * u ^ 2 + B₃ * |u| + C₀) * (m : ℝ) ^ (d - 3)
            ≤ E₀ * (m : ℝ) ^ (d - 3) :=
          mul_le_mul_of_nonneg_right hE (by positivity)
        have h3 : (ε / 2) * (m : ℝ) ^ (d - 2)
            = (m : ℝ) ^ (d - 3) * ((ε / 2) * (m : ℝ)) := by
          have h4 : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 3) * (m : ℝ) := by
            have h5 : d - 2 = (d - 3) + 1 := by omega
            conv_lhs => rw [h5]
            exact pow_succ _ _
          rw [h4]; ring
        have h4 : ε * (m : ℝ) ^ (d - 2) - E₀ * (m : ℝ) ^ (d - 3)
            = (m : ℝ) ^ (d - 3) * (ε * (m : ℝ) - E₀) := by
          have h5 : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 3) * (m : ℝ) := by
            have h6 : d - 2 = (d - 3) + 1 := by omega
            conv_lhs => rw [h6]
            exact pow_succ _ _
          rw [h5]; ring
        have h5 : (m : ℝ) ^ (d - 3) * ((ε / 2) * (m : ℝ))
            ≤ (m : ℝ) ^ (d - 3) * (ε * (m : ℝ) - E₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have h1 : (ε / 2) * (m : ℝ) ^ (d - 2) ≤ (N : ℝ) := le_trans hlow hfN
      have h2 : (m : ℝ) ^ (d - 2) ≤ 2 * (N : ℝ) / ε := by
        rw [le_div_iff₀ hε]; linarith
      have h3 : (m : ℝ) ≤ (2 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ)) := by
        have h3a : ((m : ℝ) ^ (d - 2)) ^ (1 / ((d - 2 : ℕ) : ℝ))
            ≤ (2 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
        have h3b : ((m : ℝ) ^ (d - 2)) ^ (1 / ((d - 2 : ℕ) : ℝ)) = (m : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have h3c : ((d - 2 : ℕ) : ℝ) * (1 / ((d - 2 : ℕ) : ℝ)) = 1 := by
            have h3d : ((d - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 2 ≠ 0)
            field_simp
          rw [h3c, Real.rpow_one]
        linarith
      have h4 : m ≤ Nat.floor ((2 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ))) := Nat.le_floor h3
      simp only [M]; omega
    · simp only [M]; omega
  have hsub : (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η) ⊆
      (Finset.Icc 0 M).biUnion (fun m =>
        ({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - η)) (Nat.ceil (r * (m : ℝ) + η))) := by
    intro z hz
    have hmM := hmem z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hmM⟩, ?_⟩
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    have hlo : Nat.floor (r * (z.1 : ℝ) - η) ≤ z.2 := by
      have h1 : r * (z.1 : ℝ) - η ≤ (z.2 : ℝ) := by linarith [(abs_le.mp (le_of_lt hz2)).1]
      have h2 : Nat.floor (r * (z.1 : ℝ) - η) ≤ Nat.floor (z.2 : ℝ) := Nat.floor_mono h1
      have h3 : Nat.floor (z.2 : ℝ) = z.2 := by simp
      omega
    have hhi : z.2 ≤ Nat.ceil (r * (z.1 : ℝ) + η) := by
      have h1 : (z.2 : ℝ) ≤ r * (z.1 : ℝ) + η := by linarith [(abs_le.mp (le_of_lt hz2)).2]
      have h2 : (z.2 : ℝ) ≤ (Nat.ceil (r * (z.1 : ℝ) + η) : ℝ) := le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    exact ⟨rfl, hlo, hhi⟩
  have hcard : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η)).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 0 M, (2 * η + 3) := by
    have h1a := Finset.card_biUnion_le (s := Finset.Icc 0 M)
      (t := fun m => ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - η)) (Nat.ceil (r * (m : ℝ) + η)))
    have h1b : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
        |(z.2 : ℝ) - r * (z.1 : ℝ)| < η)).card : ℝ)
        ≤ ((∑ m ∈ Finset.Icc 0 M, (({m} : Finset ℕ) ×ˢ Finset.Icc
            (Nat.floor (r * (m : ℝ) - η)) (Nat.ceil (r * (m : ℝ) + η))).card : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) h1a
    refine le_trans h1b ?_
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro m _
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact card_Icc_strip_le (mul_nonneg hr0 (Nat.cast_nonneg m)) (le_of_lt hη)
  have hsum : ∑ m ∈ Finset.Icc 0 M, (2 * η + 3) ≤ (2 * η + 3) * ((M : ℝ) + 1) := by
    have h1 : ∑ _m ∈ Finset.Icc 0 M, (2 * η + 3) = (Finset.Icc 0 M).card * (2 * η + 3) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (Finset.Icc 0 M).card = M + 1 := by rw [Nat.card_Icc]; omega
    rw [h1, h2]
    push_cast
    have h3 : (0 : ℝ) ≤ 2 * η + 3 := by positivity
    nlinarith
  have hMle : (M : ℝ) + 1 ≤ (C₁ + 1) * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (M : ℝ) ≤ (M₀ : ℝ) + (2 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ)) := by
      simp only [M]; push_cast
      have h2 : ((Nat.floor ((2 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ))) : ℕ) : ℝ)
          ≤ (2 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ)) := Nat.floor_le (by positivity)
      linarith
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNhalf : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have h2 : (2 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ))
        ≤ (1 + 2 / ε) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h2a : (2 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ))
          ≤ (max 1 (2 * (N : ℝ) / ε)) ^ (1 / ((d - 2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by positivity)
      have h2b : (max 1 (2 * (N : ℝ) / ε)) ^ (1 / ((d - 2 : ℕ) : ℝ))
          ≤ (max 1 (2 * (N : ℝ) / ε)) ^ (1 / 2 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
        have h2b' : (1 : ℝ) / ((d - 2 : ℕ) : ℝ) ≤ 1 / 2 := by
          have h2b'' : (2 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d - 2)
          exact one_div_le_one_div_of_le (by norm_num) h2b''
        exact h2b'
      have h2c : max 1 (2 * (N : ℝ) / ε) ≤ (1 + 2 / ε) * (N : ℝ) := by
        have h2c' : 2 * (N : ℝ) / ε = (2 / ε) * (N : ℝ) := by ring
        rw [max_le_iff]
        constructor
        · have h2c'' : 0 ≤ 2 / ε := by positivity
          nlinarith
        · rw [h2c']
          have h2c'' : 0 ≤ (N : ℝ) := by positivity
          nlinarith
      have h2d : (max 1 (2 * (N : ℝ) / ε)) ^ (1 / 2 : ℝ)
          ≤ ((1 + 2 / ε) * (N : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h2c (by positivity)
      have h2e : ((1 + 2 / ε) * (N : ℝ)) ^ (1 / 2 : ℝ)
          = (1 + 2 / ε) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
        Real.mul_rpow (by positivity) (by positivity)
      linarith
    have h3 : (M₀ : ℝ) ≤ (M₀ : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg M₀) hNhalf
    simp only [C₁]
    linarith
  have hfin : (2 * η + 3) * ((M : ℝ) + 1) ≤ (2 * η + 3) * (C₁ + 1) * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hMle (by positivity : (0 : ℝ) ≤ 2 * η + 3)
    linarith
  linarith

theorem strip_card_le_d2_hole {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 4 ≤ f.totalDegree)
    {r u₀ : ℝ} (hr0 : 0 ≤ r) {R S₁ : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    {ε η ρ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hφ : ∀ u : ℝ, |u| ≤ η → ρ ≤ |u - u₀| → ε ≤ R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < η ∧
          ρ ≤ |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀|)).card : ℝ) ≤ K * (N : ℝ) ^ (1 / 2 : ℝ) := by
  set d := f.totalDegree
  obtain ⟨B₄, B₂, B₃, C₀, hB₄0, hB₂0, hB₃0, hC₀0, hraw⟩ :=
    strip_raw_d2_gen f hQ hP1 (by omega) α
  set E₀ : ℝ := B₄ * η ^ 3 + B₂ * η ^ 2 + B₃ * η + C₀
  have hE₀ : 0 ≤ E₀ := by positivity
  set M₀ : ℕ := Nat.ceil (2 * E₀ / ε) + 1
  have hM₀1 : 1 ≤ M₀ := by simp only [M₀]; omega
  set C₁ : ℝ := (M₀ : ℝ) + (1 + 2 / ε) ^ (1 / 2 : ℝ)
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨(2 * η + 3) * (C₁ + 1), by positivity, fun N hN => ?_⟩
  set M : ℕ := M₀ + Nat.floor ((2 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ)))
  have hmem : ∀ z ∈ (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η ∧
      ρ ≤ |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀|), z.1 ≤ M := by
    intro z hz
    obtain ⟨hzL, hzS, hzS'⟩ := Finset.mem_filter.mp hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzL
    obtain ⟨hzSec, hzf⟩ := sectorInv_spec f hbij k
    have hkN : (k : ℝ) ≤ (N : ℝ) := by
      have : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact_mod_cast this
    set m : ℕ := (sectorInv f hbij k).1
    set n : ℕ := (sectorInv f hbij k).2
    have hmn : (n : ℝ) ≤ α * (m : ℝ) := hzSec
    have hstrip : |(n : ℝ) - r * (m : ℝ)| < η := hzS
    have hhole : ρ ≤ |(n : ℝ) - r * (m : ℝ) - u₀| := hzS'
    have hfN : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f ≤ (N : ℝ) := by rw [hzf]; exact hkN
    by_cases hM₀m : M₀ ≤ m
    · have hm1 : 1 ≤ m := le_trans hM₀1 hM₀m
      have hrawm := hraw m n hm1 hmn
      set u : ℝ := (n : ℝ) - r * (m : ℝ)
      have huη : |u| ≤ η := le_of_lt hstrip
      have huρ : ρ ≤ |u - u₀| := hhole
      have hφu : ε ≤ R.eval r * u ^ 2 + S₁.eval r * u
          + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).eval r := hφ u huη huρ
      have hE : B₄ * |u| ^ 3 + B₂ * u ^ 2 + B₃ * |u| + C₀ ≤ E₀ := by
        have h1 : |u| ^ 3 ≤ η ^ 3 := pow_le_pow_left₀ (abs_nonneg u) huη 3
        have h2 : u ^ 2 ≤ η ^ 2 := by
          have h2a : |u| ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (abs_nonneg u) huη 2
          rw [sq_abs] at h2a
          exact h2a
        have h3 : B₄ * |u| ^ 3 ≤ B₄ * η ^ 3 := mul_le_mul_of_nonneg_left h1 hB₄0
        have h4 : B₂ * u ^ 2 ≤ B₂ * η ^ 2 := mul_le_mul_of_nonneg_left h2 hB₂0
        have h5 : B₃ * |u| ≤ B₃ * η := mul_le_mul_of_nonneg_left huη hB₃0
        simp only [E₀]
        linarith
      have hmbig : 2 * E₀ / ε < (m : ℝ) := by
        have h1 : 2 * E₀ / ε ≤ (Nat.ceil (2 * E₀ / ε) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (2 * E₀ / ε) : ℝ) + 1 = (M₀ : ℝ) := by
          simp only [M₀]; push_cast; ring
        have h3 : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM₀m
        linarith
      have h2E : 2 * E₀ < ε * (m : ℝ) := by
        have h1 := mul_lt_mul_of_pos_right hmbig hε
        have h2 : 2 * E₀ / ε * ε = 2 * E₀ := div_mul_cancel₀ (2 * E₀) (ne_of_gt hε)
        linarith
      have hlow : (ε / 2) * (m : ℝ) ^ (d - 2) ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
        have h1 : ε * (m : ℝ) ^ (d - 2)
            ≤ (R.eval r * u ^ 2 + S₁.eval r * u
                + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).eval r)
              * (m : ℝ) ^ (d - 2) :=
          mul_le_mul_of_nonneg_right hφu (by positivity)
        have h2 : (B₄ * |u| ^ 3 + B₂ * u ^ 2 + B₃ * |u| + C₀) * (m : ℝ) ^ (d - 3)
            ≤ E₀ * (m : ℝ) ^ (d - 3) :=
          mul_le_mul_of_nonneg_right hE (by positivity)
        have h3 : (ε / 2) * (m : ℝ) ^ (d - 2)
            = (m : ℝ) ^ (d - 3) * ((ε / 2) * (m : ℝ)) := by
          have h4 : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 3) * (m : ℝ) := by
            have h5 : d - 2 = (d - 3) + 1 := by omega
            conv_lhs => rw [h5]
            exact pow_succ _ _
          rw [h4]; ring
        have h4 : ε * (m : ℝ) ^ (d - 2) - E₀ * (m : ℝ) ^ (d - 3)
            = (m : ℝ) ^ (d - 3) * (ε * (m : ℝ) - E₀) := by
          have h5 : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 3) * (m : ℝ) := by
            have h6 : d - 2 = (d - 3) + 1 := by omega
            conv_lhs => rw [h6]
            exact pow_succ _ _
          rw [h5]; ring
        have h5 : (m : ℝ) ^ (d - 3) * ((ε / 2) * (m : ℝ))
            ≤ (m : ℝ) ^ (d - 3) * (ε * (m : ℝ) - E₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have h1 : (ε / 2) * (m : ℝ) ^ (d - 2) ≤ (N : ℝ) := le_trans hlow hfN
      have h2 : (m : ℝ) ^ (d - 2) ≤ 2 * (N : ℝ) / ε := by
        rw [le_div_iff₀ hε]; linarith
      have h3 : (m : ℝ) ≤ (2 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ)) := by
        have h3a : ((m : ℝ) ^ (d - 2)) ^ (1 / ((d - 2 : ℕ) : ℝ))
            ≤ (2 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
        have h3b : ((m : ℝ) ^ (d - 2)) ^ (1 / ((d - 2 : ℕ) : ℝ)) = (m : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have h3c : ((d - 2 : ℕ) : ℝ) * (1 / ((d - 2 : ℕ) : ℝ)) = 1 := by
            have h3d : ((d - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 2 ≠ 0)
            field_simp
          rw [h3c, Real.rpow_one]
        linarith
      have h4 : m ≤ Nat.floor ((2 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ))) := Nat.le_floor h3
      simp only [M]; omega
    · simp only [M]; omega
  have hsub : (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η ∧
      ρ ≤ |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀|) ⊆
      (Finset.Icc 0 M).biUnion (fun m =>
        ({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - η)) (Nat.ceil (r * (m : ℝ) + η))) := by
    intro z hz
    have hmM := hmem z hz
    obtain ⟨hz1, hz2, _⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hmM⟩, ?_⟩
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    have hlo : Nat.floor (r * (z.1 : ℝ) - η) ≤ z.2 := by
      have h1 : r * (z.1 : ℝ) - η ≤ (z.2 : ℝ) := by linarith [(abs_le.mp (le_of_lt hz2)).1]
      have h2 : Nat.floor (r * (z.1 : ℝ) - η) ≤ Nat.floor (z.2 : ℝ) := Nat.floor_mono h1
      have h3 : Nat.floor (z.2 : ℝ) = z.2 := by simp
      omega
    have hhi : z.2 ≤ Nat.ceil (r * (z.1 : ℝ) + η) := by
      have h1 : (z.2 : ℝ) ≤ r * (z.1 : ℝ) + η := by linarith [(abs_le.mp (le_of_lt hz2)).2]
      have h2 : (z.2 : ℝ) ≤ (Nat.ceil (r * (z.1 : ℝ) + η) : ℝ) := le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    exact ⟨rfl, hlo, hhi⟩
  have hcard : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η ∧
      ρ ≤ |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀|)).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 0 M, (2 * η + 3) := by
    have h1a := Finset.card_biUnion_le (s := Finset.Icc 0 M)
      (t := fun m => ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - η)) (Nat.ceil (r * (m : ℝ) + η)))
    have h1b : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
        |(z.2 : ℝ) - r * (z.1 : ℝ)| < η ∧
        ρ ≤ |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀|)).card : ℝ)
        ≤ ((∑ m ∈ Finset.Icc 0 M, (({m} : Finset ℕ) ×ˢ Finset.Icc
            (Nat.floor (r * (m : ℝ) - η)) (Nat.ceil (r * (m : ℝ) + η))).card : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) h1a
    refine le_trans h1b ?_
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro m _
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact card_Icc_strip_le (mul_nonneg hr0 (Nat.cast_nonneg m)) (le_of_lt hη)
  have hsum : ∑ m ∈ Finset.Icc 0 M, (2 * η + 3) ≤ (2 * η + 3) * ((M : ℝ) + 1) := by
    have h1 : ∑ _m ∈ Finset.Icc 0 M, (2 * η + 3) = (Finset.Icc 0 M).card * (2 * η + 3) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (Finset.Icc 0 M).card = M + 1 := by rw [Nat.card_Icc]; omega
    rw [h1, h2]
    push_cast
    have h3 : (0 : ℝ) ≤ 2 * η + 3 := by positivity
    nlinarith
  have hMle : (M : ℝ) + 1 ≤ (C₁ + 1) * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (M : ℝ) ≤ (M₀ : ℝ) + (2 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ)) := by
      simp only [M]; push_cast
      have h2 : ((Nat.floor ((2 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ))) : ℕ) : ℝ)
          ≤ (2 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ)) := Nat.floor_le (by positivity)
      linarith
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNhalf : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have h2 : (2 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ))
        ≤ (1 + 2 / ε) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h2a : (2 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ))
          ≤ (max 1 (2 * (N : ℝ) / ε)) ^ (1 / ((d - 2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by positivity)
      have h2b : (max 1 (2 * (N : ℝ) / ε)) ^ (1 / ((d - 2 : ℕ) : ℝ))
          ≤ (max 1 (2 * (N : ℝ) / ε)) ^ (1 / 2 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
        have h2b' : (1 : ℝ) / ((d - 2 : ℕ) : ℝ) ≤ 1 / 2 := by
          have h2b'' : (2 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d - 2)
          exact one_div_le_one_div_of_le (by norm_num) h2b''
        exact h2b'
      have h2c : max 1 (2 * (N : ℝ) / ε) ≤ (1 + 2 / ε) * (N : ℝ) := by
        have h2c' : 2 * (N : ℝ) / ε = (2 / ε) * (N : ℝ) := by ring
        rw [max_le_iff]
        constructor
        · have h2c'' : 0 ≤ 2 / ε := by positivity
          nlinarith
        · rw [h2c']
          have h2c'' : 0 ≤ (N : ℝ) := by positivity
          nlinarith
      have h2d : (max 1 (2 * (N : ℝ) / ε)) ^ (1 / 2 : ℝ)
          ≤ ((1 + 2 / ε) * (N : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h2c (by positivity)
      have h2e : ((1 + 2 / ε) * (N : ℝ)) ^ (1 / 2 : ℝ)
          = (1 + 2 / ε) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
        Real.mul_rpow (by positivity) (by positivity)
      linarith
    have h3 : (M₀ : ℝ) ≤ (M₀ : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg M₀) hNhalf
    simp only [C₁]
    linarith
  have hfin : (2 * η + 3) * ((M : ℝ) + 1) ≤ (2 * η + 3) * (C₁ + 1) * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hMle (by positivity : (0 : ℝ) ≤ 2 * η + 3)
    linarith
  linarith

theorem strip_raw_d3_gen (f : MvPolynomial (Fin 2) ℝ)
    {r : ℝ} {R S₁ : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    (hd : 4 ≤ f.totalDegree) (α : ℝ) :
    ∃ (B₅ B₄ B₃ B₂ C₀ : ℝ), 0 ≤ B₅ ∧ 0 ≤ B₄ ∧ 0 ≤ B₃ ∧ 0 ≤ B₂ ∧ 0 ≤ C₀ ∧
      ∀ m n : ℕ, 1 ≤ m → (n : ℝ) ≤ α * (m : ℝ) →
        (R.eval r * ((n : ℝ) - r * (m : ℝ)) ^ 2 + S₁.eval r * ((n : ℝ) - r * (m : ℝ))
          + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r)
            * (m : ℝ) ^ (f.totalDegree - 2)
          + (R.derivative.eval r * ((n : ℝ) - r * (m : ℝ)) ^ 3
              + S₁.derivative.eval r * ((n : ℝ) - r * (m : ℝ)) ^ 2
              + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).derivative.eval r
                * ((n : ℝ) - r * (m : ℝ))
              + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 3) f)).eval r)
            * (m : ℝ) ^ (f.totalDegree - 3)
          - (B₅ * |(n : ℝ) - r * (m : ℝ)| ^ 4 + B₄ * |(n : ℝ) - r * (m : ℝ)| ^ 3
              + B₃ * ((n : ℝ) - r * (m : ℝ)) ^ 2 + B₂ * |(n : ℝ) - r * (m : ℝ)| + C₀)
            * (m : ℝ) ^ (f.totalDegree - 4)
        ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
  set d := f.totalDegree
  set P : ℕ → Polynomial ℝ := fun i => sliceOne (MvPolynomial.homogeneousComponent i f)
  set c₂ : ℝ := R.eval r
  set b₁ : ℝ := S₁.eval r
  set b₂ : ℝ := (P (d - 2)).eval r
  set b₃ : ℝ := (P (d - 3)).eval r
  set c₄ : ℝ := R.derivative.eval r
  set b₆ : ℝ := S₁.derivative.eval r
  set b₇ : ℝ := (P (d - 2)).derivative.eval r
  have hBex : ∀ i, ∃ Bi : ℝ, 0 ≤ Bi ∧ ∀ s ∈ Set.Icc (0 : ℝ) α, |(P i).eval s| ≤ Bi := by
    intro i
    obtain ⟨Bi, hBi⟩ := isCompact_Icc.exists_bound_of_continuousOn (P i).continuous.continuousOn
    refine ⟨max Bi 0, le_max_right _ _, fun s hs => ?_⟩
    have h1 := hBi s hs
    have h2 : |(P i).eval s| ≤ Bi := by simpa [Real.norm_eq_abs] using h1
    exact le_trans h2 (le_max_left _ _)
  choose B hB0 hB using hBex
  obtain ⟨S₄, hS₄⟩ : ∃ S₄ : Polynomial ℝ, R = (Polynomial.X - Polynomial.C r) * S₄ + Polynomial.C c₂ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ R - Polynomial.C c₂ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [c₂])
    obtain ⟨S₄, hS₄⟩ := h1
    exact ⟨S₄, by linear_combination hS₄⟩
  obtain ⟨S₅, hS₅⟩ : ∃ S₅ : Polynomial ℝ, S₄ = (Polynomial.X - Polynomial.C r) * S₅ + Polynomial.C (S₄.eval r) := by
    have h1 : Polynomial.X - Polynomial.C r ∣ S₄ - Polynomial.C (S₄.eval r) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp)
    obtain ⟨S₅, hS₅⟩ := h1
    exact ⟨S₅, by linear_combination hS₅⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂ : Polynomial ℝ, S₁ = (Polynomial.X - Polynomial.C r) * S₂ + Polynomial.C b₁ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ S₁ - Polynomial.C b₁ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [b₁])
    obtain ⟨S₂, hS₂⟩ := h1
    exact ⟨S₂, by linear_combination hS₂⟩
  obtain ⟨S₆, hS₆⟩ : ∃ S₆ : Polynomial ℝ, S₂ = (Polynomial.X - Polynomial.C r) * S₆ + Polynomial.C (S₂.eval r) := by
    have h1 : Polynomial.X - Polynomial.C r ∣ S₂ - Polynomial.C (S₂.eval r) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp)
    obtain ⟨S₆, hS₆⟩ := h1
    exact ⟨S₆, by linear_combination hS₆⟩
  obtain ⟨S₃, hS₃⟩ : ∃ S₃ : Polynomial ℝ, P (d - 2) = (Polynomial.X - Polynomial.C r) * S₃ + Polynomial.C b₂ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ P (d - 2) - Polynomial.C b₂ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [b₂])
    obtain ⟨S₃, hS₃⟩ := h1
    exact ⟨S₃, by linear_combination hS₃⟩
  obtain ⟨S₇, hS₇⟩ : ∃ S₇ : Polynomial ℝ, S₃ = (Polynomial.X - Polynomial.C r) * S₇ + Polynomial.C (S₃.eval r) := by
    have h1 : Polynomial.X - Polynomial.C r ∣ S₃ - Polynomial.C (S₃.eval r) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp)
    obtain ⟨S₇, hS₇⟩ := h1
    exact ⟨S₇, by linear_combination hS₇⟩
  obtain ⟨S₈, hS₈⟩ : ∃ S₈ : Polynomial ℝ, P (d - 3) = (Polynomial.X - Polynomial.C r) * S₈ + Polynomial.C b₃ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ P (d - 3) - Polynomial.C b₃ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [b₃])
    obtain ⟨S₈, hS₈⟩ := h1
    exact ⟨S₈, by linear_combination hS₈⟩
  have hc₄ : S₄.eval r = c₄ := by
    have h1 : R.derivative = S₄ + (Polynomial.X - Polynomial.C r) * S₄.derivative := by
      conv_lhs => rw [hS₄]
      simp [Polynomial.derivative_mul]
    simp only [c₄]
    rw [h1]
    simp
  have hb₆ : S₂.eval r = b₆ := by
    have h1 : S₁.derivative = S₂ + (Polynomial.X - Polynomial.C r) * S₂.derivative := by
      conv_lhs => rw [hS₂]
      simp [Polynomial.derivative_mul]
    simp only [b₆]
    rw [h1]
    simp
  have hb₇ : S₃.eval r = b₇ := by
    have h1 : (P (d - 2)).derivative = S₃ + (Polynomial.X - Polynomial.C r) * S₃.derivative := by
      conv_lhs => rw [hS₃]
      simp [Polynomial.derivative_mul]
    simp only [b₇]
    rw [h1]
    simp
  obtain ⟨B₅, hB₅0, hB₅⟩ := exists_bound_Icc S₅ α
  obtain ⟨B₄, hB₄0, hB₄⟩ := exists_bound_Icc S₆ α
  obtain ⟨B₃, hB₃0, hB₃⟩ := exists_bound_Icc S₇ α
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_bound_Icc S₈ α
  set C₀ : ℝ := ∑ i ∈ Finset.range (d - 3), B i
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg (fun i _ => hB0 i)
  refine ⟨B₅, B₄, B₃, B₂, C₀, hB₅0, hB₄0, hB₃0, hB₂0, hC₀, fun m n hm1 hmn => ?_⟩
  have hmp : (0 : ℝ) < (m : ℝ) := by positivity
  set s : ℝ := (n : ℝ) / (m : ℝ)
  have hs0 : 0 ≤ s := by positivity
  have hsα : s ≤ α := by simp only [s]; rw [div_le_iff₀ hmp]; linarith
  set u : ℝ := (n : ℝ) - r * (m : ℝ)
  set t : ℝ := s - r
  have ht_eq : t = u / (m : ℝ) := by simp only [t, s, u]; field_simp
  have hpm3 : (m : ℝ) ^ (d - 3) = (m : ℝ) ^ (d - 4) * (m : ℝ) := by
    have : d - 3 = (d - 4) + 1 := by omega
    conv_lhs => rw [this]
    exact pow_succ _ _
  have hpm2 : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 3) * (m : ℝ) := by
    have : d - 2 = (d - 3) + 1 := by omega
    conv_lhs => rw [this]
    exact pow_succ _ _
  have hsplit : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f
      = (m : ℝ) ^ d * (P d).eval s + (m : ℝ) ^ (d - 1) * (P (d - 1)).eval s
        + (m : ℝ) ^ (d - 2) * (P (d - 2)).eval s + (m : ℝ) ^ (d - 3) * (P (d - 3)).eval s
        + ∑ i ∈ Finset.range (d - 3), (m : ℝ) ^ i * (P i).eval s := by
    rw [eval_eq_sum_pow_mul_slice f m n (by omega)]
    have h1 : d + 1 = (d - 3) + 1 + 1 + 1 + 1 := by omega
    have h2 : (d - 3) + 1 = d - 2 := by omega
    have h3 : (d - 3) + 1 + 1 = d - 1 := by omega
    have h4 : (d - 3) + 1 + 1 + 1 = d := by omega
    conv_lhs => rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    simp only [h2, h3, h4, s, P]
    ring
  have hQterm : (m : ℝ) ^ d * (P d).eval s
      ≥ u ^ 2 * (m : ℝ) ^ (d - 2) * c₂ + u ^ 3 * (m : ℝ) ^ (d - 3) * c₄
        - B₅ * |u| ^ 4 * (m : ℝ) ^ (d - 4) := by
    have hQ' : P d = (Polynomial.X - Polynomial.C r) ^ 2 * R := hQ
    have h1 : (P d).eval s = t ^ 2 * R.eval s := by rw [hQ']; simp [t]
    have h2 : R.eval s = t ^ 2 * S₅.eval s + t * S₄.eval r + c₂ := by
      have h2a : S₄.eval s = t * S₅.eval s + S₄.eval r := by
        conv_lhs => rw [hS₅]
        simp [t]
      conv_lhs => rw [hS₄]
      have h2b : ((Polynomial.X - Polynomial.C r) * S₄ + Polynomial.C c₂).eval s
          = (s - r) * S₄.eval s + c₂ := by simp
      rw [h2b, h2a]
      simp only [t, c₂]
      ring
    rw [h1, h2]
    have h3a : (m : ℝ) ^ d * t ^ 4 * S₅.eval s = u ^ 4 * (m : ℝ) ^ (d - 4) * S₅.eval s := by
      have h1' : (m : ℝ) ^ d = (m : ℝ) ^ (d - 4) * (m : ℝ) ^ 4 := by
        have : d = (d - 4) + 4 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 4 ≠ 0 := by positivity
      field_simp
    have h3b : (m : ℝ) ^ d * t ^ 3 * S₄.eval r = u ^ 3 * (m : ℝ) ^ (d - 3) * S₄.eval r := by
      have h1' : (m : ℝ) ^ d = (m : ℝ) ^ (d - 3) * (m : ℝ) ^ 3 := by
        have : d = (d - 3) + 3 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 3 ≠ 0 := by positivity
      field_simp
    have h3c : (m : ℝ) ^ d * t ^ 2 * c₂ = u ^ 2 * (m : ℝ) ^ (d - 2) * c₂ := by
      have h1' : (m : ℝ) ^ d = (m : ℝ) ^ (d - 2) * (m : ℝ) ^ 2 := by
        have : d = (d - 2) + 2 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    have h3 : (m : ℝ) ^ d * (t ^ 2 * (t ^ 2 * S₅.eval s + t * S₄.eval r + c₂))
        = u ^ 4 * (m : ℝ) ^ (d - 4) * S₅.eval s + u ^ 3 * (m : ℝ) ^ (d - 3) * S₄.eval r
          + u ^ 2 * (m : ℝ) ^ (d - 2) * c₂ := by
      calc (m : ℝ) ^ d * (t ^ 2 * (t ^ 2 * S₅.eval s + t * S₄.eval r + c₂))
          = (m : ℝ) ^ d * t ^ 4 * S₅.eval s + (m : ℝ) ^ d * t ^ 3 * S₄.eval r
            + (m : ℝ) ^ d * t ^ 2 * c₂ := by ring
        _ = u ^ 4 * (m : ℝ) ^ (d - 4) * S₅.eval s + u ^ 3 * (m : ℝ) ^ (d - 3) * S₄.eval r
            + u ^ 2 * (m : ℝ) ^ (d - 2) * c₂ := by rw [h3a, h3b, h3c]
    rw [h3, hc₄]
    have h4 : u ^ 4 * (m : ℝ) ^ (d - 4) * S₅.eval s ≥ -B₅ * |u| ^ 4 * (m : ℝ) ^ (d - 4) := by
      have h4a : |S₅.eval s| ≤ B₅ := hB₅ s ⟨hs0, hsα⟩
      have h4b : |u ^ 4 * (m : ℝ) ^ (d - 4) * S₅.eval s|
          = |u| ^ 4 * (m : ℝ) ^ (d - 4) * |S₅.eval s| := by
        have h4c : |(m : ℝ) ^ (d - 4)| = (m : ℝ) ^ (d - 4) := abs_of_nonneg (by positivity)
        rw [abs_mul, abs_mul, abs_pow, h4c]
      have h4d : |u ^ 4 * (m : ℝ) ^ (d - 4) * S₅.eval s| ≤ B₅ * |u| ^ 4 * (m : ℝ) ^ (d - 4) := by
        rw [h4b]
        have h4e : 0 ≤ |u| ^ 4 * (m : ℝ) ^ (d - 4) := by positivity
        have h4f := mul_le_mul_of_nonneg_left h4a h4e
        linarith
      have h4g := (abs_le.mp h4d).1
      linarith
    linarith
  have hP1term : (m : ℝ) ^ (d - 1) * (P (d - 1)).eval s
      ≥ u * (m : ℝ) ^ (d - 2) * b₁ + u ^ 2 * (m : ℝ) ^ (d - 3) * b₆
        - B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 4) := by
    have hP1' : P (d - 1) = (Polynomial.X - Polynomial.C r) * S₁ := hP1
    have h1 : (P (d - 1)).eval s = t * S₁.eval s := by rw [hP1']; simp [t]
    have h2 : S₁.eval s = t ^ 2 * S₆.eval s + t * S₂.eval r + b₁ := by
      have h2a : S₂.eval s = t * S₆.eval s + S₂.eval r := by
        conv_lhs => rw [hS₆]
        simp [t]
      conv_lhs => rw [hS₂]
      have h2b : ((Polynomial.X - Polynomial.C r) * S₂ + Polynomial.C b₁).eval s
          = (s - r) * S₂.eval s + b₁ := by simp
      rw [h2b, h2a]
      simp only [t, b₁]
      ring
    rw [h1, h2]
    have h3a : (m : ℝ) ^ (d - 1) * t ^ 3 * S₆.eval s = u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval s := by
      have h1' : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 4) * (m : ℝ) ^ 3 := by
        have : d - 1 = (d - 4) + 3 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 3 ≠ 0 := by positivity
      field_simp
    have h3b : (m : ℝ) ^ (d - 1) * t ^ 2 * S₂.eval r = u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval r := by
      have h1' : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 3) * (m : ℝ) ^ 2 := by
        have : d - 1 = (d - 3) + 2 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    have h3c : (m : ℝ) ^ (d - 1) * t * b₁ = u * (m : ℝ) ^ (d - 2) * b₁ := by
      have h1' : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 2) * (m : ℝ) := by
        have : d - 1 = (d - 2) + 1 := by omega
        conv_lhs => rw [this]
        exact pow_succ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ≠ 0 := ne_of_gt hmp
      field_simp
    have h3 : (m : ℝ) ^ (d - 1) * (t * (t ^ 2 * S₆.eval s + t * S₂.eval r + b₁))
        = u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval s + u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval r
          + u * (m : ℝ) ^ (d - 2) * b₁ := by
      calc (m : ℝ) ^ (d - 1) * (t * (t ^ 2 * S₆.eval s + t * S₂.eval r + b₁))
          = (m : ℝ) ^ (d - 1) * t ^ 3 * S₆.eval s + (m : ℝ) ^ (d - 1) * t ^ 2 * S₂.eval r
            + (m : ℝ) ^ (d - 1) * t * b₁ := by ring
        _ = u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval s + u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval r
            + u * (m : ℝ) ^ (d - 2) * b₁ := by rw [h3a, h3b, h3c]
    rw [h3, hb₆]
    have h4 : u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval s ≥ -B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 4) := by
      have h4a : |S₆.eval s| ≤ B₄ := hB₄ s ⟨hs0, hsα⟩
      have h4b : |u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval s|
          = |u| ^ 3 * (m : ℝ) ^ (d - 4) * |S₆.eval s| := by
        have h4c : |(m : ℝ) ^ (d - 4)| = (m : ℝ) ^ (d - 4) := abs_of_nonneg (by positivity)
        rw [abs_mul, abs_mul, abs_pow, h4c]
      have h4d : |u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval s| ≤ B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 4) := by
        rw [h4b]
        have h4e : 0 ≤ |u| ^ 3 * (m : ℝ) ^ (d - 4) := by positivity
        have h4f := mul_le_mul_of_nonneg_left h4a h4e
        linarith
      have h4g := (abs_le.mp h4d).1
      linarith
    linarith
  have hP2term : (m : ℝ) ^ (d - 2) * (P (d - 2)).eval s
      ≥ (m : ℝ) ^ (d - 2) * b₂ + u * (m : ℝ) ^ (d - 3) * b₇
        - B₃ * u ^ 2 * (m : ℝ) ^ (d - 4) := by
    have h1 : (P (d - 2)).eval s = t ^ 2 * S₇.eval s + t * S₃.eval r + b₂ := by
      have h1a : S₃.eval s = t * S₇.eval s + S₃.eval r := by
        conv_lhs => rw [hS₇]
        simp [t]
      conv_lhs => rw [hS₃]
      have h1b : ((Polynomial.X - Polynomial.C r) * S₃ + Polynomial.C b₂).eval s
          = (s - r) * S₃.eval s + b₂ := by simp
      rw [h1b, h1a]
      simp only [t, b₂]
      ring
    rw [h1]
    have h2a : (m : ℝ) ^ (d - 2) * t ^ 2 * S₇.eval s = u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval s := by
      have h1' : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 4) * (m : ℝ) ^ 2 := by
        have : d - 2 = (d - 4) + 2 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    have h2b : (m : ℝ) ^ (d - 2) * t * S₃.eval r = u * (m : ℝ) ^ (d - 3) * S₃.eval r := by
      rw [hpm2, ht_eq]
      have h2' : (m : ℝ) ≠ 0 := ne_of_gt hmp
      field_simp
    have h2 : (m : ℝ) ^ (d - 2) * (t ^ 2 * S₇.eval s + t * S₃.eval r + b₂)
        = u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval s + u * (m : ℝ) ^ (d - 3) * S₃.eval r
          + (m : ℝ) ^ (d - 2) * b₂ := by
      calc (m : ℝ) ^ (d - 2) * (t ^ 2 * S₇.eval s + t * S₃.eval r + b₂)
          = (m : ℝ) ^ (d - 2) * t ^ 2 * S₇.eval s + (m : ℝ) ^ (d - 2) * t * S₃.eval r
            + (m : ℝ) ^ (d - 2) * b₂ := by ring
        _ = u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval s + u * (m : ℝ) ^ (d - 3) * S₃.eval r
            + (m : ℝ) ^ (d - 2) * b₂ := by rw [h2a, h2b]
    rw [h2, hb₇]
    have h3 : u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval s ≥ -B₃ * u ^ 2 * (m : ℝ) ^ (d - 4) := by
      have h3a : |S₇.eval s| ≤ B₃ := hB₃ s ⟨hs0, hsα⟩
      have h3b : |u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval s|
          = u ^ 2 * (m : ℝ) ^ (d - 4) * |S₇.eval s| := by
        have h3c : |(m : ℝ) ^ (d - 4)| = (m : ℝ) ^ (d - 4) := abs_of_nonneg (by positivity)
        have h3d : |u ^ 2| = u ^ 2 := by rw [abs_pow, sq_abs]
        rw [abs_mul, abs_mul, h3d, h3c]
      have h3e : |u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval s| ≤ B₃ * u ^ 2 * (m : ℝ) ^ (d - 4) := by
        rw [h3b]
        have h3f : 0 ≤ u ^ 2 * (m : ℝ) ^ (d - 4) := by positivity
        have h3g := mul_le_mul_of_nonneg_left h3a h3f
        linarith
      have h3h := (abs_le.mp h3e).1
      linarith
    linarith
  have hP3term : (m : ℝ) ^ (d - 3) * (P (d - 3)).eval s
      ≥ (m : ℝ) ^ (d - 3) * b₃ - B₂ * |u| * (m : ℝ) ^ (d - 4) := by
    have h1 : (P (d - 3)).eval s = t * S₈.eval s + b₃ := by
      conv_lhs => rw [hS₈]
      simp [t, b₃]
    rw [h1]
    have h2 : (m : ℝ) ^ (d - 3) * (t * S₈.eval s + b₃)
        = u * (m : ℝ) ^ (d - 4) * S₈.eval s + (m : ℝ) ^ (d - 3) * b₃ := by
      rw [hpm3, ht_eq]
      have h2b : (m : ℝ) ≠ 0 := ne_of_gt hmp
      field_simp
    rw [h2]
    have h3 : u * (m : ℝ) ^ (d - 4) * S₈.eval s ≥ -B₂ * |u| * (m : ℝ) ^ (d - 4) := by
      have h3a : |S₈.eval s| ≤ B₂ := hB₂ s ⟨hs0, hsα⟩
      have h3b : |u * (m : ℝ) ^ (d - 4) * S₈.eval s| = |u| * (m : ℝ) ^ (d - 4) * |S₈.eval s| := by
        have h3c : |(m : ℝ) ^ (d - 4)| = (m : ℝ) ^ (d - 4) := abs_of_nonneg (by positivity)
        rw [abs_mul, abs_mul, h3c]
      have h3d : |u * (m : ℝ) ^ (d - 4) * S₈.eval s| ≤ B₂ * |u| * (m : ℝ) ^ (d - 4) := by
        rw [h3b]
        have h3e : 0 ≤ |u| * (m : ℝ) ^ (d - 4) := by positivity
        have h3f := mul_le_mul_of_nonneg_left h3a h3e
        linarith
      have h3g := (abs_le.mp h3d).1
      linarith
    linarith
  have hlow : -(C₀ * (m : ℝ) ^ (d - 4))
      ≤ ∑ i ∈ Finset.range (d - 3), (m : ℝ) ^ i * (P i).eval s := by
    have h1 : |∑ i ∈ Finset.range (d - 3), (m : ℝ) ^ i * (P i).eval s|
        ≤ ∑ i ∈ Finset.range (d - 3), |(m : ℝ) ^ i * (P i).eval s| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i ∈ Finset.range (d - 3), |(m : ℝ) ^ i * (P i).eval s| ≤ C₀ * (m : ℝ) ^ (d - 4) := by
      simp only [C₀]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ d - 4 := by have := Finset.mem_range.mp hi; omega
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have h3 : |(P i).eval s| ≤ B i := hB i s ⟨hs0, hsα⟩
      have h4 : (m : ℝ) ^ i ≤ (m : ℝ) ^ (d - 4) :=
        pow_le_pow_right₀ (by exact_mod_cast hm1) hi'
      calc (m : ℝ) ^ i * |(P i).eval s| ≤ (m : ℝ) ^ i * B i :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ (m : ℝ) ^ (d - 4) * B i := mul_le_mul_of_nonneg_right h4 (hB0 i)
        _ = B i * (m : ℝ) ^ (d - 4) := by ring
    have h3 := (abs_le.mp (le_trans h1 h2)).1
    linarith
  have hcomb1 : (R.eval r * u ^ 2 + S₁.eval r * u + (P (d - 2)).eval r) * (m : ℝ) ^ (d - 2)
      = u ^ 2 * (m : ℝ) ^ (d - 2) * c₂ + u * (m : ℝ) ^ (d - 2) * b₁ + (m : ℝ) ^ (d - 2) * b₂ := by
    simp only [c₂, b₁, b₂]
    ring
  have hcomb2 : (R.derivative.eval r * u ^ 3 + S₁.derivative.eval r * u ^ 2
      + (P (d - 2)).derivative.eval r * u + (P (d - 3)).eval r) * (m : ℝ) ^ (d - 3)
      = u ^ 3 * (m : ℝ) ^ (d - 3) * c₄ + u ^ 2 * (m : ℝ) ^ (d - 3) * b₆
        + u * (m : ℝ) ^ (d - 3) * b₇ + (m : ℝ) ^ (d - 3) * b₃ := by
    simp only [c₄, b₆, b₇, b₃]
    ring
  have hcomb3 : (B₅ * |u| ^ 4 + B₄ * |u| ^ 3 + B₃ * u ^ 2 + B₂ * |u| + C₀) * (m : ℝ) ^ (d - 4)
      = B₅ * |u| ^ 4 * (m : ℝ) ^ (d - 4) + B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 4)
        + B₃ * u ^ 2 * (m : ℝ) ^ (d - 4) + B₂ * |u| * (m : ℝ) ^ (d - 4) + C₀ * (m : ℝ) ^ (d - 4) := by
    ring
  linarith [hsplit, hQterm, hP1term, hP2term, hP3term, hlow, hcomb1, hcomb2, hcomb3]

theorem strip_card_le_d3_const {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 5 ≤ f.totalDegree)
    {r : ℝ} (hr0 : 0 ≤ r) {R S₁ : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hφ : ∀ u : ℝ, |u| ≤ η → 0 ≤ R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r)
    (hψ : ∀ u : ℝ, |u| ≤ η → ε ≤ R.derivative.eval r * u ^ 3 + S₁.derivative.eval r * u ^ 2
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).derivative.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 3) f)).eval r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < η)).card : ℝ) ≤ K * (N : ℝ) ^ (1 / 2 : ℝ) := by
  set d := f.totalDegree
  obtain ⟨B₅, B₄, B₃, B₂, C₀, hB₅0, hB₄0, hB₃0, hB₂0, hC₀0, hraw⟩ :=
    strip_raw_d3_gen f hQ hP1 (by omega) α
  set E₀ : ℝ := B₅ * η ^ 4 + B₄ * η ^ 3 + B₃ * η ^ 2 + B₂ * η + C₀
  have hE₀ : 0 ≤ E₀ := by positivity
  set M₀ : ℕ := Nat.ceil (2 * E₀ / ε) + 1
  have hM₀1 : 1 ≤ M₀ := by simp only [M₀]; omega
  set C₁ : ℝ := (M₀ : ℝ) + (1 + 2 / ε) ^ (1 / 2 : ℝ)
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨(2 * η + 3) * (C₁ + 1), by positivity, fun N hN => ?_⟩
  set M : ℕ := M₀ + Nat.floor ((2 * (N : ℝ) / ε) ^ (1 / ((d - 3 : ℕ) : ℝ)))
  have hmem : ∀ z ∈ (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η), z.1 ≤ M := by
    intro z hz
    obtain ⟨hzL, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzL
    obtain ⟨hzSec, hzf⟩ := sectorInv_spec f hbij k
    have hkN : (k : ℝ) ≤ (N : ℝ) := by
      have : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact_mod_cast this
    set m : ℕ := (sectorInv f hbij k).1
    set n : ℕ := (sectorInv f hbij k).2
    have hmn : (n : ℝ) ≤ α * (m : ℝ) := hzSec
    have hstrip : |(n : ℝ) - r * (m : ℝ)| < η := hzS
    have hfN : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f ≤ (N : ℝ) := by rw [hzf]; exact hkN
    by_cases hM₀m : M₀ ≤ m
    · have hm1 : 1 ≤ m := le_trans hM₀1 hM₀m
      have hrawm := hraw m n hm1 hmn
      set u : ℝ := (n : ℝ) - r * (m : ℝ)
      have huη : |u| ≤ η := le_of_lt hstrip
      have hE : B₅ * |u| ^ 4 + B₄ * |u| ^ 3 + B₃ * u ^ 2 + B₂ * |u| + C₀ ≤ E₀ := by
        have h1 : |u| ^ 4 ≤ η ^ 4 := pow_le_pow_left₀ (abs_nonneg u) huη 4
        have h2 : |u| ^ 3 ≤ η ^ 3 := pow_le_pow_left₀ (abs_nonneg u) huη 3
        have h3 : u ^ 2 ≤ η ^ 2 := by
          have h3a : |u| ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (abs_nonneg u) huη 2
          rw [sq_abs] at h3a
          exact h3a
        have h4 : B₅ * |u| ^ 4 ≤ B₅ * η ^ 4 := mul_le_mul_of_nonneg_left h1 hB₅0
        have h5 : B₄ * |u| ^ 3 ≤ B₄ * η ^ 3 := mul_le_mul_of_nonneg_left h2 hB₄0
        have h6 : B₃ * u ^ 2 ≤ B₃ * η ^ 2 := mul_le_mul_of_nonneg_left h3 hB₃0
        have h7 : B₂ * |u| ≤ B₂ * η := mul_le_mul_of_nonneg_left huη hB₂0
        simp only [E₀]
        linarith
      have hmbig : 2 * E₀ / ε < (m : ℝ) := by
        have h1 : 2 * E₀ / ε ≤ (Nat.ceil (2 * E₀ / ε) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (2 * E₀ / ε) : ℝ) + 1 = (M₀ : ℝ) := by
          simp only [M₀]; push_cast; ring
        have h3 : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM₀m
        linarith
      have h2E : 2 * E₀ < ε * (m : ℝ) := by
        have h1 := mul_lt_mul_of_pos_right hmbig hε
        have h2 : 2 * E₀ / ε * ε = 2 * E₀ := div_mul_cancel₀ (2 * E₀) (ne_of_gt hε)
        linarith
      have hlow : (ε / 2) * (m : ℝ) ^ (d - 3) ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
        have h1 : 0 ≤ (R.eval r * u ^ 2 + S₁.eval r * u
            + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).eval r)
            * (m : ℝ) ^ (d - 2) :=
          mul_nonneg (hφ u huη) (by positivity)
        have h2 : ε * (m : ℝ) ^ (d - 3)
            ≤ (R.derivative.eval r * u ^ 3 + S₁.derivative.eval r * u ^ 2
                + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).derivative.eval r * u
                + (sliceOne (MvPolynomial.homogeneousComponent (d - 3) f)).eval r)
              * (m : ℝ) ^ (d - 3) :=
          mul_le_mul_of_nonneg_right (hψ u huη) (by positivity)
        have h3 : (B₅ * |u| ^ 4 + B₄ * |u| ^ 3 + B₃ * u ^ 2 + B₂ * |u| + C₀) * (m : ℝ) ^ (d - 4)
            ≤ E₀ * (m : ℝ) ^ (d - 4) :=
          mul_le_mul_of_nonneg_right hE (by positivity)
        have h4 : (ε / 2) * (m : ℝ) ^ (d - 3) = (m : ℝ) ^ (d - 4) * ((ε / 2) * (m : ℝ)) := by
          have h5 : (m : ℝ) ^ (d - 3) = (m : ℝ) ^ (d - 4) * (m : ℝ) := by
            have h6 : d - 3 = (d - 4) + 1 := by omega
            conv_lhs => rw [h6]
            exact pow_succ _ _
          rw [h5]; ring
        have h5 : ε * (m : ℝ) ^ (d - 3) - E₀ * (m : ℝ) ^ (d - 4)
            = (m : ℝ) ^ (d - 4) * (ε * (m : ℝ) - E₀) := by
          have h6 : (m : ℝ) ^ (d - 3) = (m : ℝ) ^ (d - 4) * (m : ℝ) := by
            have h7 : d - 3 = (d - 4) + 1 := by omega
            conv_lhs => rw [h7]
            exact pow_succ _ _
          rw [h6]; ring
        have h6 : (m : ℝ) ^ (d - 4) * ((ε / 2) * (m : ℝ))
            ≤ (m : ℝ) ^ (d - 4) * (ε * (m : ℝ) - E₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have h1 : (ε / 2) * (m : ℝ) ^ (d - 3) ≤ (N : ℝ) := le_trans hlow hfN
      have h2 : (m : ℝ) ^ (d - 3) ≤ 2 * (N : ℝ) / ε := by
        rw [le_div_iff₀ hε]; linarith
      have h3 : (m : ℝ) ≤ (2 * (N : ℝ) / ε) ^ (1 / ((d - 3 : ℕ) : ℝ)) := by
        have h3a : ((m : ℝ) ^ (d - 3)) ^ (1 / ((d - 3 : ℕ) : ℝ))
            ≤ (2 * (N : ℝ) / ε) ^ (1 / ((d - 3 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
        have h3b : ((m : ℝ) ^ (d - 3)) ^ (1 / ((d - 3 : ℕ) : ℝ)) = (m : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have h3c : ((d - 3 : ℕ) : ℝ) * (1 / ((d - 3 : ℕ) : ℝ)) = 1 := by
            have h3d : ((d - 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 3 ≠ 0)
            field_simp
          rw [h3c, Real.rpow_one]
        linarith
      have h4 : m ≤ Nat.floor ((2 * (N : ℝ) / ε) ^ (1 / ((d - 3 : ℕ) : ℝ))) := Nat.le_floor h3
      simp only [M]; omega
    · simp only [M]; omega
  have hsub : (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η) ⊆
      (Finset.Icc 0 M).biUnion (fun m =>
        ({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - η)) (Nat.ceil (r * (m : ℝ) + η))) := by
    intro z hz
    have hmM := hmem z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hmM⟩, ?_⟩
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    have hlo : Nat.floor (r * (z.1 : ℝ) - η) ≤ z.2 := by
      have h1 : r * (z.1 : ℝ) - η ≤ (z.2 : ℝ) := by linarith [(abs_le.mp (le_of_lt hz2)).1]
      have h2 : Nat.floor (r * (z.1 : ℝ) - η) ≤ Nat.floor (z.2 : ℝ) := Nat.floor_mono h1
      have h3 : Nat.floor (z.2 : ℝ) = z.2 := by simp
      omega
    have hhi : z.2 ≤ Nat.ceil (r * (z.1 : ℝ) + η) := by
      have h1 : (z.2 : ℝ) ≤ r * (z.1 : ℝ) + η := by linarith [(abs_le.mp (le_of_lt hz2)).2]
      have h2 : (z.2 : ℝ) ≤ (Nat.ceil (r * (z.1 : ℝ) + η) : ℝ) := le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    exact ⟨rfl, hlo, hhi⟩
  have hcard : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η)).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 0 M, (2 * η + 3) := by
    have h1a := Finset.card_biUnion_le (s := Finset.Icc 0 M)
      (t := fun m => ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - η)) (Nat.ceil (r * (m : ℝ) + η)))
    have h1b : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
        |(z.2 : ℝ) - r * (z.1 : ℝ)| < η)).card : ℝ)
        ≤ ((∑ m ∈ Finset.Icc 0 M, (({m} : Finset ℕ) ×ˢ Finset.Icc
            (Nat.floor (r * (m : ℝ) - η)) (Nat.ceil (r * (m : ℝ) + η))).card : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) h1a
    refine le_trans h1b ?_
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro m _
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact card_Icc_strip_le (mul_nonneg hr0 (Nat.cast_nonneg m)) (le_of_lt hη)
  have hsum : ∑ m ∈ Finset.Icc 0 M, (2 * η + 3) ≤ (2 * η + 3) * ((M : ℝ) + 1) := by
    have h1 : ∑ _m ∈ Finset.Icc 0 M, (2 * η + 3) = (Finset.Icc 0 M).card * (2 * η + 3) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (Finset.Icc 0 M).card = M + 1 := by rw [Nat.card_Icc]; omega
    rw [h1, h2]
    push_cast
    have h3 : (0 : ℝ) ≤ 2 * η + 3 := by positivity
    nlinarith
  have hMle : (M : ℝ) + 1 ≤ (C₁ + 1) * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (M : ℝ) ≤ (M₀ : ℝ) + (2 * (N : ℝ) / ε) ^ (1 / ((d - 3 : ℕ) : ℝ)) := by
      simp only [M]; push_cast
      have h2 : ((Nat.floor ((2 * (N : ℝ) / ε) ^ (1 / ((d - 3 : ℕ) : ℝ))) : ℕ) : ℝ)
          ≤ (2 * (N : ℝ) / ε) ^ (1 / ((d - 3 : ℕ) : ℝ)) := Nat.floor_le (by positivity)
      linarith
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNhalf : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have h2 : (2 * (N : ℝ) / ε) ^ (1 / ((d - 3 : ℕ) : ℝ))
        ≤ (1 + 2 / ε) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h2a : (2 * (N : ℝ) / ε) ^ (1 / ((d - 3 : ℕ) : ℝ))
          ≤ (max 1 (2 * (N : ℝ) / ε)) ^ (1 / ((d - 3 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by positivity)
      have h2b : (max 1 (2 * (N : ℝ) / ε)) ^ (1 / ((d - 3 : ℕ) : ℝ))
          ≤ (max 1 (2 * (N : ℝ) / ε)) ^ (1 / 2 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
        have h2b' : (1 : ℝ) / ((d - 3 : ℕ) : ℝ) ≤ 1 / 2 := by
          have h2b'' : (2 : ℝ) ≤ ((d - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d - 3)
          exact one_div_le_one_div_of_le (by norm_num) h2b''
        exact h2b'
      have h2c : max 1 (2 * (N : ℝ) / ε) ≤ (1 + 2 / ε) * (N : ℝ) := by
        have h2c' : 2 * (N : ℝ) / ε = (2 / ε) * (N : ℝ) := by ring
        rw [max_le_iff]
        constructor
        · have h2c'' : 0 ≤ 2 / ε := by positivity
          nlinarith
        · rw [h2c']
          have h2c'' : 0 ≤ (N : ℝ) := by positivity
          nlinarith
      have h2d : (max 1 (2 * (N : ℝ) / ε)) ^ (1 / 2 : ℝ)
          ≤ ((1 + 2 / ε) * (N : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h2c (by positivity)
      have h2e : ((1 + 2 / ε) * (N : ℝ)) ^ (1 / 2 : ℝ)
          = (1 + 2 / ε) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
        Real.mul_rpow (by positivity) (by positivity)
      linarith
    have h3 : (M₀ : ℝ) ≤ (M₀ : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg M₀) hNhalf
    simp only [C₁]
    linarith
  have hfin : (2 * η + 3) * ((M : ℝ) + 1) ≤ (2 * η + 3) * (C₁ + 1) * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hMle (by positivity : (0 : ℝ) ≤ 2 * η + 3)
    linarith
  linarith

set_option maxHeartbeats 2000000 in

theorem strip_card_le_d3_hole {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 5 ≤ f.totalDegree)
    {r u₀ : ℝ} (hr0 : 0 ≤ r) {R S₁ : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    {ε η ρ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hφ : ∀ u : ℝ, |u| ≤ η → 0 ≤ R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r)
    (hψ : ∀ u : ℝ, |u| ≤ η → |u - u₀| ≤ ρ → ε ≤ R.derivative.eval r * u ^ 3
      + S₁.derivative.eval r * u ^ 2
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).derivative.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 3) f)).eval r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < η ∧
          |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀| ≤ ρ)).card : ℝ) ≤ K * (N : ℝ) ^ (1 / 2 : ℝ) := by
  set d := f.totalDegree
  obtain ⟨B₅, B₄, B₃, B₂, C₀, hB₅0, hB₄0, hB₃0, hB₂0, hC₀0, hraw⟩ :=
    strip_raw_d3_gen f hQ hP1 (by omega) α
  set E₀ : ℝ := B₅ * η ^ 4 + B₄ * η ^ 3 + B₃ * η ^ 2 + B₂ * η + C₀
  have hE₀ : 0 ≤ E₀ := by positivity
  set M₀ : ℕ := Nat.ceil (2 * E₀ / ε) + 1
  have hM₀1 : 1 ≤ M₀ := by simp only [M₀]; omega
  set C₁ : ℝ := (M₀ : ℝ) + (1 + 2 / ε) ^ (1 / 2 : ℝ)
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨(2 * η + 3) * (C₁ + 1), by positivity, fun N hN => ?_⟩
  set M : ℕ := M₀ + Nat.floor ((2 * (N : ℝ) / ε) ^ (1 / ((d - 3 : ℕ) : ℝ)))
  have hmem : ∀ z ∈ (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η ∧
      |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀| ≤ ρ), z.1 ≤ M := by
    intro z hz
    obtain ⟨hzL, hzS, hzS'⟩ := Finset.mem_filter.mp hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzL
    obtain ⟨hzSec, hzf⟩ := sectorInv_spec f hbij k
    have hkN : (k : ℝ) ≤ (N : ℝ) := by
      have : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact_mod_cast this
    set m : ℕ := (sectorInv f hbij k).1
    set n : ℕ := (sectorInv f hbij k).2
    have hmn : (n : ℝ) ≤ α * (m : ℝ) := hzSec
    have hstrip : |(n : ℝ) - r * (m : ℝ)| < η := hzS
    have hfN : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f ≤ (N : ℝ) := by rw [hzf]; exact hkN
    by_cases hM₀m : M₀ ≤ m
    · have hm1 : 1 ≤ m := le_trans hM₀1 hM₀m
      have hrawm := hraw m n hm1 hmn
      set u : ℝ := (n : ℝ) - r * (m : ℝ)
      have huη : |u| ≤ η := le_of_lt hstrip
      have huρ : |u - u₀| ≤ ρ := hzS'
      have hE : B₅ * |u| ^ 4 + B₄ * |u| ^ 3 + B₃ * u ^ 2 + B₂ * |u| + C₀ ≤ E₀ := by
        have h1 : |u| ^ 4 ≤ η ^ 4 := pow_le_pow_left₀ (abs_nonneg u) huη 4
        have h2 : |u| ^ 3 ≤ η ^ 3 := pow_le_pow_left₀ (abs_nonneg u) huη 3
        have h3 : u ^ 2 ≤ η ^ 2 := by
          have h3a : |u| ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (abs_nonneg u) huη 2
          rw [sq_abs] at h3a
          exact h3a
        have h4 : B₅ * |u| ^ 4 ≤ B₅ * η ^ 4 := mul_le_mul_of_nonneg_left h1 hB₅0
        have h5 : B₄ * |u| ^ 3 ≤ B₄ * η ^ 3 := mul_le_mul_of_nonneg_left h2 hB₄0
        have h6 : B₃ * u ^ 2 ≤ B₃ * η ^ 2 := mul_le_mul_of_nonneg_left h3 hB₃0
        have h7 : B₂ * |u| ≤ B₂ * η := mul_le_mul_of_nonneg_left huη hB₂0
        simp only [E₀]
        linarith
      have hmbig : 2 * E₀ / ε < (m : ℝ) := by
        have h1 : 2 * E₀ / ε ≤ (Nat.ceil (2 * E₀ / ε) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (2 * E₀ / ε) : ℝ) + 1 = (M₀ : ℝ) := by
          simp only [M₀]; push_cast; ring
        have h3 : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM₀m
        linarith
      have h2E : 2 * E₀ < ε * (m : ℝ) := by
        have h1 := mul_lt_mul_of_pos_right hmbig hε
        have h2 : 2 * E₀ / ε * ε = 2 * E₀ := div_mul_cancel₀ (2 * E₀) (ne_of_gt hε)
        linarith
      have hlow : (ε / 2) * (m : ℝ) ^ (d - 3) ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
        have h1 : 0 ≤ (R.eval r * u ^ 2 + S₁.eval r * u
            + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).eval r)
            * (m : ℝ) ^ (d - 2) :=
          mul_nonneg (hφ u huη) (by positivity)
        have h2 : ε * (m : ℝ) ^ (d - 3)
            ≤ (R.derivative.eval r * u ^ 3 + S₁.derivative.eval r * u ^ 2
                + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).derivative.eval r * u
                + (sliceOne (MvPolynomial.homogeneousComponent (d - 3) f)).eval r)
              * (m : ℝ) ^ (d - 3) :=
          mul_le_mul_of_nonneg_right (hψ u huη huρ) (by positivity)
        have h3 : (B₅ * |u| ^ 4 + B₄ * |u| ^ 3 + B₃ * u ^ 2 + B₂ * |u| + C₀) * (m : ℝ) ^ (d - 4)
            ≤ E₀ * (m : ℝ) ^ (d - 4) :=
          mul_le_mul_of_nonneg_right hE (by positivity)
        have h4 : (ε / 2) * (m : ℝ) ^ (d - 3) = (m : ℝ) ^ (d - 4) * ((ε / 2) * (m : ℝ)) := by
          have h5 : (m : ℝ) ^ (d - 3) = (m : ℝ) ^ (d - 4) * (m : ℝ) := by
            have h6 : d - 3 = (d - 4) + 1 := by omega
            conv_lhs => rw [h6]
            exact pow_succ _ _
          rw [h5]; ring
        have h5 : ε * (m : ℝ) ^ (d - 3) - E₀ * (m : ℝ) ^ (d - 4)
            = (m : ℝ) ^ (d - 4) * (ε * (m : ℝ) - E₀) := by
          have h6 : (m : ℝ) ^ (d - 3) = (m : ℝ) ^ (d - 4) * (m : ℝ) := by
            have h7 : d - 3 = (d - 4) + 1 := by omega
            conv_lhs => rw [h7]
            exact pow_succ _ _
          rw [h6]; ring
        have h6 : (m : ℝ) ^ (d - 4) * ((ε / 2) * (m : ℝ))
            ≤ (m : ℝ) ^ (d - 4) * (ε * (m : ℝ) - E₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have h1 : (ε / 2) * (m : ℝ) ^ (d - 3) ≤ (N : ℝ) := le_trans hlow hfN
      have h2 : (m : ℝ) ^ (d - 3) ≤ 2 * (N : ℝ) / ε := by
        rw [le_div_iff₀ hε]; linarith
      have h3 : (m : ℝ) ≤ (2 * (N : ℝ) / ε) ^ (1 / ((d - 3 : ℕ) : ℝ)) := by
        have h3a : ((m : ℝ) ^ (d - 3)) ^ (1 / ((d - 3 : ℕ) : ℝ))
            ≤ (2 * (N : ℝ) / ε) ^ (1 / ((d - 3 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
        have h3b : ((m : ℝ) ^ (d - 3)) ^ (1 / ((d - 3 : ℕ) : ℝ)) = (m : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have h3c : ((d - 3 : ℕ) : ℝ) * (1 / ((d - 3 : ℕ) : ℝ)) = 1 := by
            have h3d : ((d - 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 3 ≠ 0)
            field_simp
          rw [h3c, Real.rpow_one]
        linarith
      have h4 : m ≤ Nat.floor ((2 * (N : ℝ) / ε) ^ (1 / ((d - 3 : ℕ) : ℝ))) := Nat.le_floor h3
      simp only [M]; omega
    · simp only [M]; omega
  have hsub : (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η ∧
      |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀| ≤ ρ) ⊆
      (Finset.Icc 0 M).biUnion (fun m =>
        ({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - η)) (Nat.ceil (r * (m : ℝ) + η))) := by
    intro z hz
    have hmM := hmem z hz
    obtain ⟨hz1, hz2, _⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hmM⟩, ?_⟩
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    have hlo : Nat.floor (r * (z.1 : ℝ) - η) ≤ z.2 := by
      have h1 : r * (z.1 : ℝ) - η ≤ (z.2 : ℝ) := by linarith [(abs_le.mp (le_of_lt hz2)).1]
      have h2 : Nat.floor (r * (z.1 : ℝ) - η) ≤ Nat.floor (z.2 : ℝ) := Nat.floor_mono h1
      have h3 : Nat.floor (z.2 : ℝ) = z.2 := by simp
      omega
    have hhi : z.2 ≤ Nat.ceil (r * (z.1 : ℝ) + η) := by
      have h1 : (z.2 : ℝ) ≤ r * (z.1 : ℝ) + η := by linarith [(abs_le.mp (le_of_lt hz2)).2]
      have h2 : (z.2 : ℝ) ≤ (Nat.ceil (r * (z.1 : ℝ) + η) : ℝ) := le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    exact ⟨rfl, hlo, hhi⟩
  have hcard : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η ∧
      |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀| ≤ ρ)).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 0 M, (2 * η + 3) := by
    have h1a := Finset.card_biUnion_le (s := Finset.Icc 0 M)
      (t := fun m => ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - η)) (Nat.ceil (r * (m : ℝ) + η)))
    have h1b : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
        |(z.2 : ℝ) - r * (z.1 : ℝ)| < η ∧
        |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀| ≤ ρ)).card : ℝ)
        ≤ ((∑ m ∈ Finset.Icc 0 M, (({m} : Finset ℕ) ×ˢ Finset.Icc
            (Nat.floor (r * (m : ℝ) - η)) (Nat.ceil (r * (m : ℝ) + η))).card : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) h1a
    refine le_trans h1b ?_
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro m _
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact card_Icc_strip_le (mul_nonneg hr0 (Nat.cast_nonneg m)) (le_of_lt hη)
  have hsum : ∑ m ∈ Finset.Icc 0 M, (2 * η + 3) ≤ (2 * η + 3) * ((M : ℝ) + 1) := by
    have h1 : ∑ _m ∈ Finset.Icc 0 M, (2 * η + 3) = (Finset.Icc 0 M).card * (2 * η + 3) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (Finset.Icc 0 M).card = M + 1 := by rw [Nat.card_Icc]; omega
    rw [h1, h2]
    push_cast
    have h3 : (0 : ℝ) ≤ 2 * η + 3 := by positivity
    nlinarith
  have hMle : (M : ℝ) + 1 ≤ (C₁ + 1) * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (M : ℝ) ≤ (M₀ : ℝ) + (2 * (N : ℝ) / ε) ^ (1 / ((d - 3 : ℕ) : ℝ)) := by
      simp only [M]; push_cast
      have h2 : ((Nat.floor ((2 * (N : ℝ) / ε) ^ (1 / ((d - 3 : ℕ) : ℝ))) : ℕ) : ℝ)
          ≤ (2 * (N : ℝ) / ε) ^ (1 / ((d - 3 : ℕ) : ℝ)) := Nat.floor_le (by positivity)
      linarith
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNhalf : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have h2 : (2 * (N : ℝ) / ε) ^ (1 / ((d - 3 : ℕ) : ℝ))
        ≤ (1 + 2 / ε) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h2a : (2 * (N : ℝ) / ε) ^ (1 / ((d - 3 : ℕ) : ℝ))
          ≤ (max 1 (2 * (N : ℝ) / ε)) ^ (1 / ((d - 3 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by positivity)
      have h2b : (max 1 (2 * (N : ℝ) / ε)) ^ (1 / ((d - 3 : ℕ) : ℝ))
          ≤ (max 1 (2 * (N : ℝ) / ε)) ^ (1 / 2 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
        have h2b' : (1 : ℝ) / ((d - 3 : ℕ) : ℝ) ≤ 1 / 2 := by
          have h2b'' : (2 : ℝ) ≤ ((d - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d - 3)
          exact one_div_le_one_div_of_le (by norm_num) h2b''
        exact h2b'
      have h2c : max 1 (2 * (N : ℝ) / ε) ≤ (1 + 2 / ε) * (N : ℝ) := by
        have h2c' : 2 * (N : ℝ) / ε = (2 / ε) * (N : ℝ) := by ring
        rw [max_le_iff]
        constructor
        · have h2c'' : 0 ≤ 2 / ε := by positivity
          nlinarith
        · rw [h2c']
          have h2c'' : 0 ≤ (N : ℝ) := by positivity
          nlinarith
      have h2d : (max 1 (2 * (N : ℝ) / ε)) ^ (1 / 2 : ℝ)
          ≤ ((1 + 2 / ε) * (N : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h2c (by positivity)
      have h2e : ((1 + 2 / ε) * (N : ℝ)) ^ (1 / 2 : ℝ)
          = (1 + 2 / ε) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
        Real.mul_rpow (by positivity) (by positivity)
      linarith
    have h3 : (M₀ : ℝ) ≤ (M₀ : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg M₀) hNhalf
    simp only [C₁]
    linarith
  have hfin : (2 * η + 3) * ((M : ℝ) + 1) ≤ (2 * η + 3) * (C₁ + 1) * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hMle (by positivity : (0 : ℝ) ≤ 2 * η + 3)
    linarith
  linarith

set_option maxHeartbeats 2000000 in

theorem strip_card_le_d2_far {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 5 ≤ f.totalDegree)
    {r : ℝ} (hr0 : 0 ≤ r) {R S₁ : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hφ : ∀ u : ℝ, η ≤ |u| → c * u ^ 2 ≤ R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r) :
    ∃ (δ K : ℝ), 0 < δ ∧ 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          η ≤ |(z.2 : ℝ) - r * (z.1 : ℝ)| ∧
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
        ≤ K * (N : ℝ) ^ (2 / 3 : ℝ) := by
  set d := f.totalDegree
  obtain ⟨B₄, B₂, B₃, C₀, hB₄0, hB₂0, hB₃0, hC₀0, hraw⟩ :=
    strip_raw_d2_gen f hQ hP1 (by omega) α
  set δ : ℝ := min 1 (c / (8 * (B₄ + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  set M₀ : ℕ := max (Nat.ceil (8 * B₂ / c) + 1)
    (max (Nat.ceil (8 * B₃ / (c * η)) + 1) (Nat.ceil (8 * C₀ / (c * η ^ 2)) + 1))
  have hM₀1 : 1 ≤ M₀ := by
    have : Nat.ceil (8 * B₂ / c) + 1 ≤ M₀ := le_max_left _ _
    omega
  set C₁ : ℝ := (M₀ : ℝ) + (1 + 2 / (c * η ^ 2)) ^ (1 / 3 : ℝ)
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨δ, (C₁ + 1) * (2 * δ * C₁ + 3), hδ, by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set M : ℕ := M₀ + Nat.floor ((2 * (N : ℝ) / (c * η ^ 2)) ^ (1 / ((d - 2 : ℕ) : ℝ)))
  have hM1 : 1 ≤ M := by simp only [M]; omega
  have hmem : ∀ z ∈ (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      η ≤ |(z.2 : ℝ) - r * (z.1 : ℝ)| ∧
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ)), z.1 ≤ M := by
    intro z hz
    obtain ⟨hzL, hzS, hzS'⟩ := Finset.mem_filter.mp hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzL
    obtain ⟨hzSec, hzf⟩ := sectorInv_spec f hbij k
    have hkN : (k : ℝ) ≤ (N : ℝ) := by
      have : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact_mod_cast this
    set m : ℕ := (sectorInv f hbij k).1
    set n : ℕ := (sectorInv f hbij k).2
    have hmn : (n : ℝ) ≤ α * (m : ℝ) := hzSec
    have hstrip : |(n : ℝ) - r * (m : ℝ)| < δ * (m : ℝ) := hzS'
    have hlo : η ≤ |(n : ℝ) - r * (m : ℝ)| := hzS
    have hfN : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f ≤ (N : ℝ) := by rw [hzf]; exact hkN
    by_cases hM₀m : M₀ ≤ m
    · have hm1 : 1 ≤ m := le_trans hM₀1 hM₀m
      have hrawm := hraw m n hm1 hmn
      set u : ℝ := (n : ℝ) - r * (m : ℝ)
      have hφu : c * u ^ 2 ≤ R.eval r * u ^ 2 + S₁.eval r * u
          + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).eval r := hφ u hlo
      have hmp : (0 : ℝ) < (m : ℝ) := by positivity
      have hpm : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 3) * (m : ℝ) := by
        have : d - 2 = (d - 3) + 1 := by omega
        conv_lhs => rw [this]
        exact pow_succ _ _
      have hE1 : B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 3) ≤ (c / 8) * u ^ 2 * (m : ℝ) ^ (d - 2) := by
        have h1 : |u| ≤ δ * (m : ℝ) := le_of_lt hstrip
        have h2 : |u| ^ 3 = |u| * u ^ 2 := by
          calc |u| ^ 3 = |u| * |u| ^ 2 := by ring
            _ = |u| * u ^ 2 := by rw [sq_abs]
        have h3 : B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 3) = B₄ * |u| * (u ^ 2 * (m : ℝ) ^ (d - 3)) := by
          rw [h2]; ring
        rw [h3]
        have h5 : B₄ * |u| * (u ^ 2 * (m : ℝ) ^ (d - 3))
            ≤ B₄ * (δ * (m : ℝ)) * (u ^ 2 * (m : ℝ) ^ (d - 3)) := by
          have h5a : B₄ * |u| ≤ B₄ * (δ * (m : ℝ)) := mul_le_mul_of_nonneg_left h1 hB₄0
          exact mul_le_mul_of_nonneg_right h5a (by positivity)
        have h6 : B₄ * (δ * (m : ℝ)) * (u ^ 2 * (m : ℝ) ^ (d - 3))
            = (B₄ * δ) * u ^ 2 * ((m : ℝ) ^ (d - 3) * (m : ℝ)) := by ring
        have h7 : B₄ * δ ≤ c / 8 := by
          have h7a : δ ≤ c / (8 * (B₄ + 1)) := min_le_right _ _
          have h7b : B₄ * δ ≤ B₄ * (c / (8 * (B₄ + 1))) :=
            mul_le_mul_of_nonneg_left h7a hB₄0
          have h7c : B₄ * (c / (8 * (B₄ + 1))) ≤ c / 8 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            have h7d : 0 ≤ c := le_of_lt hc
            nlinarith
          linarith
        have h8 : (B₄ * δ) * u ^ 2 * ((m : ℝ) ^ (d - 3) * (m : ℝ))
            ≤ (c / 8) * u ^ 2 * ((m : ℝ) ^ (d - 3) * (m : ℝ)) := by
          have h8a : (B₄ * δ) * u ^ 2 ≤ (c / 8) * u ^ 2 :=
            mul_le_mul_of_nonneg_right h7 (sq_nonneg u)
          exact mul_le_mul_of_nonneg_right h8a (by positivity)
        rw [hpm]
        linarith
      have hE2 : B₂ * u ^ 2 * (m : ℝ) ^ (d - 3) ≤ (c / 8) * u ^ 2 * (m : ℝ) ^ (d - 2) := by
        have h1 : 8 * B₂ / c ≤ (m : ℝ) := by
          have h1a : 8 * B₂ / c ≤ (Nat.ceil (8 * B₂ / c) : ℝ) := Nat.le_ceil _
          have h1b : Nat.ceil (8 * B₂ / c) + 1 ≤ M₀ := le_max_left _ _
          have h1c : (Nat.ceil (8 * B₂ / c) : ℝ) + 1 ≤ (M₀ : ℝ) := by exact_mod_cast h1b
          have h1d : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM₀m
          linarith
        have h2 : B₂ ≤ (c / 8) * (m : ℝ) := by
          rw [div_le_iff₀ hc] at h1; linarith
        rw [hpm]
        have h4 : B₂ * (u ^ 2 * (m : ℝ) ^ (d - 3))
            ≤ ((c / 8) * (m : ℝ)) * (u ^ 2 * (m : ℝ) ^ (d - 3)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        have h5 : ((c / 8) * (m : ℝ)) * (u ^ 2 * (m : ℝ) ^ (d - 3))
            = (c / 8) * u ^ 2 * ((m : ℝ) ^ (d - 3) * (m : ℝ)) := by ring
        linarith
      have hE3 : B₃ * |u| * (m : ℝ) ^ (d - 3) ≤ (c / 8) * u ^ 2 * (m : ℝ) ^ (d - 2) := by
        have h1 : 8 * B₃ / (c * η) ≤ (m : ℝ) := by
          have h1a : 8 * B₃ / (c * η) ≤ (Nat.ceil (8 * B₃ / (c * η)) : ℝ) := Nat.le_ceil _
          have h1b : Nat.ceil (8 * B₃ / (c * η)) + 1 ≤ M₀ :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          have h1c : (Nat.ceil (8 * B₃ / (c * η)) : ℝ) + 1 ≤ (M₀ : ℝ) := by exact_mod_cast h1b
          have h1d : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM₀m
          linarith
        have h2 : B₃ ≤ (c / 8) * (m : ℝ) * η := by
          rw [div_le_iff₀ (by positivity)] at h1; linarith
        have h3 : B₃ * |u| ≤ (c / 8) * (m : ℝ) * u ^ 2 := by
          have h3a : B₃ * |u| ≤ ((c / 8) * (m : ℝ) * η) * |u| :=
            mul_le_mul_of_nonneg_right h2 (abs_nonneg u)
          have h3b : ((c / 8) * (m : ℝ) * η) * |u| ≤ ((c / 8) * (m : ℝ)) * u ^ 2 := by
            have h3c : η * |u| ≤ u ^ 2 := by
              have h3d : η * |u| ≤ |u| * |u| :=
                mul_le_mul_of_nonneg_right hlo (abs_nonneg u)
              have h3e : |u| * |u| = u ^ 2 := by
                calc |u| * |u| = |u| ^ 2 := by ring
                  _ = u ^ 2 := sq_abs u
              linarith
            have h3f : 0 ≤ (c / 8) * (m : ℝ) := by positivity
            have h3g := mul_le_mul_of_nonneg_left h3c h3f
            linarith
          linarith
        rw [hpm]
        have h5 : B₃ * |u| * (m : ℝ) ^ (d - 3)
            ≤ ((c / 8) * (m : ℝ) * u ^ 2) * (m : ℝ) ^ (d - 3) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
        have h6 : ((c / 8) * (m : ℝ) * u ^ 2) * (m : ℝ) ^ (d - 3)
            = (c / 8) * u ^ 2 * ((m : ℝ) ^ (d - 3) * (m : ℝ)) := by ring
        linarith
      have hE4 : C₀ * (m : ℝ) ^ (d - 3) ≤ (c / 8) * u ^ 2 * (m : ℝ) ^ (d - 2) := by
        have h1 : 8 * C₀ / (c * η ^ 2) ≤ (m : ℝ) := by
          have h1a : 8 * C₀ / (c * η ^ 2) ≤ (Nat.ceil (8 * C₀ / (c * η ^ 2)) : ℝ) := Nat.le_ceil _
          have h1b : Nat.ceil (8 * C₀ / (c * η ^ 2)) + 1 ≤ M₀ :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          have h1c : (Nat.ceil (8 * C₀ / (c * η ^ 2)) : ℝ) + 1 ≤ (M₀ : ℝ) := by exact_mod_cast h1b
          have h1d : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM₀m
          linarith
        have h2 : C₀ ≤ (c / 8) * (m : ℝ) * η ^ 2 := by
          rw [div_le_iff₀ (by positivity)] at h1; linarith
        have h3 : C₀ ≤ (c / 8) * (m : ℝ) * u ^ 2 := by
          have h3a : η ^ 2 ≤ u ^ 2 := by
            have h3b := pow_le_pow_left₀ (le_of_lt hη) hlo 2
            rwa [sq_abs] at h3b
          have h3d : 0 ≤ (c / 8) * (m : ℝ) := by positivity
          have h3e := mul_le_mul_of_nonneg_left h3a h3d
          linarith
        rw [hpm]
        have h5 : C₀ * (m : ℝ) ^ (d - 3)
            ≤ ((c / 8) * (m : ℝ) * u ^ 2) * (m : ℝ) ^ (d - 3) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
        have h6 : ((c / 8) * (m : ℝ) * u ^ 2) * (m : ℝ) ^ (d - 3)
            = (c / 8) * u ^ 2 * ((m : ℝ) ^ (d - 3) * (m : ℝ)) := by ring
        linarith
      have hlow : (c / 2) * u ^ 2 * (m : ℝ) ^ (d - 2) ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
        have h1 : c * u ^ 2 * (m : ℝ) ^ (d - 2)
            ≤ (R.eval r * u ^ 2 + S₁.eval r * u
                + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).eval r)
              * (m : ℝ) ^ (d - 2) :=
          mul_le_mul_of_nonneg_right hφu (by positivity)
        linarith
      have h1 : (c / 2) * u ^ 2 * (m : ℝ) ^ (d - 2) ≤ (N : ℝ) := le_trans hlow hfN
      have h2 : u ^ 2 * (m : ℝ) ^ (d - 2) ≤ 2 * (N : ℝ) / c := by
        rw [le_div_iff₀ hc]; linarith
      have h3 : (m : ℝ) ^ (d - 2) ≤ 2 * (N : ℝ) / (c * η ^ 2) := by
        have h3a : η ^ 2 ≤ u ^ 2 := by
          have h3b := pow_le_pow_left₀ (le_of_lt hη) hlo 2
          rwa [sq_abs] at h3b
        have h3c : (m : ℝ) ^ (d - 2) * (c * η ^ 2) ≤ (m : ℝ) ^ (d - 2) * (c * u ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        have h3d : (m : ℝ) ^ (d - 2) * (c * u ^ 2) ≤ 2 * (N : ℝ) := by
          rw [le_div_iff₀ hc] at h2
          have h3e : (m : ℝ) ^ (d - 2) * (c * u ^ 2) = u ^ 2 * (m : ℝ) ^ (d - 2) * c := by ring
          linarith
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h4 : (m : ℝ) ≤ (2 * (N : ℝ) / (c * η ^ 2)) ^ (1 / ((d - 2 : ℕ) : ℝ)) := by
        have h4a : ((m : ℝ) ^ (d - 2)) ^ (1 / ((d - 2 : ℕ) : ℝ))
            ≤ (2 * (N : ℝ) / (c * η ^ 2)) ^ (1 / ((d - 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h3 (by positivity)
        have h4b : ((m : ℝ) ^ (d - 2)) ^ (1 / ((d - 2 : ℕ) : ℝ)) = (m : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have h4c : ((d - 2 : ℕ) : ℝ) * (1 / ((d - 2 : ℕ) : ℝ)) = 1 := by
            have h4d : ((d - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 2 ≠ 0)
            field_simp
          rw [h4c, Real.rpow_one]
        linarith
      have h5 : m ≤ Nat.floor ((2 * (N : ℝ) / (c * η ^ 2)) ^ (1 / ((d - 2 : ℕ) : ℝ))) :=
        Nat.le_floor h4
      simp only [M]; omega
    · simp only [M]; omega
  have hsub : (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      η ≤ |(z.2 : ℝ) - r * (z.1 : ℝ)| ∧
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ)) ⊆
      (Finset.Icc 0 M).biUnion (fun m =>
        ({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - δ * (m : ℝ))) (Nat.ceil (r * (m : ℝ) + δ * (m : ℝ)))) := by
    intro z hz
    have hmM := hmem z hz
    obtain ⟨hz1, _, hz2⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hmM⟩, ?_⟩
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    have hlo : Nat.floor (r * (z.1 : ℝ) - δ * (z.1 : ℝ)) ≤ z.2 := by
      have h1 : r * (z.1 : ℝ) - δ * (z.1 : ℝ) ≤ (z.2 : ℝ) := by
        linarith [(abs_le.mp (le_of_lt hz2)).1]
      have h2 : Nat.floor (r * (z.1 : ℝ) - δ * (z.1 : ℝ)) ≤ Nat.floor (z.2 : ℝ) :=
        Nat.floor_mono h1
      have h3 : Nat.floor (z.2 : ℝ) = z.2 := by simp
      omega
    have hhi : z.2 ≤ Nat.ceil (r * (z.1 : ℝ) + δ * (z.1 : ℝ)) := by
      have h1 : (z.2 : ℝ) ≤ r * (z.1 : ℝ) + δ * (z.1 : ℝ) := by
        linarith [(abs_le.mp (le_of_lt hz2)).2]
      have h2 : (z.2 : ℝ) ≤ (Nat.ceil (r * (z.1 : ℝ) + δ * (z.1 : ℝ)) : ℝ) :=
        le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    exact ⟨rfl, hlo, hhi⟩
  have hcard : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      η ≤ |(z.2 : ℝ) - r * (z.1 : ℝ)| ∧
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 0 M, (2 * δ * (m : ℝ) + 3) := by
    have h1a := Finset.card_biUnion_le (s := Finset.Icc 0 M)
      (t := fun m => ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - δ * (m : ℝ))) (Nat.ceil (r * (m : ℝ) + δ * (m : ℝ))))
    have h1b : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
        η ≤ |(z.2 : ℝ) - r * (z.1 : ℝ)| ∧
        |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
        ≤ ((∑ m ∈ Finset.Icc 0 M, (({m} : Finset ℕ) ×ˢ Finset.Icc
            (Nat.floor (r * (m : ℝ) - δ * (m : ℝ)))
            (Nat.ceil (r * (m : ℝ) + δ * (m : ℝ)))).card : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) h1a
    refine le_trans h1b ?_
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro m _
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    have hUm : 0 ≤ δ * (m : ℝ) := by positivity
    have hcard' := card_Icc_strip_le (mul_nonneg hr0 (Nat.cast_nonneg m)) hUm
    have heq : 2 * (δ * (m : ℝ)) + 3 = 2 * δ * (m : ℝ) + 3 := by ring
    linarith
  have hsum : ∑ m ∈ Finset.Icc 0 M, (2 * δ * (m : ℝ) + 3)
      ≤ ((M : ℝ) + 1) * (2 * δ * (M : ℝ) + 3) := by
    have h1 : ∑ m ∈ Finset.Icc 0 M, (2 * δ * (m : ℝ) + 3)
        ≤ ∑ _m ∈ Finset.Icc 0 M, (2 * δ * (M : ℝ) + 3) := by
      apply Finset.sum_le_sum
      intro m hm
      have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
      have h1a : 0 ≤ 2 * δ := by positivity
      have h1b := mul_le_mul_of_nonneg_left hmM h1a
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (Finset.Icc 0 M).card = M + 1 := by rw [Nat.card_Icc]; omega
    rw [h2] at h1
    push_cast at h1
    linarith
  have hMle : (M : ℝ) ≤ C₁ * (N : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 : (M : ℝ) ≤ (M₀ : ℝ) + (2 * (N : ℝ) / (c * η ^ 2)) ^ (1 / ((d - 2 : ℕ) : ℝ)) := by
      simp only [M]; push_cast
      have h2 : ((Nat.floor ((2 * (N : ℝ) / (c * η ^ 2)) ^ (1 / ((d - 2 : ℕ) : ℝ))) : ℕ) : ℝ)
          ≤ (2 * (N : ℝ) / (c * η ^ 2)) ^ (1 / ((d - 2 : ℕ) : ℝ)) := Nat.floor_le (by positivity)
      linarith
    have hNthird : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have h2 : (2 * (N : ℝ) / (c * η ^ 2)) ^ (1 / ((d - 2 : ℕ) : ℝ))
        ≤ (1 + 2 / (c * η ^ 2)) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
      have h2a : (2 * (N : ℝ) / (c * η ^ 2)) ^ (1 / ((d - 2 : ℕ) : ℝ))
          ≤ (max 1 (2 * (N : ℝ) / (c * η ^ 2))) ^ (1 / ((d - 2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by positivity)
      have h2b : (max 1 (2 * (N : ℝ) / (c * η ^ 2))) ^ (1 / ((d - 2 : ℕ) : ℝ))
          ≤ (max 1 (2 * (N : ℝ) / (c * η ^ 2))) ^ (1 / 3 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
        have h2b' : (1 : ℝ) / ((d - 2 : ℕ) : ℝ) ≤ 1 / 3 := by
          have h2b'' : (3 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ d - 2)
          exact one_div_le_one_div_of_le (by norm_num) h2b''
        exact h2b'
      have h2c : max 1 (2 * (N : ℝ) / (c * η ^ 2)) ≤ (1 + 2 / (c * η ^ 2)) * (N : ℝ) := by
        have h2c' : 2 * (N : ℝ) / (c * η ^ 2) = (2 / (c * η ^ 2)) * (N : ℝ) := by ring
        rw [max_le_iff]
        constructor
        · have h2c'' : 0 ≤ 2 / (c * η ^ 2) := by positivity
          nlinarith
        · rw [h2c']
          have h2c'' : 0 ≤ (N : ℝ) := by positivity
          nlinarith
      have h2d : (max 1 (2 * (N : ℝ) / (c * η ^ 2))) ^ (1 / 3 : ℝ)
          ≤ ((1 + 2 / (c * η ^ 2)) * (N : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h2c (by positivity)
      have h2e : ((1 + 2 / (c * η ^ 2)) * (N : ℝ)) ^ (1 / 3 : ℝ)
          = (1 + 2 / (c * η ^ 2)) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) :=
        Real.mul_rpow (by positivity) (by positivity)
      linarith
    have h3 : (M₀ : ℝ) ≤ (M₀ : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg M₀) hNthird
    simp only [C₁]
    linarith
  have hfin : ((M : ℝ) + 1) * (2 * δ * (M : ℝ) + 3)
      ≤ (C₁ + 1) * (2 * δ * C₁ + 3) * (N : ℝ) ^ (2 / 3 : ℝ) := by
    have hNthird : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have h1 : (M : ℝ) + 1 ≤ (C₁ + 1) * (N : ℝ) ^ (1 / 3 : ℝ) := by
      have h1a : 1 ≤ C₁ * (N : ℝ) ^ (1 / 3 : ℝ) := by
        have h1b : (1 : ℝ) ≤ C₁ := by
          simp only [C₁]
          have h1c : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀1
          have h1d : 0 ≤ (1 + 2 / (c * η ^ 2)) ^ (1 / 3 : ℝ) := by positivity
          linarith
        nlinarith
      linarith
    have h2 : 2 * δ * (M : ℝ) + 3 ≤ (2 * δ * C₁ + 3) * (N : ℝ) ^ (1 / 3 : ℝ) := by
      have h2a : 2 * δ * (M : ℝ) ≤ 2 * δ * C₁ * (N : ℝ) ^ (1 / 3 : ℝ) := by
        have h2b : 0 ≤ 2 * δ := by positivity
        have h2c := mul_le_mul_of_nonneg_left hMle h2b
        linarith
      have h2d : 3 ≤ 3 * (N : ℝ) ^ (1 / 3 : ℝ) := by linarith
      have h2e : (2 * δ * C₁ + 3) * (N : ℝ) ^ (1 / 3 : ℝ)
          = 2 * δ * C₁ * (N : ℝ) ^ (1 / 3 : ℝ) + 3 * (N : ℝ) ^ (1 / 3 : ℝ) := by ring
      linarith
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (C₁ + 1) * (N : ℝ) ^ (1 / 3 : ℝ) * ((2 * δ * C₁ + 3) * (N : ℝ) ^ (1 / 3 : ℝ))
        = (C₁ + 1) * (2 * δ * C₁ + 3) * (N : ℝ) ^ (2 / 3 : ℝ) := by
      have h4a : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]
        have h4b : (1 / 3 : ℝ) + 1 / 3 = 2 / 3 := by norm_num
        rw [h4b]
      calc (C₁ + 1) * (N : ℝ) ^ (1 / 3 : ℝ) * ((2 * δ * C₁ + 3) * (N : ℝ) ^ (1 / 3 : ℝ))
          = (C₁ + 1) * (2 * δ * C₁ + 3)
              * ((N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) := by ring
        _ = (C₁ + 1) * (2 * δ * C₁ + 3) * (N : ℝ) ^ (2 / 3 : ℝ) := by rw [h4a]
    linarith
  linarith

set_option maxHeartbeats 2000000 in

theorem strip_card_le_d2_square {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 5 ≤ f.totalDegree)
    {r u₀ : ℝ} (hr0 : 0 ≤ r) {R S₁ : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    (hR : 0 < R.eval r)
    (hφsq : ∀ u : ℝ, R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r
      = R.eval r * (u - u₀) ^ 2)
    (hψ : 0 < R.derivative.eval r * u₀ ^ 3 + S₁.derivative.eval r * u₀ ^ 2
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).derivative.eval r * u₀
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 3) f)).eval r) :
    ∃ (δ K : ℝ), 0 < δ ∧ 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
        ≤ K * (N : ℝ) ^ (2 / 3 : ℝ) := by
  set P₂ : Polynomial ℝ := sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)
  set P₃ : Polynomial ℝ := sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 3) f)
  set ψp : Polynomial ℝ := Polynomial.C (R.derivative.eval r) * Polynomial.X ^ 3
    + Polynomial.C (S₁.derivative.eval r) * Polynomial.X ^ 2
    + Polynomial.C (P₂.derivative.eval r) * Polynomial.X + Polynomial.C (P₃.eval r)
  have hψeq : ∀ u : ℝ, ψp.eval u = R.derivative.eval r * u ^ 3 + S₁.derivative.eval r * u ^ 2
      + P₂.derivative.eval r * u + P₃.eval r := fun u => by simp [ψp]
  set ψ₀ : ℝ := ψp.eval u₀
  have hψ₀ : 0 < ψ₀ := by
    simp only [ψ₀, hψeq]
    exact hψ
  obtain ⟨ρc, hρc, hρcc⟩ := Metric.continuousAt_iff.mp ψp.continuous.continuousAt
    (ε := ψ₀ / 2) (by positivity)
  set ρ : ℝ := ρc / 2
  have hρ : 0 < ρ := by simp only [ρ]; linarith
  have hψρ : ∀ u : ℝ, |u - u₀| ≤ ρ → ψ₀ / 2 ≤ ψp.eval u := by
    intro u hu
    have hu' : |u - u₀| < ρc := by
      have : ρ < ρc := by simp only [ρ]; linarith
      linarith
    have h1 := hρcc (x := u) (by simpa [Real.dist_eq] using hu')
    have h2 : |ψp.eval u - ψp.eval u₀| < ψ₀ / 2 := by simpa [Real.dist_eq] using h1
    have h3 := (abs_lt.mp h2).1
    simp only [ψ₀] at h3
    linarith
  set η : ℝ := 2 * |u₀| + 1
  have hη : 0 < η := by simp only [η]; positivity
  have hφC : ∀ u : ℝ, η ≤ |u| → (R.eval r / 4) * u ^ 2 ≤ R.eval r * u ^ 2 + S₁.eval r * u
      + P₂.eval r := by
    intro u hu
    rw [hφsq u]
    have h1 : |u| / 2 ≤ |u - u₀| := by
      have h1a : |u| - |u₀| ≤ |u - u₀| := by
        have h1b := abs_sub_abs_le_abs_sub u u₀
        linarith
      have h1c : |u₀| ≤ |u| / 2 := by
        simp only [η] at hu
        linarith [abs_nonneg u₀]
      linarith
    have h2 : u ^ 2 / 4 ≤ (u - u₀) ^ 2 := by
      have h2a : (|u| / 2) ^ 2 ≤ |u - u₀| ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have h2b : (|u| / 2) ^ 2 = u ^ 2 / 4 := by
        rw [div_pow, sq_abs]
        ring
      have h2c : |u - u₀| ^ 2 = (u - u₀) ^ 2 := sq_abs (u - u₀)
      linarith
    have h3 : (R.eval r / 4) * u ^ 2 ≤ R.eval r * (u - u₀) ^ 2 := by
      have h3a : 0 ≤ R.eval r := le_of_lt hR
      have h3b := mul_le_mul_of_nonneg_left h2 h3a
      linarith
    exact h3
  obtain ⟨δ, K_C, hδ, hK_C0, hC⟩ :=
    strip_card_le_d2_far f hbij (by omega) hr0 hQ hP1 (by positivity) hη hφC
  have hφA : ∀ u : ℝ, |u| ≤ η → ρ ≤ |u - u₀| → R.eval r * ρ ^ 2 ≤ R.eval r * u ^ 2
      + S₁.eval r * u + P₂.eval r := by
    intro u _ h2
    rw [hφsq u]
    have h3 : ρ ^ 2 ≤ (u - u₀) ^ 2 := by
      have h3a : ρ ^ 2 ≤ |u - u₀| ^ 2 := pow_le_pow_left₀ (le_of_lt hρ) h2 2
      rwa [sq_abs] at h3a
    exact mul_le_mul_of_nonneg_left h3 (le_of_lt hR)
  obtain ⟨K_A, hK_A0, hA⟩ :=
    strip_card_le_d2_hole f hbij (by omega) hr0 hQ hP1 (by positivity) hη hφA
  have hφB : ∀ u : ℝ, |u| ≤ η → 0 ≤ R.eval r * u ^ 2 + S₁.eval r * u + P₂.eval r := by
    intro u _
    rw [hφsq u]
    exact mul_nonneg (le_of_lt hR) (sq_nonneg _)
  have hψB : ∀ u : ℝ, |u| ≤ η → |u - u₀| ≤ ρ → ψ₀ / 2 ≤ R.derivative.eval r * u ^ 3
      + S₁.derivative.eval r * u ^ 2 + P₂.derivative.eval r * u + P₃.eval r := by
    intro u _ h2
    rw [← hψeq u]
    exact hψρ u h2
  obtain ⟨K_B, hK_B0, hB⟩ :=
    strip_card_le_d3_hole f hbij (by omega) hr0 hQ hP1 (by positivity) hη hφB hψB
  refine ⟨δ, K_A + K_B + K_C, hδ, by positivity, fun N hN => ?_⟩
  set T := (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))
  set TA := (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η ∧
      ρ ≤ |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀|)
  set TB := (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η ∧
      |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀| ≤ ρ)
  set TC := (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      η ≤ |(z.2 : ℝ) - r * (z.1 : ℝ)| ∧
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))
  have hsub : T ⊆ TA ∪ TB ∪ TC := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
    rw [Finset.mem_union, Finset.mem_union]
    by_cases h1 : |(z.2 : ℝ) - r * (z.1 : ℝ)| < η
    · by_cases h2 : |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀| ≤ ρ
      · left; right
        exact Finset.mem_filter.mpr ⟨hz1, h1, h2⟩
      · left; left
        exact Finset.mem_filter.mpr ⟨hz1, h1, le_of_lt (not_le.mp h2)⟩
    · right
      exact Finset.mem_filter.mpr ⟨hz1, not_lt.mp h1, hz2⟩
  have hcard : (T.card : ℝ) ≤ (TA.card : ℝ) + (TB.card : ℝ) + (TC.card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (TA ∪ TB) TC
    have h3 := Finset.card_union_le TA TB
    have h4 : (T.card : ℝ) ≤ ((TA ∪ TB ∪ TC).card : ℝ) := by exact_mod_cast h1
    have h5 : ((TA ∪ TB ∪ TC).card : ℝ) ≤ ((TA ∪ TB).card : ℝ) + (TC.card : ℝ) := by
      exact_mod_cast h2
    have h6 : ((TA ∪ TB).card : ℝ) ≤ (TA.card : ℝ) + (TB.card : ℝ) := by exact_mod_cast h3
    linarith
  have hAc : (TA.card : ℝ) ≤ K_A * (N : ℝ) ^ (1 / 2 : ℝ) := hA N hN
  have hBc : (TB.card : ℝ) ≤ K_B * (N : ℝ) ^ (1 / 2 : ℝ) := hB N hN
  have hCc : (TC.card : ℝ) ≤ K_C * (N : ℝ) ^ (2 / 3 : ℝ) := hC N hN
  have hNhalf : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
    norm_num
  have hA' : K_A * (N : ℝ) ^ (1 / 2 : ℝ) ≤ K_A * (N : ℝ) ^ (2 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left hNhalf hK_A0
  have hB' : K_B * (N : ℝ) ^ (1 / 2 : ℝ) ≤ K_B * (N : ℝ) ^ (2 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left hNhalf hK_B0
  have hK : (K_A + K_B + K_C) * (N : ℝ) ^ (2 / 3 : ℝ)
      = K_A * (N : ℝ) ^ (2 / 3 : ℝ) + K_B * (N : ℝ) ^ (2 / 3 : ℝ)
        + K_C * (N : ℝ) ^ (2 / 3 : ℝ) := by ring
  linarith

theorem strip_card_le_d2_cbrt {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 4 ≤ f.totalDegree)
    {r : ℝ} (hr0 : 0 ≤ r) {R S₁ : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    {ε : ℝ} (hε : 0 < ε)
    (hφ : ∀ u : ℝ, ε ≤ R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r) :
    ∃ (K C : ℝ), 0 < K ∧ 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < K * (z.1 : ℝ) ^ (1 / 3 : ℝ))).card : ℝ)
        ≤ C * (N : ℝ) ^ (2 / 3 : ℝ) := by
  set d := f.totalDegree
  obtain ⟨B₄, B₂, B₃, C₀, hB₄0, hB₂0, hB₃0, hC₀0, hraw⟩ :=
    strip_raw_d2_gen f hQ hP1 (by omega) α
  have hbase : 0 < ε / (4 * (B₄ + 1)) := by positivity
  set K : ℝ := min 1 ((ε / (4 * (B₄ + 1))) ^ (1 / 3 : ℝ))
  have hK : 0 < K := lt_min zero_lt_one (Real.rpow_pos_of_pos hbase (1 / 3 : ℝ))
  have hK1 : K ≤ 1 := min_le_left _ _
  have hK3 : K ^ 3 ≤ ε / (4 * (B₄ + 1)) := by
    have h1 : K ≤ (ε / (4 * (B₄ + 1))) ^ (1 / 3 : ℝ) := min_le_right _ _
    calc K ^ 3 ≤ ((ε / (4 * (B₄ + 1))) ^ (1 / 3 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (le_of_lt hK) h1 3
      _ = ε / (4 * (B₄ + 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hbase)]
          have h2 : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
          rw [h2, Real.rpow_one]
  have hB₄K : B₄ * K ^ 3 ≤ ε / 4 := by
    have h1 : B₄ * K ^ 3 ≤ B₄ * (ε / (4 * (B₄ + 1))) :=
      mul_le_mul_of_nonneg_left hK3 hB₄0
    have h2 : B₄ * (ε / (4 * (B₄ + 1))) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : 0 ≤ ε := le_of_lt hε
      nlinarith
    linarith
  set X : ℝ := max 1 (max (8 * B₂ * K ^ 2 / ε) (max (8 * B₃ * K / ε) (8 * C₀ / ε)))
  have hX1 : 1 ≤ X := le_max_left _ _
  have hXa : 8 * B₂ * K ^ 2 / ε ≤ X :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hXb : 8 * B₃ * K / ε ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hXc : 8 * C₀ / ε ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hX0 : 0 ≤ X := le_trans zero_le_one hX1
  set M₀ : ℕ := Nat.ceil (X ^ 3) + 1
  have hM₀1 : 1 ≤ M₀ := by simp only [M₀]; omega
  set C₁ : ℝ := (M₀ : ℝ) + 1 + (1 + 8 / ε) ^ (1 / 2 : ℝ)
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨K, (2 * K + 3) * C₁ ^ (4 / 3 : ℝ), hK, by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set M : ℕ := M₀ + Nat.floor ((8 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ)))
  have hmem : ∀ z ∈ (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < K * (z.1 : ℝ) ^ (1 / 3 : ℝ)), z.1 ≤ M := by
    intro z hz
    obtain ⟨hzL, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzL
    obtain ⟨hzSec, hzf⟩ := sectorInv_spec f hbij k
    have hkN : (k : ℝ) ≤ (N : ℝ) := by
      have : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact_mod_cast this
    set m : ℕ := (sectorInv f hbij k).1
    set n : ℕ := (sectorInv f hbij k).2
    have hmn : (n : ℝ) ≤ α * (m : ℝ) := hzSec
    have hstrip : |(n : ℝ) - r * (m : ℝ)| < K * (m : ℝ) ^ (1 / 3 : ℝ) := hzS
    have hfN : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f ≤ (N : ℝ) := by rw [hzf]; exact hkN
    by_cases hM₀m : M₀ ≤ m
    · have hm1 : 1 ≤ m := le_trans hM₀1 hM₀m
      have hrawm := hraw m n hm1 hmn
      have hmp : (0 : ℝ) < (m : ℝ) := by positivity
      set u : ℝ := (n : ℝ) - r * (m : ℝ)
      have hu : |u| ≤ K * (m : ℝ) ^ (1 / 3 : ℝ) := le_of_lt hstrip
      have hX3m : X ^ 3 ≤ (m : ℝ) := by
        have h1 : X ^ 3 ≤ (Nat.ceil (X ^ 3) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (X ^ 3) : ℝ) + 1 = (M₀ : ℝ) := by simp only [M₀]; push_cast; ring
        have h3 : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM₀m
        linarith
      have hXm : X ≤ (m : ℝ) ^ (1 / 3 : ℝ) := by
        have h1 : (X ^ 3) ^ (1 / 3 : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hX3m (by positivity)
        have h2 : (X ^ 3) ^ (1 / 3 : ℝ) = X := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX0]
          have h3 : ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 := by norm_num
          rw [h3, Real.rpow_one]
        linarith
      have hXm' : X ≤ (m : ℝ) := by
        have h1 : (m : ℝ) ^ (1 / 3 : ℝ) ≤ (m : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by norm_num)
        rw [Real.rpow_one] at h1
        linarith
      have hXa' : 8 * (B₂ * K ^ 2) ≤ ε * X := by
        have h1 := mul_le_mul_of_nonneg_right hXa (le_of_lt hε)
        have h2 : 8 * B₂ * K ^ 2 / ε * ε = 8 * (B₂ * K ^ 2) := by
          rw [div_mul_cancel₀ _ (ne_of_gt hε)]; ring
        rw [h2] at h1
        have h3 : X * ε = ε * X := mul_comm _ _
        rw [h3] at h1
        exact h1
      have hXb' : 8 * (B₃ * K) ≤ ε * X := by
        have h1 := mul_le_mul_of_nonneg_right hXb (le_of_lt hε)
        have h2 : 8 * B₃ * K / ε * ε = 8 * (B₃ * K) := by
          rw [div_mul_cancel₀ _ (ne_of_gt hε)]; ring
        rw [h2] at h1
        have h3 : X * ε = ε * X := mul_comm _ _
        rw [h3] at h1
        exact h1
      have hXc' : 8 * C₀ ≤ ε * X := by
        have h1 := mul_le_mul_of_nonneg_right hXc (le_of_lt hε)
        have h2 : 8 * C₀ / ε * ε = 8 * C₀ := div_mul_cancel₀ _ (ne_of_gt hε)
        rw [h2] at h1
        have h3 : X * ε = ε * X := mul_comm _ _
        rw [h3] at h1
        exact h1
      have hcube : ((m : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (m : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hmp)]
        have h1 : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
        rw [h1, Real.rpow_one]
      have hpm : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 3) * (m : ℝ) := by
        have : d - 2 = (d - 3) + 1 := by omega
        conv_lhs => rw [this]
        exact pow_succ _ _
      have hE1 : B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 3) ≤ (ε / 4) * (m : ℝ) ^ (d - 2) := by
        have h1 : |u| ^ 3 ≤ (K * (m : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu 3
        have h2 : |u| ^ 3 ≤ K ^ 3 * (m : ℝ) := by
          calc |u| ^ 3 ≤ (K * (m : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := h1
            _ = K ^ 3 * ((m : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by ring
            _ = K ^ 3 * (m : ℝ) := by rw [hcube]
        have h3 : B₄ * |u| ^ 3 ≤ B₄ * (K ^ 3 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hB₄0
        have h4 : B₄ * (K ^ 3 * (m : ℝ)) ≤ (ε / 4) * (m : ℝ) := by
          have h4a : B₄ * (K ^ 3 * (m : ℝ)) = (B₄ * K ^ 3) * (m : ℝ) := by ring
          rw [h4a]
          exact mul_le_mul_of_nonneg_right hB₄K (le_of_lt hmp)
        rw [hpm]
        have h5 : B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 3)
            ≤ ((ε / 4) * (m : ℝ)) * (m : ℝ) ^ (d - 3) :=
          mul_le_mul_of_nonneg_right (le_trans h3 h4) (by positivity)
        have h6 : ((ε / 4) * (m : ℝ)) * (m : ℝ) ^ (d - 3)
            = (ε / 4) * ((m : ℝ) ^ (d - 3) * (m : ℝ)) := by ring
        linarith
      have hE2 : B₂ * u ^ 2 * (m : ℝ) ^ (d - 3) ≤ (ε / 8) * (m : ℝ) ^ (d - 2) := by
        have h1 : u ^ 2 ≤ (K * (m : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
          have h1a : |u| ^ 2 ≤ (K * (m : ℝ) ^ (1 / 3 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg u) hu 2
          rwa [sq_abs] at h1a
        have h2 : u ^ 2 ≤ K ^ 2 * ((m : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
          calc u ^ 2 ≤ (K * (m : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := h1
            _ = K ^ 2 * ((m : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by ring
        have h3 : B₂ * K ^ 2 ≤ (ε / 8) * (m : ℝ) ^ (1 / 3 : ℝ) := by
          have h3a : 8 * (B₂ * K ^ 2) ≤ ε * (m : ℝ) ^ (1 / 3 : ℝ) := by
            have h3a' := mul_le_mul_of_nonneg_left hXm (le_of_lt hε)
            linarith
          have h3b : (ε / 8) * (m : ℝ) ^ (1 / 3 : ℝ) = ε * (m : ℝ) ^ (1 / 3 : ℝ) / 8 := by ring
          rw [h3b]
          linarith
        have h4 : B₂ * u ^ 2 ≤ (ε / 8) * (m : ℝ) := by
          have h4a : B₂ * u ^ 2 ≤ B₂ * (K ^ 2 * ((m : ℝ) ^ (1 / 3 : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left h2 hB₂0
          have h4b : B₂ * (K ^ 2 * ((m : ℝ) ^ (1 / 3 : ℝ)) ^ 2)
              = B₂ * K ^ 2 * ((m : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by ring
          have h4c : B₂ * K ^ 2 * ((m : ℝ) ^ (1 / 3 : ℝ)) ^ 2
              ≤ ((ε / 8) * (m : ℝ) ^ (1 / 3 : ℝ)) * ((m : ℝ) ^ (1 / 3 : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
          have h4d : ((ε / 8) * (m : ℝ) ^ (1 / 3 : ℝ)) * ((m : ℝ) ^ (1 / 3 : ℝ)) ^ 2
              = (ε / 8) * (((m : ℝ) ^ (1 / 3 : ℝ)) ^ 3) := by ring
          rw [h4d, hcube] at h4c
          linarith
        rw [hpm]
        have h5 : B₂ * u ^ 2 * (m : ℝ) ^ (d - 3) ≤ ((ε / 8) * (m : ℝ)) * (m : ℝ) ^ (d - 3) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
        have h6 : ((ε / 8) * (m : ℝ)) * (m : ℝ) ^ (d - 3)
            = (ε / 8) * ((m : ℝ) ^ (d - 3) * (m : ℝ)) := by ring
        linarith
      have hE3 : B₃ * |u| * (m : ℝ) ^ (d - 3) ≤ (ε / 8) * (m : ℝ) ^ (d - 2) := by
        have h1 : B₃ * K ≤ (ε / 8) * (m : ℝ) ^ (1 / 3 : ℝ) := by
          have h1a : 8 * (B₃ * K) ≤ ε * (m : ℝ) ^ (1 / 3 : ℝ) := by
            have h1a' := mul_le_mul_of_nonneg_left hXm (le_of_lt hε)
            linarith
          have h1b : (ε / 8) * (m : ℝ) ^ (1 / 3 : ℝ) = ε * (m : ℝ) ^ (1 / 3 : ℝ) / 8 := by ring
          rw [h1b]
          linarith
        have h2 : B₃ * |u| ≤ (ε / 8) * (m : ℝ) := by
          have h2a : B₃ * |u| ≤ B₃ * (K * (m : ℝ) ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hu hB₃0
          have h2b : B₃ * (K * (m : ℝ) ^ (1 / 3 : ℝ)) = (B₃ * K) * (m : ℝ) ^ (1 / 3 : ℝ) := by ring
          have h2c : (B₃ * K) * (m : ℝ) ^ (1 / 3 : ℝ)
              ≤ ((ε / 8) * (m : ℝ) ^ (1 / 3 : ℝ)) * (m : ℝ) ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          have h2d : ((ε / 8) * (m : ℝ) ^ (1 / 3 : ℝ)) * (m : ℝ) ^ (1 / 3 : ℝ)
              = (ε / 8) * ((m : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by ring
          have h2e : ((m : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ (m : ℝ) := by
            have h2e' : ((m : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (m : ℝ) ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              have h2e'' : (1 / 3 : ℝ) * ((2 : ℕ) : ℝ) = 2 / 3 := by norm_num
              rw [h2e'']
            rw [h2e']
            have h2e''' : (m : ℝ) ^ (2 / 3 : ℝ) ≤ (m : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by norm_num)
            rwa [Real.rpow_one] at h2e'''
          have h2f : (ε / 8) * ((m : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ (ε / 8) * (m : ℝ) :=
            mul_le_mul_of_nonneg_left h2e (by positivity)
          linarith
        rw [hpm]
        have h3 : B₃ * |u| * (m : ℝ) ^ (d - 3) ≤ ((ε / 8) * (m : ℝ)) * (m : ℝ) ^ (d - 3) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        have h4 : ((ε / 8) * (m : ℝ)) * (m : ℝ) ^ (d - 3)
            = (ε / 8) * ((m : ℝ) ^ (d - 3) * (m : ℝ)) := by ring
        linarith
      have hE4 : C₀ * (m : ℝ) ^ (d - 3) ≤ (ε / 8) * (m : ℝ) ^ (d - 2) := by
        have h1 : C₀ ≤ (ε / 8) * (m : ℝ) := by
          have h1a : 8 * C₀ ≤ ε * (m : ℝ) := by
            have h1a' := mul_le_mul_of_nonneg_left hXm' (le_of_lt hε)
            linarith
          have h1b : (ε / 8) * (m : ℝ) = ε * (m : ℝ) / 8 := by ring
          rw [h1b]
          linarith
        rw [hpm]
        have h2 : C₀ * (m : ℝ) ^ (d - 3) ≤ ((ε / 8) * (m : ℝ)) * (m : ℝ) ^ (d - 3) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have h3 : ((ε / 8) * (m : ℝ)) * (m : ℝ) ^ (d - 3)
            = (ε / 8) * ((m : ℝ) ^ (d - 3) * (m : ℝ)) := by ring
        linarith
      have hlow : (ε / 8) * (m : ℝ) ^ (d - 2) ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
        have h1 : ε * (m : ℝ) ^ (d - 2)
            ≤ (R.eval r * u ^ 2 + S₁.eval r * u
                + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).eval r)
              * (m : ℝ) ^ (d - 2) :=
          mul_le_mul_of_nonneg_right (hφ u) (by positivity)
        linarith
      have h1 : (ε / 8) * (m : ℝ) ^ (d - 2) ≤ (N : ℝ) := le_trans hlow hfN
      have h2 : (m : ℝ) ^ (d - 2) ≤ 8 * (N : ℝ) / ε := by
        rw [le_div_iff₀ hε]; linarith
      have h3 : (m : ℝ) ≤ (8 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ)) := by
        have h3a : ((m : ℝ) ^ (d - 2)) ^ (1 / ((d - 2 : ℕ) : ℝ))
            ≤ (8 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
        have h3b : ((m : ℝ) ^ (d - 2)) ^ (1 / ((d - 2 : ℕ) : ℝ)) = (m : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have h3c : ((d - 2 : ℕ) : ℝ) * (1 / ((d - 2 : ℕ) : ℝ)) = 1 := by
            have h3d : ((d - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 2 ≠ 0)
            field_simp
          rw [h3c, Real.rpow_one]
        linarith
      have h4 : m ≤ Nat.floor ((8 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ))) := Nat.le_floor h3
      simp only [M]; omega
    · simp only [M]; omega
  have hsub : (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < K * (z.1 : ℝ) ^ (1 / 3 : ℝ)) ⊆
      (Finset.Icc 0 M).biUnion (fun m =>
        ({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - K * (m : ℝ) ^ (1 / 3 : ℝ)))
          (Nat.ceil (r * (m : ℝ) + K * (m : ℝ) ^ (1 / 3 : ℝ)))) := by
    intro z hz
    have hmM := hmem z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hmM⟩, ?_⟩
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    have hlo : Nat.floor (r * (z.1 : ℝ) - K * (z.1 : ℝ) ^ (1 / 3 : ℝ)) ≤ z.2 := by
      have h1 : r * (z.1 : ℝ) - K * (z.1 : ℝ) ^ (1 / 3 : ℝ) ≤ (z.2 : ℝ) := by
        linarith [(abs_le.mp (le_of_lt hz2)).1]
      have h2 : Nat.floor (r * (z.1 : ℝ) - K * (z.1 : ℝ) ^ (1 / 3 : ℝ)) ≤ Nat.floor (z.2 : ℝ) :=
        Nat.floor_mono h1
      have h3 : Nat.floor (z.2 : ℝ) = z.2 := by simp
      omega
    have hhi : z.2 ≤ Nat.ceil (r * (z.1 : ℝ) + K * (z.1 : ℝ) ^ (1 / 3 : ℝ)) := by
      have h1 : (z.2 : ℝ) ≤ r * (z.1 : ℝ) + K * (z.1 : ℝ) ^ (1 / 3 : ℝ) := by
        linarith [(abs_le.mp (le_of_lt hz2)).2]
      have h2 : (z.2 : ℝ) ≤ (Nat.ceil (r * (z.1 : ℝ) + K * (z.1 : ℝ) ^ (1 / 3 : ℝ)) : ℝ) :=
        le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    exact ⟨rfl, hlo, hhi⟩
  have hcard : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < K * (z.1 : ℝ) ^ (1 / 3 : ℝ))).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 0 M, (2 * K * (m : ℝ) ^ (1 / 3 : ℝ) + 3) := by
    have h1a := Finset.card_biUnion_le (s := Finset.Icc 0 M)
      (t := fun m => ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - K * (m : ℝ) ^ (1 / 3 : ℝ)))
        (Nat.ceil (r * (m : ℝ) + K * (m : ℝ) ^ (1 / 3 : ℝ))))
    have h1b : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
        |(z.2 : ℝ) - r * (z.1 : ℝ)| < K * (z.1 : ℝ) ^ (1 / 3 : ℝ))).card : ℝ)
        ≤ ((∑ m ∈ Finset.Icc 0 M, (({m} : Finset ℕ) ×ˢ Finset.Icc
            (Nat.floor (r * (m : ℝ) - K * (m : ℝ) ^ (1 / 3 : ℝ)))
            (Nat.ceil (r * (m : ℝ) + K * (m : ℝ) ^ (1 / 3 : ℝ)))).card : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) h1a
    refine le_trans h1b ?_
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro m _
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    have hUm : 0 ≤ K * (m : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have hcard' := card_Icc_strip_le (mul_nonneg hr0 (Nat.cast_nonneg m)) hUm
    have heq : 2 * (K * (m : ℝ) ^ (1 / 3 : ℝ)) + 3 = 2 * K * (m : ℝ) ^ (1 / 3 : ℝ) + 3 := by ring
    linarith
  have hsum : ∑ m ∈ Finset.Icc 0 M, (2 * K * (m : ℝ) ^ (1 / 3 : ℝ) + 3)
      ≤ (2 * K + 3) * ((M : ℝ) + 1) ^ (4 / 3 : ℝ) := by
    have h1 : ∑ m ∈ Finset.Icc 0 M, (2 * K * (m : ℝ) ^ (1 / 3 : ℝ) + 3)
        ≤ ∑ _m ∈ Finset.Icc 0 M, (2 * K * ((M : ℝ) + 1) ^ (1 / 3 : ℝ) + 3) := by
      apply Finset.sum_le_sum
      intro m hm
      have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
      have h1a : (m : ℝ) ^ (1 / 3 : ℝ) ≤ ((M : ℝ) + 1) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      have h1b : 0 ≤ 2 * K := by positivity
      have h1c := mul_le_mul_of_nonneg_left h1a h1b
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (Finset.Icc 0 M).card = M + 1 := by rw [Nat.card_Icc]; omega
    rw [h2] at h1
    push_cast at h1
    have h3 : ((M : ℝ) + 1) * (2 * K * ((M : ℝ) + 1) ^ (1 / 3 : ℝ) + 3)
        ≤ (2 * K + 3) * ((M : ℝ) + 1) ^ (4 / 3 : ℝ) := by
      have h3a : ((M : ℝ) + 1) ^ (4 / 3 : ℝ) = ((M : ℝ) + 1) * ((M : ℝ) + 1) ^ (1 / 3 : ℝ) := by
        have h3b : (4 / 3 : ℝ) = 1 + 1 / 3 := by norm_num
        rw [h3b, Real.rpow_add (by positivity), Real.rpow_one]
      rw [h3a]
      have h3c : 0 ≤ ((M : ℝ) + 1) ^ (1 / 3 : ℝ) := by positivity
      have h3d : 0 ≤ (M : ℝ) + 1 := by positivity
      have h3e : 1 ≤ ((M : ℝ) + 1) ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ M + 1)) (by norm_num)
      have h3f : (M : ℝ) + 1 ≤ ((M : ℝ) + 1) * ((M : ℝ) + 1) ^ (1 / 3 : ℝ) := by
        have h3g := mul_le_mul_of_nonneg_left h3e h3d
        linarith
      have h3h : ((M : ℝ) + 1) * (2 * K * ((M : ℝ) + 1) ^ (1 / 3 : ℝ) + 3)
          = 2 * K * ((M : ℝ) + 1) * ((M : ℝ) + 1) ^ (1 / 3 : ℝ) + 3 * ((M : ℝ) + 1) := by ring
      have h3i : (2 * K + 3) * (((M : ℝ) + 1) * ((M : ℝ) + 1) ^ (1 / 3 : ℝ))
          = 2 * K * ((M : ℝ) + 1) * ((M : ℝ) + 1) ^ (1 / 3 : ℝ)
            + 3 * (((M : ℝ) + 1) * ((M : ℝ) + 1) ^ (1 / 3 : ℝ)) := by ring
      rw [h3h, h3i]
      linarith
    linarith
  have hMle : (M : ℝ) + 1 ≤ C₁ * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (M : ℝ) ≤ (M₀ : ℝ) + (8 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ)) := by
      simp only [M]; push_cast
      have h2 : ((Nat.floor ((8 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ))) : ℕ) : ℝ)
          ≤ (8 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ)) := Nat.floor_le (by positivity)
      linarith
    have hNhalf : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have h2 : (8 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ))
        ≤ (1 + 8 / ε) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h2a : (8 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ))
          ≤ (max 1 (8 * (N : ℝ) / ε)) ^ (1 / ((d - 2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by positivity)
      have h2b : (max 1 (8 * (N : ℝ) / ε)) ^ (1 / ((d - 2 : ℕ) : ℝ))
          ≤ (max 1 (8 * (N : ℝ) / ε)) ^ (1 / 2 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
        have h2b' : (1 : ℝ) / ((d - 2 : ℕ) : ℝ) ≤ 1 / 2 := by
          have h2b'' : (2 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d - 2)
          exact one_div_le_one_div_of_le (by norm_num) h2b''
        exact h2b'
      have h2c : max 1 (8 * (N : ℝ) / ε) ≤ (1 + 8 / ε) * (N : ℝ) := by
        have h2c' : 8 * (N : ℝ) / ε = (8 / ε) * (N : ℝ) := by ring
        rw [max_le_iff]
        constructor
        · have h2c'' : 0 ≤ 8 / ε := by positivity
          nlinarith
        · rw [h2c']
          have h2c'' : 0 ≤ (N : ℝ) := by positivity
          nlinarith
      have h2d : (max 1 (8 * (N : ℝ) / ε)) ^ (1 / 2 : ℝ)
          ≤ ((1 + 8 / ε) * (N : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h2c (by positivity)
      have h2e : ((1 + 8 / ε) * (N : ℝ)) ^ (1 / 2 : ℝ)
          = (1 + 8 / ε) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
        Real.mul_rpow (by positivity) (by positivity)
      linarith
    have h3 : (M₀ : ℝ) + 1 ≤ ((M₀ : ℝ) + 1) * (N : ℝ) ^ (1 / 2 : ℝ) :=
      le_mul_of_one_le_right (by positivity) hNhalf
    simp only [C₁]
    linarith
  have hfin : (2 * K + 3) * ((M : ℝ) + 1) ^ (4 / 3 : ℝ)
      ≤ (2 * K + 3) * C₁ ^ (4 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : ((M : ℝ) + 1) ^ (4 / 3 : ℝ) ≤ (C₁ * (N : ℝ) ^ (1 / 2 : ℝ)) ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hMle (by positivity)
    have h2 : (C₁ * (N : ℝ) ^ (1 / 2 : ℝ)) ^ (4 / 3 : ℝ)
        = C₁ ^ (4 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      have h2a : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (4 / 3 : ℝ) = (N : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_mul (by positivity)]
        have h2b : (1 / 2 : ℝ) * (4 / 3 : ℝ) = 2 / 3 := by norm_num
        rw [h2b]
      rw [h2a]
    have h3 := mul_le_mul_of_nonneg_left (le_trans h1 (le_of_eq h2)) (by positivity : (0 : ℝ) ≤ 2 * K + 3)
    linarith
  linarith

set_option maxHeartbeats 2000000 in

theorem strip_card_le_d3_sqrt {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 4 ≤ f.totalDegree)
    {r : ℝ} (hr0 : 0 ≤ r) {R S₁ : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    {ε Bψ : ℝ} (hε : 0 < ε) (hBψ : 0 ≤ Bψ)
    (hφ : ∀ u : ℝ, ε ≤ R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r)
    (hψ : ∀ u : ℝ, |R.derivative.eval r * u ^ 3 + S₁.derivative.eval r * u ^ 2
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).derivative.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 3) f)).eval r|
        ≤ Bψ * (1 + u ^ 2)) :
    ∃ (K C : ℝ), 0 < K ∧ 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < K * Real.sqrt (z.1 : ℝ))).card : ℝ)
        ≤ C * (N : ℝ) ^ (3 / 4 : ℝ) := by
  set d := f.totalDegree
  obtain ⟨B₅, B₄, B₃, B₂, C₀, hB₅0, hB₄0, hB₃0, hB₂0, hC₀0, hraw⟩ :=
    strip_raw_d3_gen f hQ hP1 (by omega) α
  have hb1 : 0 < ε / (4 * (Bψ + 1)) := by positivity
  have hb2 : 0 < ε / (4 * (B₅ + 1)) := by positivity
  set K : ℝ := min 1 (min (Real.sqrt (ε / (4 * (Bψ + 1)))) ((ε / (4 * (B₅ + 1))) ^ (1 / 4 : ℝ)))
  have hK : 0 < K :=
    lt_min zero_lt_one (lt_min (Real.sqrt_pos.mpr hb1) (Real.rpow_pos_of_pos hb2 (1 / 4 : ℝ)))
  have hK1 : K ≤ 1 := min_le_left _ _
  have hK2 : K ^ 2 ≤ ε / (4 * (Bψ + 1)) := by
    have h1 : K ≤ Real.sqrt (ε / (4 * (Bψ + 1))) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    calc K ^ 2 ≤ (Real.sqrt (ε / (4 * (Bψ + 1)))) ^ 2 := pow_le_pow_left₀ (le_of_lt hK) h1 2
      _ = ε / (4 * (Bψ + 1)) := Real.sq_sqrt (le_of_lt hb1)
  have hK4 : K ^ 4 ≤ ε / (4 * (B₅ + 1)) := by
    have h1 : K ≤ (ε / (4 * (B₅ + 1))) ^ (1 / 4 : ℝ) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    calc K ^ 4 ≤ ((ε / (4 * (B₅ + 1))) ^ (1 / 4 : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (le_of_lt hK) h1 4
      _ = ε / (4 * (B₅ + 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hb2)]
          have h2 : (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 := by norm_num
          rw [h2, Real.rpow_one]
  have hBψK : Bψ * K ^ 2 ≤ ε / 4 := by
    have h1 : Bψ * K ^ 2 ≤ Bψ * (ε / (4 * (Bψ + 1))) := mul_le_mul_of_nonneg_left hK2 hBψ
    have h2 : Bψ * (ε / (4 * (Bψ + 1))) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : 0 ≤ ε := le_of_lt hε
      nlinarith
    linarith
  have hB₅K : B₅ * K ^ 4 ≤ ε / 4 := by
    have h1 : B₅ * K ^ 4 ≤ B₅ * (ε / (4 * (B₅ + 1))) := mul_le_mul_of_nonneg_left hK4 hB₅0
    have h2 : B₅ * (ε / (4 * (B₅ + 1))) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : 0 ≤ ε := le_of_lt hε
      nlinarith
    linarith
  set G : ℝ := Bψ + B₃ * K ^ 2 + B₂ * K + C₀
  have hG0 : 0 ≤ G := by positivity
  set X : ℝ := max 1 (max (8 * B₄ * K ^ 3 / ε) (8 * G / ε))
  have hX1 : 1 ≤ X := le_max_left _ _
  have hXa : 8 * B₄ * K ^ 3 / ε ≤ X := le_trans (le_max_left _ _) (le_max_right _ _)
  have hXb : 8 * G / ε ≤ X := le_trans (le_max_right _ _) (le_max_right _ _)
  set M₀ : ℕ := Nat.ceil (X ^ 2) + 1
  have hM₀1 : 1 ≤ M₀ := by simp only [M₀]; omega
  set C₁ : ℝ := (M₀ : ℝ) + 1 + (1 + 8 / ε) ^ (1 / 2 : ℝ)
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨K, (2 * K + 3) * C₁ ^ (3 / 2 : ℝ), hK, by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set M : ℕ := M₀ + Nat.floor ((8 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ)))
  have hmem : ∀ z ∈ (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < K * Real.sqrt (z.1 : ℝ)), z.1 ≤ M := by
    intro z hz
    obtain ⟨hzL, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzL
    obtain ⟨hzSec, hzf⟩ := sectorInv_spec f hbij k
    have hkN : (k : ℝ) ≤ (N : ℝ) := by
      have : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact_mod_cast this
    set m : ℕ := (sectorInv f hbij k).1
    set n : ℕ := (sectorInv f hbij k).2
    have hmn : (n : ℝ) ≤ α * (m : ℝ) := hzSec
    have hstrip : |(n : ℝ) - r * (m : ℝ)| < K * Real.sqrt (m : ℝ) := hzS
    have hfN : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f ≤ (N : ℝ) := by rw [hzf]; exact hkN
    by_cases hM₀m : M₀ ≤ m
    · have hm1 : 1 ≤ m := le_trans hM₀1 hM₀m
      have hrawm := hraw m n hm1 hmn
      have hmp : (0 : ℝ) < (m : ℝ) := by positivity
      have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hmp)
      set u : ℝ := (n : ℝ) - r * (m : ℝ)
      have hu : |u| ≤ K * Real.sqrt (m : ℝ) := le_of_lt hstrip
      have hX2m : X ^ 2 ≤ (m : ℝ) := by
        have h1 : X ^ 2 ≤ (Nat.ceil (X ^ 2) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (X ^ 2) : ℝ) + 1 = (M₀ : ℝ) := by simp only [M₀]; push_cast; ring
        have h3 : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM₀m
        linarith
      have hXsq : X ≤ Real.sqrt (m : ℝ) := by
        have h1 : Real.sqrt (X ^ 2) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hX2m
        have h2 : Real.sqrt (X ^ 2) = X := Real.sqrt_sq (le_trans zero_le_one hX1)
        linarith
      have hXm : X ≤ (m : ℝ) := by
        have h1 : X ≤ X ^ 2 := by
          have h1a : X ^ 1 ≤ X ^ 2 := pow_le_pow_right₀ hX1 (by norm_num)
          rwa [pow_one] at h1a
        linarith
      have hpm : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 3) * (m : ℝ) := by
        have : d - 2 = (d - 3) + 1 := by omega
        conv_lhs => rw [this]
        exact pow_succ _ _
      have hG8 : 8 * G ≤ ε * (m : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right (le_trans hXb hXm) (le_of_lt hε)
        have h2 : 8 * G / ε * ε = 8 * G := div_mul_cancel₀ _ (ne_of_gt hε)
        rw [h2] at h1
        have h3 : (m : ℝ) * ε = ε * (m : ℝ) := mul_comm _ _
        rw [h3] at h1
        exact h1
      have hsqm : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        have h1 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
          have h1a : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          nlinarith
        have h2 : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (le_of_lt hmp)] at h2
      have hu2 : u ^ 2 ≤ K ^ 2 * (m : ℝ) := by
        have h1 : |u| ^ 2 ≤ (K * Real.sqrt (m : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg u) hu 2
        have h2 : (K * Real.sqrt (m : ℝ)) ^ 2 = K ^ 2 * (m : ℝ) := by
          calc (K * Real.sqrt (m : ℝ)) ^ 2 = K ^ 2 * Real.sqrt (m : ℝ) ^ 2 := by ring
            _ = K ^ 2 * (m : ℝ) := by rw [hsq]
        rw [sq_abs] at h1
        linarith
      have hE1 : B₅ * |u| ^ 4 * (m : ℝ) ^ (d - 4) ≤ (ε / 4) * (m : ℝ) ^ (d - 2) := by
        have h1 : |u| ^ 4 ≤ (K * Real.sqrt (m : ℝ)) ^ 4 := pow_le_pow_left₀ (abs_nonneg u) hu 4
        have h2 : |u| ^ 4 ≤ K ^ 4 * (m : ℝ) ^ 2 := by
          calc |u| ^ 4 ≤ (K * Real.sqrt (m : ℝ)) ^ 4 := h1
            _ = K ^ 4 * Real.sqrt (m : ℝ) ^ 4 := by ring
            _ = K ^ 4 * (Real.sqrt (m : ℝ) ^ 2) ^ 2 := by ring
            _ = K ^ 4 * (m : ℝ) ^ 2 := by rw [hsq]
        have h3 : B₅ * |u| ^ 4 ≤ B₅ * (K ^ 4 * (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hB₅0
        have h4 : B₅ * (K ^ 4 * (m : ℝ) ^ 2) ≤ (ε / 4) * (m : ℝ) ^ 2 := by
          have h4a : B₅ * (K ^ 4 * (m : ℝ) ^ 2) = (B₅ * K ^ 4) * (m : ℝ) ^ 2 := by ring
          rw [h4a]
          exact mul_le_mul_of_nonneg_right hB₅K (by positivity)
        have h5 : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 4) * (m : ℝ) ^ 2 := by
          have : d - 2 = (d - 4) + 2 := by omega
          conv_lhs => rw [this]
          exact pow_add _ _ _
        rw [h5]
        have h6 : B₅ * |u| ^ 4 * (m : ℝ) ^ (d - 4)
            ≤ ((ε / 4) * (m : ℝ) ^ 2) * (m : ℝ) ^ (d - 4) :=
          mul_le_mul_of_nonneg_right (le_trans h3 h4) (by positivity)
        have h7 : ((ε / 4) * (m : ℝ) ^ 2) * (m : ℝ) ^ (d - 4)
            = (ε / 4) * ((m : ℝ) ^ (d - 4) * (m : ℝ) ^ 2) := by ring
        linarith
      have hE2 : B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 4) ≤ (ε / 8) * (m : ℝ) ^ (d - 2) := by
        have h1 : |u| ^ 3 ≤ (K * Real.sqrt (m : ℝ)) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu 3
        have h2 : |u| ^ 3 ≤ K ^ 3 * (m : ℝ) * Real.sqrt (m : ℝ) := by
          calc |u| ^ 3 ≤ (K * Real.sqrt (m : ℝ)) ^ 3 := h1
            _ = K ^ 3 * Real.sqrt (m : ℝ) ^ 3 := by ring
            _ = K ^ 3 * (Real.sqrt (m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) := by ring
            _ = K ^ 3 * (m : ℝ) * Real.sqrt (m : ℝ) := by rw [hsq]; ring
        have h3 : B₄ * |u| ^ 3 ≤ B₄ * (K ^ 3 * (m : ℝ) * Real.sqrt (m : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hB₄0
        have h4 : 8 * B₄ * K ^ 3 ≤ ε * Real.sqrt (m : ℝ) := by
          have h4a := mul_le_mul_of_nonneg_right (le_trans hXa hXsq) (le_of_lt hε)
          have h4b : 8 * B₄ * K ^ 3 / ε * ε = 8 * B₄ * K ^ 3 := div_mul_cancel₀ _ (ne_of_gt hε)
          rw [h4b] at h4a
          have h4c : Real.sqrt (m : ℝ) * ε = ε * Real.sqrt (m : ℝ) := mul_comm _ _
          rw [h4c] at h4a
          exact h4a
        have h5 : B₄ * (K ^ 3 * (m : ℝ) * Real.sqrt (m : ℝ))
            ≤ (ε / 8) * (m : ℝ) * (m : ℝ) := by
          have h5a : B₄ * K ^ 3 ≤ (ε / 8) * Real.sqrt (m : ℝ) := by
            have h5a' : (ε / 8) * Real.sqrt (m : ℝ) = ε * Real.sqrt (m : ℝ) / 8 := by ring
            rw [h5a']
            linarith
          have h5b : B₄ * (K ^ 3 * (m : ℝ) * Real.sqrt (m : ℝ))
              = (B₄ * K ^ 3) * ((m : ℝ) * Real.sqrt (m : ℝ)) := by ring
          have h5c := mul_le_mul_of_nonneg_right h5a
            (by positivity : (0 : ℝ) ≤ (m : ℝ) * Real.sqrt (m : ℝ))
          have h5d : (ε / 8) * Real.sqrt (m : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ))
              = (ε / 8) * (m : ℝ) * (Real.sqrt (m : ℝ) ^ 2) := by ring
          rw [h5d, hsq] at h5c
          rw [h5b]
          exact h5c
        have h6 : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 4) * (m : ℝ) ^ 2 := by
          have : d - 2 = (d - 4) + 2 := by omega
          conv_lhs => rw [this]
          exact pow_add _ _ _
        rw [h6]
        have h7 : B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 4)
            ≤ ((ε / 8) * (m : ℝ) * (m : ℝ)) * (m : ℝ) ^ (d - 4) :=
          mul_le_mul_of_nonneg_right (le_trans h3 h5) (by positivity)
        have h8 : ((ε / 8) * (m : ℝ) * (m : ℝ)) * (m : ℝ) ^ (d - 4)
            = (ε / 8) * ((m : ℝ) ^ (d - 4) * (m : ℝ) ^ 2) := by ring
        linarith
      have hE3 : (B₃ * u ^ 2 + B₂ * |u| + C₀) * (m : ℝ) ^ (d - 4)
          ≤ (ε / 8) * (m : ℝ) ^ (d - 2) := by
        have h2 : B₃ * u ^ 2 ≤ B₃ * K ^ 2 * (m : ℝ) := by
          have h2a : B₃ * u ^ 2 ≤ B₃ * (K ^ 2 * (m : ℝ)) := mul_le_mul_of_nonneg_left hu2 hB₃0
          have h2b : B₃ * (K ^ 2 * (m : ℝ)) = B₃ * K ^ 2 * (m : ℝ) := by ring
          linarith
        have h3 : B₂ * |u| ≤ B₂ * K * (m : ℝ) := by
          have h3a : B₂ * |u| ≤ B₂ * (K * Real.sqrt (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hu hB₂0
          have h3c : B₂ * (K * Real.sqrt (m : ℝ)) ≤ B₂ * (K * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqm (le_of_lt hK)) hB₂0
          have h3d : B₂ * (K * (m : ℝ)) = B₂ * K * (m : ℝ) := by ring
          linarith
        have h5 : B₃ * u ^ 2 + B₂ * |u| + C₀ ≤ (ε / 8) * (m : ℝ) ^ 2 := by
          have h5a : B₃ * u ^ 2 + B₂ * |u| + C₀
              ≤ B₃ * K ^ 2 * (m : ℝ) + B₂ * K * (m : ℝ) + C₀ * (m : ℝ) := by
            have h5a' : C₀ ≤ C₀ * (m : ℝ) := by
              have h5a'' : 1 ≤ (m : ℝ) := by exact_mod_cast hm1
              nlinarith
            linarith
          have h5b : B₃ * K ^ 2 * (m : ℝ) + B₂ * K * (m : ℝ) + C₀ * (m : ℝ) ≤ G * (m : ℝ) := by
            have h5b' : G * (m : ℝ) = Bψ * (m : ℝ) + B₃ * K ^ 2 * (m : ℝ)
                + B₂ * K * (m : ℝ) + C₀ * (m : ℝ) := by simp only [G]; ring
            rw [h5b']
            have h5b'' : 0 ≤ Bψ * (m : ℝ) := by positivity
            linarith
          have h5c : G * (m : ℝ) ≤ (ε / 8) * (m : ℝ) ^ 2 := by
            have h5c' : 8 * (G * (m : ℝ)) ≤ ε * (m : ℝ) * (m : ℝ) := by
              have h5c'' := mul_le_mul_of_nonneg_right hG8 (by positivity : (0 : ℝ) ≤ (m : ℝ))
              have h5c''' : 8 * G * (m : ℝ) = 8 * (G * (m : ℝ)) := by ring
              rw [h5c'''] at h5c''
              exact h5c''
            have h5d : (ε / 8) * (m : ℝ) ^ 2 = ε * (m : ℝ) * (m : ℝ) / 8 := by ring
            rw [h5d]
            linarith
          linarith
        have h6 : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 4) * (m : ℝ) ^ 2 := by
          have : d - 2 = (d - 4) + 2 := by omega
          conv_lhs => rw [this]
          exact pow_add _ _ _
        rw [h6]
        have h7 : (B₃ * u ^ 2 + B₂ * |u| + C₀) * (m : ℝ) ^ (d - 4)
            ≤ ((ε / 8) * (m : ℝ) ^ 2) * (m : ℝ) ^ (d - 4) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
        have h8 : ((ε / 8) * (m : ℝ) ^ 2) * (m : ℝ) ^ (d - 4)
            = (ε / 8) * ((m : ℝ) ^ (d - 4) * (m : ℝ) ^ 2) := by ring
        linarith
      have hψm : -(Bψ * (1 + u ^ 2) * (m : ℝ) ^ (d - 3))
          ≤ (R.derivative.eval r * u ^ 3 + S₁.derivative.eval r * u ^ 2
              + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).derivative.eval r * u
              + (sliceOne (MvPolynomial.homogeneousComponent (d - 3) f)).eval r)
            * (m : ℝ) ^ (d - 3) := by
        have h1 := hψ u
        have h2 := (abs_le.mp h1).1
        have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 3))
        linarith
      have hψm' : Bψ * (1 + u ^ 2) * (m : ℝ) ^ (d - 3)
          ≤ Bψ * (m : ℝ) ^ (d - 3) + Bψ * K ^ 2 * (m : ℝ) ^ (d - 2) := by
        have hψu : Bψ * (1 + u ^ 2) ≤ Bψ + Bψ * K ^ 2 * (m : ℝ) := by
          have h1 : 1 + u ^ 2 ≤ 1 + K ^ 2 * (m : ℝ) := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 hBψ
          have h3 : Bψ * (1 + K ^ 2 * (m : ℝ)) = Bψ + Bψ * K ^ 2 * (m : ℝ) := by ring
          rw [h3] at h2
          exact h2
        have h1 := mul_le_mul_of_nonneg_right hψu (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 3))
        have h2 : (Bψ + Bψ * K ^ 2 * (m : ℝ)) * (m : ℝ) ^ (d - 3)
            = Bψ * (m : ℝ) ^ (d - 3) + Bψ * K ^ 2 * ((m : ℝ) ^ (d - 3) * (m : ℝ)) := by ring
        rw [h2] at h1
        rw [hpm]
        exact h1
      have hlow : (ε / 8) * (m : ℝ) ^ (d - 2) ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
        set φv : ℝ := R.eval r * u ^ 2 + S₁.eval r * u
          + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).eval r
        set ψv : ℝ := R.derivative.eval r * u ^ 3 + S₁.derivative.eval r * u ^ 2
          + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).derivative.eval r * u
          + (sliceOne (MvPolynomial.homogeneousComponent (d - 3) f)).eval r
        set Ev : ℝ := B₅ * |u| ^ 4 + B₄ * |u| ^ 3 + B₃ * u ^ 2 + B₂ * |u| + C₀
        have s1 : ε * (m : ℝ) ^ (d - 2) ≤ φv * (m : ℝ) ^ (d - 2) :=
          mul_le_mul_of_nonneg_right (hφ u) (by positivity)
        have s2 : -(Bψ * (1 + u ^ 2) * (m : ℝ) ^ (d - 3)) ≤ ψv * (m : ℝ) ^ (d - 3) := hψm
        have s3 : Bψ * (1 + u ^ 2) * (m : ℝ) ^ (d - 3)
            ≤ Bψ * (m : ℝ) ^ (d - 3) + Bψ * K ^ 2 * (m : ℝ) ^ (d - 2) := hψm'
        have s4 : Bψ * K ^ 2 * (m : ℝ) ^ (d - 2) ≤ (ε / 4) * (m : ℝ) ^ (d - 2) :=
          mul_le_mul_of_nonneg_right hBψK (by positivity)
        have s5 : Bψ * (m : ℝ) ^ (d - 3) ≤ (ε / 8) * (m : ℝ) ^ (d - 2) := by
          have s5a : Bψ ≤ (ε / 8) * (m : ℝ) := by
            have s5a' : 8 * Bψ ≤ ε * (m : ℝ) := by
              have s5a'' : Bψ ≤ G := by
                simp only [G]
                have s5a''' : 0 ≤ B₃ * K ^ 2 := by positivity
                have s5a'''' : 0 ≤ B₂ * K := by positivity
                linarith
              linarith
            have s5a''''' : (ε / 8) * (m : ℝ) = ε * (m : ℝ) / 8 := by ring
            rw [s5a''''']
            linarith
          have s5b := mul_le_mul_of_nonneg_right s5a (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 3))
          have s5c : (ε / 8) * (m : ℝ) * (m : ℝ) ^ (d - 3)
              = (ε / 8) * ((m : ℝ) ^ (d - 3) * (m : ℝ)) := by ring
          rw [s5c] at s5b
          rw [← hpm] at s5b
          exact s5b
        have s6 : Ev * (m : ℝ) ^ (d - 4) ≤ (ε / 2) * (m : ℝ) ^ (d - 2) := by
          have s6a : Ev * (m : ℝ) ^ (d - 4)
              = B₅ * |u| ^ 4 * (m : ℝ) ^ (d - 4) + B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 4)
                + (B₃ * u ^ 2 + B₂ * |u| + C₀) * (m : ℝ) ^ (d - 4) := by simp only [Ev]; ring
          rw [s6a]
          linarith [hE1, hE2, hE3]
        have s7 : (ε / 8) * (m : ℝ) ^ (d - 2)
            ≤ φv * (m : ℝ) ^ (d - 2) + ψv * (m : ℝ) ^ (d - 3) - Ev * (m : ℝ) ^ (d - 4) := by
          linarith [s1, s2, s3, s4, s5, s6]
        exact le_trans s7 hrawm
      have h1 : (ε / 8) * (m : ℝ) ^ (d - 2) ≤ (N : ℝ) := le_trans hlow hfN
      have h2 : (m : ℝ) ^ (d - 2) ≤ 8 * (N : ℝ) / ε := by
        rw [le_div_iff₀ hε]; linarith
      have h3 : (m : ℝ) ≤ (8 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ)) := by
        have h3a : ((m : ℝ) ^ (d - 2)) ^ (1 / ((d - 2 : ℕ) : ℝ))
            ≤ (8 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
        have h3b : ((m : ℝ) ^ (d - 2)) ^ (1 / ((d - 2 : ℕ) : ℝ)) = (m : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have h3c : ((d - 2 : ℕ) : ℝ) * (1 / ((d - 2 : ℕ) : ℝ)) = 1 := by
            have h3d : ((d - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 2 ≠ 0)
            field_simp
          rw [h3c, Real.rpow_one]
        linarith
      have h4 : m ≤ Nat.floor ((8 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ))) := Nat.le_floor h3
      simp only [M]; omega
    · simp only [M]; omega
  have hsub : (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < K * Real.sqrt (z.1 : ℝ)) ⊆
      (Finset.Icc 0 M).biUnion (fun m =>
        ({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - K * Real.sqrt (m : ℝ)))
          (Nat.ceil (r * (m : ℝ) + K * Real.sqrt (m : ℝ)))) := by
    intro z hz
    have hmM := hmem z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hmM⟩, ?_⟩
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    have hlo : Nat.floor (r * (z.1 : ℝ) - K * Real.sqrt (z.1 : ℝ)) ≤ z.2 := by
      have h1 : r * (z.1 : ℝ) - K * Real.sqrt (z.1 : ℝ) ≤ (z.2 : ℝ) := by
        linarith [(abs_le.mp (le_of_lt hz2)).1]
      have h2 : Nat.floor (r * (z.1 : ℝ) - K * Real.sqrt (z.1 : ℝ)) ≤ Nat.floor (z.2 : ℝ) :=
        Nat.floor_mono h1
      have h3 : Nat.floor (z.2 : ℝ) = z.2 := by simp
      omega
    have hhi : z.2 ≤ Nat.ceil (r * (z.1 : ℝ) + K * Real.sqrt (z.1 : ℝ)) := by
      have h1 : (z.2 : ℝ) ≤ r * (z.1 : ℝ) + K * Real.sqrt (z.1 : ℝ) := by
        linarith [(abs_le.mp (le_of_lt hz2)).2]
      have h2 : (z.2 : ℝ) ≤ (Nat.ceil (r * (z.1 : ℝ) + K * Real.sqrt (z.1 : ℝ)) : ℝ) :=
        le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    exact ⟨rfl, hlo, hhi⟩
  have hcard : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < K * Real.sqrt (z.1 : ℝ))).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 0 M, (2 * K * Real.sqrt (m : ℝ) + 3) := by
    have h1a := Finset.card_biUnion_le (s := Finset.Icc 0 M)
      (t := fun m => ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - K * Real.sqrt (m : ℝ)))
        (Nat.ceil (r * (m : ℝ) + K * Real.sqrt (m : ℝ))))
    have h1b : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
        |(z.2 : ℝ) - r * (z.1 : ℝ)| < K * Real.sqrt (z.1 : ℝ))).card : ℝ)
        ≤ ((∑ m ∈ Finset.Icc 0 M, (({m} : Finset ℕ) ×ˢ Finset.Icc
            (Nat.floor (r * (m : ℝ) - K * Real.sqrt (m : ℝ)))
            (Nat.ceil (r * (m : ℝ) + K * Real.sqrt (m : ℝ)))).card : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) h1a
    refine le_trans h1b ?_
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro m _
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    have hUm : 0 ≤ K * Real.sqrt (m : ℝ) := by positivity
    have hcard' := card_Icc_strip_le (mul_nonneg hr0 (Nat.cast_nonneg m)) hUm
    have heq : 2 * (K * Real.sqrt (m : ℝ)) + 3 = 2 * K * Real.sqrt (m : ℝ) + 3 := by ring
    linarith
  have hsum : ∑ m ∈ Finset.Icc 0 M, (2 * K * Real.sqrt (m : ℝ) + 3)
      ≤ (2 * K + 3) * ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) + 1) := by
    have h1 : ∑ m ∈ Finset.Icc 0 M, (2 * K * Real.sqrt (m : ℝ) + 3)
        ≤ ∑ _m ∈ Finset.Icc 0 M, (2 * K * Real.sqrt ((M : ℝ) + 1) + 3) := by
      apply Finset.sum_le_sum
      intro m hm
      have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
      have h1a : Real.sqrt (m : ℝ) ≤ Real.sqrt ((M : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by linarith)
      have h1b : 0 ≤ 2 * K := by positivity
      have h1c := mul_le_mul_of_nonneg_left h1a h1b
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (Finset.Icc 0 M).card = M + 1 := by rw [Nat.card_Icc]; omega
    rw [h2] at h1
    push_cast at h1
    have h3 : 0 ≤ Real.sqrt ((M : ℝ) + 1) := Real.sqrt_nonneg _
    have h4 : 0 ≤ (M : ℝ) + 1 := by positivity
    have h5 : ((M : ℝ) + 1) * (2 * K * Real.sqrt ((M : ℝ) + 1) + 3)
        ≤ (2 * K + 3) * ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) + 1) := by
      have h5a : ((M : ℝ) + 1) * (2 * K * Real.sqrt ((M : ℝ) + 1) + 3)
          = 2 * K * ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) + 1) + 3 * ((M : ℝ) + 1) := by ring
      have h5b : (2 * K + 3) * ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) + 1)
          = 2 * K * ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) + 1)
            + 3 * (((M : ℝ) + 1) * Real.sqrt ((M : ℝ) + 1)) := by ring
      rw [h5a, h5b]
      have h5c : (M : ℝ) + 1 ≤ ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) + 1) := by
        have h5d : 1 ≤ Real.sqrt ((M : ℝ) + 1) :=
          Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ M + 1))
        have h5e := mul_le_mul_of_nonneg_left h5d h4
        linarith
      linarith
    linarith
  have hMle : (M : ℝ) + 1 ≤ C₁ * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (M : ℝ) ≤ (M₀ : ℝ) + (8 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ)) := by
      simp only [M]; push_cast
      have h2 : ((Nat.floor ((8 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ))) : ℕ) : ℝ)
          ≤ (8 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ)) := Nat.floor_le (by positivity)
      linarith
    have hNhalf : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have h2 : (8 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ))
        ≤ (1 + 8 / ε) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h2a : (8 * (N : ℝ) / ε) ^ (1 / ((d - 2 : ℕ) : ℝ))
          ≤ (max 1 (8 * (N : ℝ) / ε)) ^ (1 / ((d - 2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by positivity)
      have h2b : (max 1 (8 * (N : ℝ) / ε)) ^ (1 / ((d - 2 : ℕ) : ℝ))
          ≤ (max 1 (8 * (N : ℝ) / ε)) ^ (1 / 2 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
        have h2b' : (1 : ℝ) / ((d - 2 : ℕ) : ℝ) ≤ 1 / 2 := by
          have h2b'' : (2 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d - 2)
          exact one_div_le_one_div_of_le (by norm_num) h2b''
        exact h2b'
      have h2c : max 1 (8 * (N : ℝ) / ε) ≤ (1 + 8 / ε) * (N : ℝ) := by
        have h2c' : 8 * (N : ℝ) / ε = (8 / ε) * (N : ℝ) := by ring
        rw [max_le_iff]
        constructor
        · have h2c'' : 0 ≤ 8 / ε := by positivity
          have h2c''' : 1 ≤ (1 + 8 / ε) * (N : ℝ) := by
            have h2c'''' : (1 + 8 / ε) * (N : ℝ) = (N : ℝ) + (8 / ε) * (N : ℝ) := by ring
            rw [h2c'''']
            have h2c''''' : 0 ≤ (8 / ε) * (N : ℝ) := mul_nonneg h2c'' (by positivity)
            linarith
          exact h2c'''
        · rw [h2c']
          have h2c'' : 0 ≤ (N : ℝ) := by positivity
          nlinarith
      have h2d : (max 1 (8 * (N : ℝ) / ε)) ^ (1 / 2 : ℝ)
          ≤ ((1 + 8 / ε) * (N : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h2c (by positivity)
      have h2e : ((1 + 8 / ε) * (N : ℝ)) ^ (1 / 2 : ℝ)
          = (1 + 8 / ε) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
        Real.mul_rpow (by positivity) (by positivity)
      linarith
    have h3 : (M₀ : ℝ) + 1 ≤ ((M₀ : ℝ) + 1) * (N : ℝ) ^ (1 / 2 : ℝ) :=
      le_mul_of_one_le_right (by positivity) hNhalf
    simp only [C₁]
    linarith
  have hfin : (2 * K + 3) * ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) + 1)
      ≤ (2 * K + 3) * C₁ ^ (3 / 2 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) + 1) ≤ C₁ ^ (3 / 2 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
      have h1a : ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) + 1) = ((M : ℝ) + 1) ^ (3 / 2 : ℝ) := by
        have h1b : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
        rw [h1b, Real.rpow_add (by positivity), Real.rpow_one, Real.sqrt_eq_rpow]
      rw [h1a]
      have h1c : ((M : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ (C₁ * (N : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hMle (by positivity)
      have h1d : (C₁ * (N : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ)
          = C₁ ^ (3 / 2 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        have h1e : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]
          have h1f : (1 / 2 : ℝ) * (3 / 2 : ℝ) = 3 / 4 := by norm_num
          rw [h1f]
        rw [h1e]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * K + 3)
    linarith
  linarith

set_option maxHeartbeats 2000000 in

theorem strip_raw_d3_gen_pos (f : MvPolynomial (Fin 2) ℝ)
    {r : ℝ} {R S₁ : Polynomial ℝ} {ε : ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    (hd : 4 ≤ f.totalDegree) (α : ℝ)
    (hS₅ : ∃ S₅ : Polynomial ℝ, R = (Polynomial.X - Polynomial.C r) ^ 2 * S₅
      ∧ ∀ s ∈ Set.Icc (0 : ℝ) α, ε ≤ S₅.eval s) :
    ∃ (B₄ B₃ B₂ C₀ : ℝ), 0 ≤ B₄ ∧ 0 ≤ B₃ ∧ 0 ≤ B₂ ∧ 0 ≤ C₀ ∧
      ∀ m n : ℕ, 1 ≤ m → (n : ℝ) ≤ α * (m : ℝ) →
        (S₁.eval r * ((n : ℝ) - r * (m : ℝ))
          + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r)
            * (m : ℝ) ^ (f.totalDegree - 2)
          + (S₁.derivative.eval r * ((n : ℝ) - r * (m : ℝ)) ^ 2
              + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).derivative.eval r
                * ((n : ℝ) - r * (m : ℝ))
              + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 3) f)).eval r)
            * (m : ℝ) ^ (f.totalDegree - 3)
          + ε * ((n : ℝ) - r * (m : ℝ)) ^ 4 * (m : ℝ) ^ (f.totalDegree - 4)
          - (B₄ * |(n : ℝ) - r * (m : ℝ)| ^ 3
              + B₃ * ((n : ℝ) - r * (m : ℝ)) ^ 2 + B₂ * |(n : ℝ) - r * (m : ℝ)| + C₀)
            * (m : ℝ) ^ (f.totalDegree - 4)
        ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
  set d := f.totalDegree
  set P : ℕ → Polynomial ℝ := fun i => sliceOne (MvPolynomial.homogeneousComponent i f)
  set b₁ : ℝ := S₁.eval r
  set b₂ : ℝ := (P (d - 2)).eval r
  set b₃ : ℝ := (P (d - 3)).eval r
  set b₆ : ℝ := S₁.derivative.eval r
  set b₇ : ℝ := (P (d - 2)).derivative.eval r
  obtain ⟨S₅, hS₅eq, hS₅lb⟩ := hS₅
  have hBex : ∀ i, ∃ Bi : ℝ, 0 ≤ Bi ∧ ∀ s ∈ Set.Icc (0 : ℝ) α, |(P i).eval s| ≤ Bi := by
    intro i
    obtain ⟨Bi, hBi⟩ := isCompact_Icc.exists_bound_of_continuousOn (P i).continuous.continuousOn
    refine ⟨max Bi 0, le_max_right _ _, fun s hs => ?_⟩
    have h1 := hBi s hs
    have h2 : |(P i).eval s| ≤ Bi := by simpa [Real.norm_eq_abs] using h1
    exact le_trans h2 (le_max_left _ _)
  choose B hB0 hB using hBex
  obtain ⟨S₂, hS₂⟩ : ∃ S₂ : Polynomial ℝ, S₁ = (Polynomial.X - Polynomial.C r) * S₂ + Polynomial.C b₁ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ S₁ - Polynomial.C b₁ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [b₁])
    obtain ⟨S₂, hS₂⟩ := h1
    exact ⟨S₂, by linear_combination hS₂⟩
  obtain ⟨S₆, hS₆⟩ : ∃ S₆ : Polynomial ℝ, S₂ = (Polynomial.X - Polynomial.C r) * S₆ + Polynomial.C (S₂.eval r) := by
    have h1 : Polynomial.X - Polynomial.C r ∣ S₂ - Polynomial.C (S₂.eval r) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp)
    obtain ⟨S₆, hS₆⟩ := h1
    exact ⟨S₆, by linear_combination hS₆⟩
  obtain ⟨S₃, hS₃⟩ : ∃ S₃ : Polynomial ℝ, P (d - 2) = (Polynomial.X - Polynomial.C r) * S₃ + Polynomial.C b₂ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ P (d - 2) - Polynomial.C b₂ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [b₂])
    obtain ⟨S₃, hS₃⟩ := h1
    exact ⟨S₃, by linear_combination hS₃⟩
  obtain ⟨S₇, hS₇⟩ : ∃ S₇ : Polynomial ℝ, S₃ = (Polynomial.X - Polynomial.C r) * S₇ + Polynomial.C (S₃.eval r) := by
    have h1 : Polynomial.X - Polynomial.C r ∣ S₃ - Polynomial.C (S₃.eval r) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp)
    obtain ⟨S₇, hS₇⟩ := h1
    exact ⟨S₇, by linear_combination hS₇⟩
  obtain ⟨S₈, hS₈⟩ : ∃ S₈ : Polynomial ℝ, P (d - 3) = (Polynomial.X - Polynomial.C r) * S₈ + Polynomial.C b₃ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ P (d - 3) - Polynomial.C b₃ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [b₃])
    obtain ⟨S₈, hS₈⟩ := h1
    exact ⟨S₈, by linear_combination hS₈⟩
  have hb₆ : S₂.eval r = b₆ := by
    have h1 : S₁.derivative = S₂ + (Polynomial.X - Polynomial.C r) * S₂.derivative := by
      conv_lhs => rw [hS₂]
      simp [Polynomial.derivative_mul]
    simp only [b₆]
    rw [h1]
    simp
  have hb₇ : S₃.eval r = b₇ := by
    have h1 : (P (d - 2)).derivative = S₃ + (Polynomial.X - Polynomial.C r) * S₃.derivative := by
      conv_lhs => rw [hS₃]
      simp [Polynomial.derivative_mul]
    simp only [b₇]
    rw [h1]
    simp
  obtain ⟨B₄, hB₄0, hB₄⟩ := exists_bound_Icc S₆ α
  obtain ⟨B₃, hB₃0, hB₃⟩ := exists_bound_Icc S₇ α
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_bound_Icc S₈ α
  set C₀ : ℝ := ∑ i ∈ Finset.range (d - 3), B i
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg (fun i _ => hB0 i)
  refine ⟨B₄, B₃, B₂, C₀, hB₄0, hB₃0, hB₂0, hC₀, fun m n hm1 hmn => ?_⟩
  have hmp : (0 : ℝ) < (m : ℝ) := by positivity
  set s : ℝ := (n : ℝ) / (m : ℝ)
  have hs0 : 0 ≤ s := by positivity
  have hsα : s ≤ α := by simp only [s]; rw [div_le_iff₀ hmp]; linarith
  set u : ℝ := (n : ℝ) - r * (m : ℝ)
  set t : ℝ := s - r
  have ht_eq : t = u / (m : ℝ) := by simp only [t, s, u]; field_simp
  have hpm3 : (m : ℝ) ^ (d - 3) = (m : ℝ) ^ (d - 4) * (m : ℝ) := by
    have : d - 3 = (d - 4) + 1 := by omega
    conv_lhs => rw [this]
    exact pow_succ _ _
  have hpm2 : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 3) * (m : ℝ) := by
    have : d - 2 = (d - 3) + 1 := by omega
    conv_lhs => rw [this]
    exact pow_succ _ _
  have hsplit : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f
      = (m : ℝ) ^ d * (P d).eval s + (m : ℝ) ^ (d - 1) * (P (d - 1)).eval s
        + (m : ℝ) ^ (d - 2) * (P (d - 2)).eval s + (m : ℝ) ^ (d - 3) * (P (d - 3)).eval s
        + ∑ i ∈ Finset.range (d - 3), (m : ℝ) ^ i * (P i).eval s := by
    rw [eval_eq_sum_pow_mul_slice f m n (by omega)]
    have h1 : d + 1 = (d - 3) + 1 + 1 + 1 + 1 := by omega
    have h2 : (d - 3) + 1 = d - 2 := by omega
    have h3 : (d - 3) + 1 + 1 = d - 1 := by omega
    have h4 : (d - 3) + 1 + 1 + 1 = d := by omega
    conv_lhs => rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    simp only [h2, h3, h4, s, P]
    ring
  have hQterm : (m : ℝ) ^ d * (P d).eval s ≥ ε * u ^ 4 * (m : ℝ) ^ (d - 4) := by
    have hQ' : P d = (Polynomial.X - Polynomial.C r) ^ 2 * R := hQ
    have h1 : (P d).eval s = t ^ 2 * R.eval s := by rw [hQ']; simp [t]
    have h2 : R.eval s = t ^ 2 * S₅.eval s := by
      conv_lhs => rw [hS₅eq]
      simp [t]
    rw [h1, h2]
    have h3 : (m : ℝ) ^ d * (t ^ 2 * (t ^ 2 * S₅.eval s))
        = u ^ 4 * (m : ℝ) ^ (d - 4) * S₅.eval s := by
      have h1' : (m : ℝ) ^ d = (m : ℝ) ^ (d - 4) * (m : ℝ) ^ 4 := by
        have : d = (d - 4) + 4 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 4 ≠ 0 := by positivity
      field_simp
    rw [h3]
    have h4 : ε ≤ S₅.eval s := hS₅lb s ⟨hs0, hsα⟩
    have h5 : ε * u ^ 4 * (m : ℝ) ^ (d - 4) ≤ u ^ 4 * (m : ℝ) ^ (d - 4) * S₅.eval s := by
      have h5a : ε * u ^ 4 ≤ u ^ 4 * S₅.eval s := by
        have h5b : 0 ≤ u ^ 4 := by positivity
        have h5c := mul_le_mul_of_nonneg_left h4 h5b
        linarith
      have h5d := mul_le_mul_of_nonneg_right h5a (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 4))
      linarith
    linarith
  have hP1term : (m : ℝ) ^ (d - 1) * (P (d - 1)).eval s
      ≥ u * (m : ℝ) ^ (d - 2) * b₁ + u ^ 2 * (m : ℝ) ^ (d - 3) * b₆
        - B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 4) := by
    have hP1' : P (d - 1) = (Polynomial.X - Polynomial.C r) * S₁ := hP1
    have h1 : (P (d - 1)).eval s = t * S₁.eval s := by rw [hP1']; simp [t]
    have h2 : S₁.eval s = t ^ 2 * S₆.eval s + t * S₂.eval r + b₁ := by
      have h2a : S₂.eval s = t * S₆.eval s + S₂.eval r := by
        conv_lhs => rw [hS₆]
        simp [t]
      conv_lhs => rw [hS₂]
      have h2b : ((Polynomial.X - Polynomial.C r) * S₂ + Polynomial.C b₁).eval s
          = (s - r) * S₂.eval s + b₁ := by simp
      rw [h2b, h2a]
      simp only [t, b₁]
      ring
    rw [h1, h2]
    have h3a : (m : ℝ) ^ (d - 1) * t ^ 3 * S₆.eval s = u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval s := by
      have h1' : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 4) * (m : ℝ) ^ 3 := by
        have : d - 1 = (d - 4) + 3 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 3 ≠ 0 := by positivity
      field_simp
    have h3b : (m : ℝ) ^ (d - 1) * t ^ 2 * S₂.eval r = u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval r := by
      have h1' : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 3) * (m : ℝ) ^ 2 := by
        have : d - 1 = (d - 3) + 2 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    have h3c : (m : ℝ) ^ (d - 1) * t * b₁ = u * (m : ℝ) ^ (d - 2) * b₁ := by
      have h1' : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 2) * (m : ℝ) := by
        have : d - 1 = (d - 2) + 1 := by omega
        conv_lhs => rw [this]
        exact pow_succ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ≠ 0 := ne_of_gt hmp
      field_simp
    have h3 : (m : ℝ) ^ (d - 1) * (t * (t ^ 2 * S₆.eval s + t * S₂.eval r + b₁))
        = u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval s + u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval r
          + u * (m : ℝ) ^ (d - 2) * b₁ := by
      calc (m : ℝ) ^ (d - 1) * (t * (t ^ 2 * S₆.eval s + t * S₂.eval r + b₁))
          = (m : ℝ) ^ (d - 1) * t ^ 3 * S₆.eval s + (m : ℝ) ^ (d - 1) * t ^ 2 * S₂.eval r
            + (m : ℝ) ^ (d - 1) * t * b₁ := by ring
        _ = u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval s + u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval r
            + u * (m : ℝ) ^ (d - 2) * b₁ := by rw [h3a, h3b, h3c]
    rw [h3, hb₆]
    have h4 : u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval s ≥ -B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 4) := by
      have h4a : |S₆.eval s| ≤ B₄ := hB₄ s ⟨hs0, hsα⟩
      have h4b : |u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval s|
          = |u| ^ 3 * (m : ℝ) ^ (d - 4) * |S₆.eval s| := by
        have h4c : |(m : ℝ) ^ (d - 4)| = (m : ℝ) ^ (d - 4) := abs_of_nonneg (by positivity)
        rw [abs_mul, abs_mul, abs_pow, h4c]
      have h4d : |u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval s| ≤ B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 4) := by
        rw [h4b]
        have h4e : 0 ≤ |u| ^ 3 * (m : ℝ) ^ (d - 4) := by positivity
        have h4f := mul_le_mul_of_nonneg_left h4a h4e
        linarith
      have h4g := (abs_le.mp h4d).1
      linarith
    linarith
  have hP2term : (m : ℝ) ^ (d - 2) * (P (d - 2)).eval s
      ≥ (m : ℝ) ^ (d - 2) * b₂ + u * (m : ℝ) ^ (d - 3) * b₇
        - B₃ * u ^ 2 * (m : ℝ) ^ (d - 4) := by
    have h1 : (P (d - 2)).eval s = t ^ 2 * S₇.eval s + t * S₃.eval r + b₂ := by
      have h1a : S₃.eval s = t * S₇.eval s + S₃.eval r := by
        conv_lhs => rw [hS₇]
        simp [t]
      conv_lhs => rw [hS₃]
      have h1b : ((Polynomial.X - Polynomial.C r) * S₃ + Polynomial.C b₂).eval s
          = (s - r) * S₃.eval s + b₂ := by simp
      rw [h1b, h1a]
      simp only [t, b₂]
      ring
    rw [h1]
    have h2a : (m : ℝ) ^ (d - 2) * t ^ 2 * S₇.eval s = u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval s := by
      have h1' : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 4) * (m : ℝ) ^ 2 := by
        have : d - 2 = (d - 4) + 2 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    have h2b : (m : ℝ) ^ (d - 2) * t * S₃.eval r = u * (m : ℝ) ^ (d - 3) * S₃.eval r := by
      rw [hpm2, ht_eq]
      have h2' : (m : ℝ) ≠ 0 := ne_of_gt hmp
      field_simp
    have h2 : (m : ℝ) ^ (d - 2) * (t ^ 2 * S₇.eval s + t * S₃.eval r + b₂)
        = u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval s + u * (m : ℝ) ^ (d - 3) * S₃.eval r
          + (m : ℝ) ^ (d - 2) * b₂ := by
      calc (m : ℝ) ^ (d - 2) * (t ^ 2 * S₇.eval s + t * S₃.eval r + b₂)
          = (m : ℝ) ^ (d - 2) * t ^ 2 * S₇.eval s + (m : ℝ) ^ (d - 2) * t * S₃.eval r
            + (m : ℝ) ^ (d - 2) * b₂ := by ring
        _ = u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval s + u * (m : ℝ) ^ (d - 3) * S₃.eval r
            + (m : ℝ) ^ (d - 2) * b₂ := by rw [h2a, h2b]
    rw [h2, hb₇]
    have h3 : u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval s ≥ -B₃ * u ^ 2 * (m : ℝ) ^ (d - 4) := by
      have h3a : |S₇.eval s| ≤ B₃ := hB₃ s ⟨hs0, hsα⟩
      have h3b : |u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval s|
          = u ^ 2 * (m : ℝ) ^ (d - 4) * |S₇.eval s| := by
        have h3c : |(m : ℝ) ^ (d - 4)| = (m : ℝ) ^ (d - 4) := abs_of_nonneg (by positivity)
        have h3d : |u ^ 2| = u ^ 2 := by rw [abs_pow, sq_abs]
        rw [abs_mul, abs_mul, h3d, h3c]
      have h3e : |u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval s| ≤ B₃ * u ^ 2 * (m : ℝ) ^ (d - 4) := by
        rw [h3b]
        have h3f : 0 ≤ u ^ 2 * (m : ℝ) ^ (d - 4) := by positivity
        have h3g := mul_le_mul_of_nonneg_left h3a h3f
        linarith
      have h3h := (abs_le.mp h3e).1
      linarith
    linarith
  have hP3term : (m : ℝ) ^ (d - 3) * (P (d - 3)).eval s
      ≥ (m : ℝ) ^ (d - 3) * b₃ - B₂ * |u| * (m : ℝ) ^ (d - 4) := by
    have h1 : (P (d - 3)).eval s = t * S₈.eval s + b₃ := by
      conv_lhs => rw [hS₈]
      simp [t, b₃]
    rw [h1]
    have h2 : (m : ℝ) ^ (d - 3) * (t * S₈.eval s + b₃)
        = u * (m : ℝ) ^ (d - 4) * S₈.eval s + (m : ℝ) ^ (d - 3) * b₃ := by
      rw [hpm3, ht_eq]
      have h2b : (m : ℝ) ≠ 0 := ne_of_gt hmp
      field_simp
    rw [h2]
    have h3 : u * (m : ℝ) ^ (d - 4) * S₈.eval s ≥ -B₂ * |u| * (m : ℝ) ^ (d - 4) := by
      have h3a : |S₈.eval s| ≤ B₂ := hB₂ s ⟨hs0, hsα⟩
      have h3b : |u * (m : ℝ) ^ (d - 4) * S₈.eval s| = |u| * (m : ℝ) ^ (d - 4) * |S₈.eval s| := by
        have h3c : |(m : ℝ) ^ (d - 4)| = (m : ℝ) ^ (d - 4) := abs_of_nonneg (by positivity)
        rw [abs_mul, abs_mul, h3c]
      have h3d : |u * (m : ℝ) ^ (d - 4) * S₈.eval s| ≤ B₂ * |u| * (m : ℝ) ^ (d - 4) := by
        rw [h3b]
        have h3e : 0 ≤ |u| * (m : ℝ) ^ (d - 4) := by positivity
        have h3f := mul_le_mul_of_nonneg_left h3a h3e
        linarith
      have h3g := (abs_le.mp h3d).1
      linarith
    linarith
  have hlow : -(C₀ * (m : ℝ) ^ (d - 4))
      ≤ ∑ i ∈ Finset.range (d - 3), (m : ℝ) ^ i * (P i).eval s := by
    have h1 : |∑ i ∈ Finset.range (d - 3), (m : ℝ) ^ i * (P i).eval s|
        ≤ ∑ i ∈ Finset.range (d - 3), |(m : ℝ) ^ i * (P i).eval s| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i ∈ Finset.range (d - 3), |(m : ℝ) ^ i * (P i).eval s| ≤ C₀ * (m : ℝ) ^ (d - 4) := by
      simp only [C₀]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ d - 4 := by have := Finset.mem_range.mp hi; omega
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have h3 : |(P i).eval s| ≤ B i := hB i s ⟨hs0, hsα⟩
      have h4 : (m : ℝ) ^ i ≤ (m : ℝ) ^ (d - 4) :=
        pow_le_pow_right₀ (by exact_mod_cast hm1) hi'
      calc (m : ℝ) ^ i * |(P i).eval s| ≤ (m : ℝ) ^ i * B i :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ (m : ℝ) ^ (d - 4) * B i := mul_le_mul_of_nonneg_right h4 (hB0 i)
        _ = B i * (m : ℝ) ^ (d - 4) := by ring
    have h3 := (abs_le.mp (le_trans h1 h2)).1
    linarith
  have hcomb1 : (S₁.eval r * u + (P (d - 2)).eval r) * (m : ℝ) ^ (d - 2)
      = u * (m : ℝ) ^ (d - 2) * b₁ + (m : ℝ) ^ (d - 2) * b₂ := by
    simp only [b₁, b₂]
    ring
  have hcomb2 : (S₁.derivative.eval r * u ^ 2 + (P (d - 2)).derivative.eval r * u
      + (P (d - 3)).eval r) * (m : ℝ) ^ (d - 3)
      = u ^ 2 * (m : ℝ) ^ (d - 3) * b₆ + u * (m : ℝ) ^ (d - 3) * b₇
        + (m : ℝ) ^ (d - 3) * b₃ := by
    simp only [b₆, b₇, b₃]
    ring
  have hcomb3 : (B₄ * |u| ^ 3 + B₃ * u ^ 2 + B₂ * |u| + C₀) * (m : ℝ) ^ (d - 4)
      = B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 4) + B₃ * u ^ 2 * (m : ℝ) ^ (d - 4)
        + B₂ * |u| * (m : ℝ) ^ (d - 4) + C₀ * (m : ℝ) ^ (d - 4) := by ring
  linarith [hsplit, hQterm, hP1term, hP2term, hP3term, hlow, hcomb1, hcomb2, hcomb3]

set_option maxHeartbeats 4000000 in

theorem strip_card_le_d3_disc {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 5 ≤ f.totalDegree)
    {r : ℝ} (hr0 : 0 ≤ r) {R S₁ : Polynomial ℝ} {ε c₀ Bp Bq : ℝ}
    (hε : 0 < ε) (hc₀ : 0 < c₀) (hBp : 0 ≤ Bp) (hBq : 0 ≤ Bq)
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    (hS₅ : ∃ S₅ : Polynomial ℝ, R = (Polynomial.X - Polynomial.C r) ^ 2 * S₅
      ∧ ∀ s ∈ Set.Icc (0 : ℝ) α, ε ≤ S₅.eval s)
    (hS₁ : S₁.eval r = 0)
    (hP₂ : (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r = c₀)
    (hP₂' : |(sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).derivative.eval r|
      ≤ Bp)
    (hP₃ : |(sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 3) f)).eval r| ≤ Bq)
    (hdisc : 0 ≤ S₁.derivative.eval r ∨ 4 * (S₁.derivative.eval r) ^ 2 ≤ c₀ * ε) :
    ∃ (δ K : ℝ), 0 < δ ∧ 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
        ≤ K * (N : ℝ) ^ (2 / 3 : ℝ) := by
  set d := f.totalDegree
  obtain ⟨B₄, B₃, B₂, C₀, hB₄0, hB₃0, hB₂0, hC₀0, hraw⟩ :=
    strip_raw_d3_gen_pos f hQ hP1 (by omega) α hS₅
  set δ : ℝ := min 1 (c₀ / (16 * (Bp + B₃ + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδB : Bp * δ + B₃ * δ ^ 2 ≤ c₀ / 8 := by
    have h1 : δ ≤ c₀ / (16 * (Bp + B₃ + 1)) := min_le_right _ _
    have h2 : Bp * δ ≤ c₀ / 16 := by
      have h2a : Bp * δ ≤ Bp * (c₀ / (16 * (Bp + B₃ + 1))) :=
        mul_le_mul_of_nonneg_left h1 hBp
      have h2b : Bp * (c₀ / (16 * (Bp + B₃ + 1))) ≤ c₀ / 16 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have h2c : 0 ≤ c₀ := le_of_lt hc₀
        nlinarith
      linarith
    have h3 : B₃ * δ ^ 2 ≤ c₀ / 16 := by
      have h3a : δ ^ 2 ≤ δ := by
        have h3b : δ ^ 2 = δ * δ := by ring
        rw [h3b]
        have h3c : 0 ≤ δ := le_of_lt hδ
        nlinarith
      have h3d : B₃ * δ ^ 2 ≤ B₃ * δ := mul_le_mul_of_nonneg_left h3a hB₃0
      have h3e : B₃ * δ ≤ B₃ * (c₀ / (16 * (Bp + B₃ + 1))) :=
        mul_le_mul_of_nonneg_left h1 hB₃0
      have h3f : B₃ * (c₀ / (16 * (Bp + B₃ + 1))) ≤ c₀ / 16 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have h3g : 0 ≤ c₀ := le_of_lt hc₀
        nlinarith
      linarith
    linarith
  set η₀ : ℝ := 2 * B₄ / ε
  have hη₀ : 0 ≤ η₀ := by positivity
  set G : ℝ := Bq + B₂ + B₄ * η₀ ^ 3 + C₀
  have hG0 : 0 ≤ G := by positivity
  set X : ℝ := max 1 (8 * G / c₀)
  have hX1 : 1 ≤ X := le_max_left _ _
  have hXa : 8 * G / c₀ ≤ X := le_max_right _ _
  set M₀ : ℕ := Nat.ceil X + 1
  have hM₀1 : 1 ≤ M₀ := by simp only [M₀]; omega
  set C₁ : ℝ := (M₀ : ℝ) + 1 + (1 + 4 / c₀) ^ (1 / ((d - 2 : ℕ) : ℝ))
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨δ, (2 * δ + 3) * C₁ ^ 2, hδ, by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set M : ℕ := M₀ + Nat.floor ((4 * (N : ℝ) / c₀) ^ (1 / ((d - 2 : ℕ) : ℝ)))
  have hmem : ∀ z ∈ (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ)), z.1 ≤ M := by
    intro z hz
    obtain ⟨hzL, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzL
    obtain ⟨hzSec, hzf⟩ := sectorInv_spec f hbij k
    have hkN : (k : ℝ) ≤ (N : ℝ) := by
      have : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact_mod_cast this
    set m : ℕ := (sectorInv f hbij k).1
    set n : ℕ := (sectorInv f hbij k).2
    have hmn : (n : ℝ) ≤ α * (m : ℝ) := hzSec
    have hstrip : |(n : ℝ) - r * (m : ℝ)| < δ * (m : ℝ) := hzS
    have hfN : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f ≤ (N : ℝ) := by rw [hzf]; exact hkN
    by_cases hM₀m : M₀ ≤ m
    · have hm1 : 1 ≤ m := le_trans hM₀1 hM₀m
      have hrawm := hraw m n hm1 hmn
      have hmp : (0 : ℝ) < (m : ℝ) := by positivity
      set u : ℝ := (n : ℝ) - r * (m : ℝ)
      have hu : |u| ≤ δ * (m : ℝ) := le_of_lt hstrip
      have hpm3 : (m : ℝ) ^ (d - 3) = (m : ℝ) ^ (d - 4) * (m : ℝ) := by
        have : d - 3 = (d - 4) + 1 := by omega
        conv_lhs => rw [this]
        exact pow_succ _ _
      have hpm2 : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 3) * (m : ℝ) := by
        have : d - 2 = (d - 3) + 1 := by omega
        conv_lhs => rw [this]
        exact pow_succ _ _
      have hXm : X ≤ (m : ℝ) := by
        have h1 : X ≤ (Nat.ceil X : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil X : ℝ) + 1 = (M₀ : ℝ) := by simp only [M₀]; push_cast; ring
        have h3 : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM₀m
        linarith
      set P₂p : Polynomial ℝ := sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)
      set P₃p : Polynomial ℝ := sliceOne (MvPolynomial.homogeneousComponent (d - 3) f)
      set S₁p : ℝ := S₁.derivative.eval r
      have hA : c₀ * (m : ℝ) ^ (d - 2) ≤ (S₁.eval r * u + P₂p.eval r) * (m : ℝ) ^ (d - 2) := by
        rw [hS₁, hP₂]; linarith
      have hψ : -(|S₁p| * u ^ 2 + Bp * |u| + Bq) * (m : ℝ) ^ (d - 3)
          ≤ (S₁p * u ^ 2 + P₂p.derivative.eval r * u + P₃p.eval r) * (m : ℝ) ^ (d - 3) := by
        have h1 : -(|S₁p| * u ^ 2 + Bp * |u| + Bq)
            ≤ S₁p * u ^ 2 + P₂p.derivative.eval r * u + P₃p.eval r := by
          have h1a : -(|S₁p| * u ^ 2) ≤ S₁p * u ^ 2 := by
            have h1a' : |S₁p * u ^ 2| = |S₁p| * u ^ 2 := by rw [abs_mul, abs_pow, sq_abs]
            have h1a'' := neg_abs_le (S₁p * u ^ 2)
            linarith
          have h1b : -(Bp * |u|) ≤ P₂p.derivative.eval r * u := by
            have h1b' : |P₂p.derivative.eval r * u| ≤ Bp * |u| := by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right hP₂' (abs_nonneg u)
            have h1b'' := neg_abs_le (P₂p.derivative.eval r * u)
            linarith
          have h1c : -Bq ≤ P₃p.eval r := by
            have h1c' := neg_abs_le (P₃p.eval r)
            linarith
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 3))
        linarith
      have hCneg : ¬ 0 ≤ S₁p →
          (|S₁p| * u ^ 2 * (m : ℝ) ^ (d - 3) - (c₀ / 2) * (m : ℝ) ^ (d - 2)
            ≤ (ε / 2) * u ^ 4 * (m : ℝ) ^ (d - 4)) := by
        intro hSneg
        have hD' : 4 * (S₁.derivative.eval r) ^ 2 ≤ c₀ * ε := by
          rcases hdisc with h1 | h2
          · exact absurd h1 hSneg
          · exact h2
        by_cases h1 : 2 * |S₁p| * (m : ℝ) ≤ ε * u ^ 2
        · have h1a : |S₁p| * u ^ 2 * (m : ℝ) ^ (d - 3)
              ≤ (ε / 2) * u ^ 4 * (m : ℝ) ^ (d - 4) := by
            have h1b : |S₁p| * u ^ 2 * (m : ℝ) ^ (d - 3)
                = (m : ℝ) ^ (d - 4) * (|S₁p| * u ^ 2 * (m : ℝ)) := by rw [hpm3]; ring
            rw [h1b]
            have h1c : (ε / 2) * u ^ 4 * (m : ℝ) ^ (d - 4)
                = (m : ℝ) ^ (d - 4) * ((ε / 2) * u ^ 4) := by ring
            rw [h1c]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have h1d : |S₁p| * u ^ 2 * (m : ℝ) = (2 * |S₁p| * (m : ℝ)) * u ^ 2 / 2 := by ring
            rw [h1d]
            have h1e : (2 * |S₁p| * (m : ℝ)) * u ^ 2 ≤ (ε * u ^ 2) * u ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg u)
            have h1f : (ε * u ^ 2) * u ^ 2 = ε * u ^ 4 := by ring
            rw [h1f] at h1e
            linarith
          have h1b : 0 ≤ (c₀ / 2) * (m : ℝ) ^ (d - 2) := by positivity
          linarith
        · have h1a : |S₁p| * u ^ 2 * (m : ℝ) ^ (d - 3) ≤ (c₀ / 2) * (m : ℝ) ^ (d - 2) := by
            have h1b : ε * u ^ 2 < 2 * |S₁p| * (m : ℝ) := not_le.mp h1
            have h1c : |S₁p| * u ^ 2 * (m : ℝ) ^ (d - 3)
                = (m : ℝ) ^ (d - 2) * (|S₁p| * u ^ 2 / (m : ℝ)) := by
              rw [hpm2]
              have h1c' : (m : ℝ) ≠ 0 := ne_of_gt hmp
              field_simp
            rw [h1c]
            have h1d : |S₁p| * u ^ 2 / (m : ℝ) ≤ c₀ / 2 := by
              have h1d' : |S₁p| * u ^ 2 / (m : ℝ) ≤ 2 * |S₁p| ^ 2 / ε := by
                rw [div_le_div_iff₀ hmp hε]
                have h1d'' : |S₁p| * (ε * u ^ 2)
                    ≤ |S₁p| * (2 * |S₁p| * (m : ℝ)) :=
                  mul_le_mul_of_nonneg_left (le_of_lt h1b) (abs_nonneg _)
                linarith
              have h1e : 2 * |S₁p| ^ 2 / ε ≤ c₀ / 2 := by
                rw [div_le_div_iff₀ hε (by norm_num)]
                have h1e' : |S₁p| ^ 2 = (S₁.derivative.eval r) ^ 2 := sq_abs _
                rw [h1e']
                linarith [hD']
              linarith
            have h1f := mul_le_mul_of_nonneg_left h1d (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 2))
            have h1g : (m : ℝ) ^ (d - 2) * (c₀ / 2) = c₀ / 2 * (m : ℝ) ^ (d - 2) := by ring
            rw [h1g] at h1f
            exact h1f
          have h1c : 0 ≤ (ε / 2) * u ^ 4 * (m : ℝ) ^ (d - 4) := by positivity
          linarith
      have hD : B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 4) - B₄ * η₀ ^ 3 * (m : ℝ) ^ (d - 4)
          ≤ (ε / 2) * u ^ 4 * (m : ℝ) ^ (d - 4) := by
        by_cases h1 : B₄ ≤ (ε / 2) * |u|
        · have h1a : B₄ * |u| ^ 3 ≤ (ε / 2) * u ^ 4 := by
            have h1a' : u ^ 4 = |u| ^ 4 := by
              rw [← abs_of_nonneg (by positivity : (0 : ℝ) ≤ u ^ 4), abs_pow]
            rw [h1a']
            have h1a'' : B₄ * |u| ^ 3 ≤ (ε / 2) * |u| * |u| ^ 3 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
            have h1a''' : (ε / 2) * |u| * |u| ^ 3 = (ε / 2) * |u| ^ 4 := by ring
            rw [h1a'''] at h1a''
            exact h1a''
          have h1b := mul_le_mul_of_nonneg_right h1a (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 4))
          have h1c : 0 ≤ B₄ * η₀ ^ 3 * (m : ℝ) ^ (d - 4) := by positivity
          linarith
        · have h1a : |u| ≤ η₀ := by
            have h1a' : |u| < 2 * B₄ / ε := by
              rw [lt_div_iff₀ hε]
              have h1a'' : (ε / 2) * |u| < B₄ := not_le.mp h1
              linarith
            simp only [η₀]
            linarith
          have h1b : B₄ * |u| ^ 3 ≤ B₄ * η₀ ^ 3 := by
            have h1b' : |u| ^ 3 ≤ η₀ ^ 3 := pow_le_pow_left₀ (abs_nonneg u) h1a 3
            exact mul_le_mul_of_nonneg_left h1b' hB₄0
          have h1c := mul_le_mul_of_nonneg_right h1b (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 4))
          have h1d : 0 ≤ (ε / 2) * u ^ 4 * (m : ℝ) ^ (d - 4) := by positivity
          linarith
      have hE1 : Bp * |u| * (m : ℝ) ^ (d - 3) ≤ Bp * δ * (m : ℝ) ^ (d - 2) := by
        have h1 : Bp * |u| ≤ Bp * (δ * (m : ℝ)) := mul_le_mul_of_nonneg_left hu hBp
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 3))
        have h3 : Bp * δ * (m : ℝ) ^ (d - 2) = Bp * (δ * (m : ℝ)) * (m : ℝ) ^ (d - 3) := by
          rw [hpm2]; ring
        linarith
      have hE2 : B₃ * u ^ 2 * (m : ℝ) ^ (d - 4) ≤ B₃ * δ ^ 2 * (m : ℝ) ^ (d - 2) := by
        have h1 : u ^ 2 ≤ δ ^ 2 * (m : ℝ) ^ 2 := by
          have h1a : |u| ^ 2 ≤ (δ * (m : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
          have h1b : (δ * (m : ℝ)) ^ 2 = δ ^ 2 * (m : ℝ) ^ 2 := by ring
          rw [sq_abs] at h1a
          linarith
        have h2 : B₃ * u ^ 2 ≤ B₃ * (δ ^ 2 * (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h1 hB₃0
        have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 4))
        have h4 : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 4) * (m : ℝ) ^ 2 := by
          have : d - 2 = (d - 4) + 2 := by omega
          conv_lhs => rw [this]
          exact pow_add _ _ _
        rw [h4]
        linarith
      have hE3 : (Bq + B₂ + C₀) * (m : ℝ) ^ (d - 3) + B₄ * η₀ ^ 3 * (m : ℝ) ^ (d - 4)
          ≤ G * (m : ℝ) ^ (d - 3) := by
        have h1 : (m : ℝ) ^ (d - 4) ≤ (m : ℝ) ^ (d - 3) := by
          rw [hpm3]
          have h1a : 1 ≤ (m : ℝ) := by exact_mod_cast hm1
          have h1b := mul_le_mul_of_nonneg_left h1a (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 4))
          linarith
        have h2 : B₄ * η₀ ^ 3 * (m : ℝ) ^ (d - 4) ≤ B₄ * η₀ ^ 3 * (m : ℝ) ^ (d - 3) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : G * (m : ℝ) ^ (d - 3)
            = (Bq + B₂ + C₀) * (m : ℝ) ^ (d - 3) + B₄ * η₀ ^ 3 * (m : ℝ) ^ (d - 3) := by
          simp only [G]; ring
        linarith
      have hGm : G * (m : ℝ) ^ (d - 3) ≤ (c₀ / 8) * (m : ℝ) ^ (d - 2) := by
        have h1 : G ≤ (c₀ / 8) * (m : ℝ) := by
          have h1a : 8 * G ≤ c₀ * (m : ℝ) := by
            have h1a' := mul_le_mul_of_nonneg_right (le_trans hXa hXm) (le_of_lt hc₀)
            have h1a'' : 8 * G / c₀ * c₀ = 8 * G := div_mul_cancel₀ _ (ne_of_gt hc₀)
            rw [h1a''] at h1a'
            have h1a''' : (m : ℝ) * c₀ = c₀ * (m : ℝ) := mul_comm _ _
            rw [h1a'''] at h1a'
            exact h1a'
          have h1b : (c₀ / 8) * (m : ℝ) = c₀ * (m : ℝ) / 8 := by ring
          rw [h1b]
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 3))
        have h3 : (c₀ / 8) * (m : ℝ) ^ (d - 2) = (c₀ / 8) * (m : ℝ) * (m : ℝ) ^ (d - 3) := by
          rw [hpm2]; ring
        linarith
      set φv : ℝ := S₁.eval r * u + P₂p.eval r
      set ψv : ℝ := S₁p * u ^ 2 + P₂p.derivative.eval r * u + P₃p.eval r
      set Ev : ℝ := B₄ * |u| ^ 3 + B₃ * u ^ 2 + B₂ * |u| + C₀
      have s1 : c₀ * (m : ℝ) ^ (d - 2) ≤ φv * (m : ℝ) ^ (d - 2) := hA
      have s2 : -(|S₁p| * u ^ 2) * (m : ℝ) ^ (d - 3) - (Bp * |u|) * (m : ℝ) ^ (d - 3)
          - Bq * (m : ℝ) ^ (d - 3) ≤ ψv * (m : ℝ) ^ (d - 3) := by
        have s2b : -(|S₁p| * u ^ 2) * (m : ℝ) ^ (d - 3) - (Bp * |u|) * (m : ℝ) ^ (d - 3)
            - Bq * (m : ℝ) ^ (d - 3)
            = -(|S₁p| * u ^ 2 + Bp * |u| + Bq) * (m : ℝ) ^ (d - 3) := by ring
        rw [s2b]
        exact hψ
      have s3 : 0 ≤ S₁p ∨ (¬ 0 ≤ S₁p ∧
          (|S₁p| * u ^ 2 * (m : ℝ) ^ (d - 3) - (c₀ / 2) * (m : ℝ) ^ (d - 2)
            ≤ (ε / 2) * u ^ 4 * (m : ℝ) ^ (d - 4))) := by
        by_cases hS : 0 ≤ S₁p
        · exact Or.inl hS
        · exact Or.inr ⟨hS, hCneg hS⟩
      have s4 : B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 4) - B₄ * η₀ ^ 3 * (m : ℝ) ^ (d - 4)
          ≤ (ε / 2) * u ^ 4 * (m : ℝ) ^ (d - 4) := hD
      have s5 : Ev * (m : ℝ) ^ (d - 4)
          = B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 4) + B₃ * u ^ 2 * (m : ℝ) ^ (d - 4)
            + (B₂ * |u| + C₀) * (m : ℝ) ^ (d - 4) := by simp only [Ev]; ring
      have s6 : (B₂ * |u| + C₀) * (m : ℝ) ^ (d - 4)
          ≤ (B₂ + C₀) * (m : ℝ) ^ (d - 3) := by
        have s6a : B₂ * |u| ≤ B₂ * (δ * (m : ℝ)) := mul_le_mul_of_nonneg_left hu hB₂0
        have s6b : B₂ * |u| * (m : ℝ) ^ (d - 4) ≤ B₂ * (δ * (m : ℝ)) * (m : ℝ) ^ (d - 4) :=
          mul_le_mul_of_nonneg_right s6a (by positivity)
        have s6c : B₂ * (δ * (m : ℝ)) * (m : ℝ) ^ (d - 4) ≤ B₂ * (m : ℝ) ^ (d - 3) := by
          rw [hpm3]
          have s6c' : B₂ * (δ * (m : ℝ)) * (m : ℝ) ^ (d - 4)
              = B₂ * δ * ((m : ℝ) ^ (d - 4) * (m : ℝ)) := by ring
          rw [s6c']
          have s6c'' : B₂ * δ ≤ B₂ := mul_le_of_le_one_right hB₂0 hδ1
          exact mul_le_mul_of_nonneg_right s6c'' (by positivity)
        have s6d : C₀ * (m : ℝ) ^ (d - 4) ≤ C₀ * (m : ℝ) ^ (d - 3) := by
          rw [hpm3]
          have s6d' : (m : ℝ) ^ (d - 4) ≤ (m : ℝ) ^ (d - 4) * (m : ℝ) := by
            have s6d'' : 1 ≤ (m : ℝ) := by exact_mod_cast hm1
            have s6d''' := mul_le_mul_of_nonneg_left s6d''
              (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 4))
            linarith
          exact mul_le_mul_of_nonneg_left s6d' (by positivity)
        rw [add_mul, add_mul]
        linarith
      have s2pos : S₁p * u ^ 2 * (m : ℝ) ^ (d - 3) - (Bp * |u|) * (m : ℝ) ^ (d - 3)
          - Bq * (m : ℝ) ^ (d - 3) ≤ ψv * (m : ℝ) ^ (d - 3) := by
        have s2pa : S₁p * u ^ 2 * (m : ℝ) ^ (d - 3) - (Bp * |u|) * (m : ℝ) ^ (d - 3)
            - Bq * (m : ℝ) ^ (d - 3)
            = (S₁p * u ^ 2 - Bp * |u| - Bq) * (m : ℝ) ^ (d - 3) := by ring
        rw [s2pa]
        have s2pb : S₁p * u ^ 2 - Bp * |u| - Bq
            ≤ S₁p * u ^ 2 + P₂p.derivative.eval r * u + P₃p.eval r := by
          have s2pc : -(Bp * |u|) ≤ P₂p.derivative.eval r * u := by
            have s2pc' : |P₂p.derivative.eval r * u| ≤ Bp * |u| := by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right hP₂' (abs_nonneg u)
            have s2pc'' := neg_abs_le (P₂p.derivative.eval r * u)
            linarith
          have s2pd : -Bq ≤ P₃p.eval r := by
            have s2pd' := neg_abs_le (P₃p.eval r)
            linarith
          linarith
        exact mul_le_mul_of_nonneg_right s2pb (by positivity)
      have s6' : (B₂ * |u|) * (m : ℝ) ^ (d - 4) + C₀ * (m : ℝ) ^ (d - 4)
          ≤ B₂ * (m : ℝ) ^ (d - 3) + C₀ * (m : ℝ) ^ (d - 3) := by
        have s6a : (B₂ * |u| + C₀) * (m : ℝ) ^ (d - 4)
            = (B₂ * |u|) * (m : ℝ) ^ (d - 4) + C₀ * (m : ℝ) ^ (d - 4) := by ring
        have s6b : (B₂ + C₀) * (m : ℝ) ^ (d - 3)
            = B₂ * (m : ℝ) ^ (d - 3) + C₀ * (m : ℝ) ^ (d - 3) := by ring
        rw [s6a, s6b] at s6
        exact s6
      have s8 : -(Bq * (m : ℝ) ^ (d - 3)) - (B₂ * (m : ℝ) ^ (d - 3)) - (C₀ * (m : ℝ) ^ (d - 3))
          - B₄ * η₀ ^ 3 * (m : ℝ) ^ (d - 4) ≥ -(G * (m : ℝ) ^ (d - 3)) := by
        have s8a : (Bq + B₂ + C₀) * (m : ℝ) ^ (d - 3)
            = Bq * (m : ℝ) ^ (d - 3) + B₂ * (m : ℝ) ^ (d - 3) + C₀ * (m : ℝ) ^ (d - 3) := by ring
        rw [s8a] at hE3
        linarith
      have s9 : Bp * δ * (m : ℝ) ^ (d - 2) + B₃ * δ ^ 2 * (m : ℝ) ^ (d - 2)
          ≤ (c₀ / 8) * (m : ℝ) ^ (d - 2) := by
        have s9a := mul_le_mul_of_nonneg_right hδB (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 2))
        have s9b : (Bp * δ + B₃ * δ ^ 2) * (m : ℝ) ^ (d - 2)
            = Bp * δ * (m : ℝ) ^ (d - 2) + B₃ * δ ^ 2 * (m : ℝ) ^ (d - 2) := by ring
        rw [s9b] at s9a
        exact s9a
      have s7 : (c₀ / 4) * (m : ℝ) ^ (d - 2)
          ≤ φv * (m : ℝ) ^ (d - 2) + ψv * (m : ℝ) ^ (d - 3)
            + ε * u ^ 4 * (m : ℝ) ^ (d - 4) - Ev * (m : ℝ) ^ (d - 4) := by
        have s7a : (ε / 2) * u ^ 4 * (m : ℝ) ^ (d - 4) + (ε / 2) * u ^ 4 * (m : ℝ) ^ (d - 4)
            = ε * u ^ 4 * (m : ℝ) ^ (d - 4) := by ring
        have s7b : 0 ≤ (ε / 2) * u ^ 4 * (m : ℝ) ^ (d - 4) := by positivity
        have s7c : 0 ≤ (c₀ / 2) * (m : ℝ) ^ (d - 2) := by positivity
        have s7d : 0 ≤ B₄ * η₀ ^ 3 * (m : ℝ) ^ (d - 4) := by positivity
        rw [s5]
        rcases s3 with hS | ⟨hS, hS'⟩
        · have s3p : 0 ≤ S₁p * u ^ 2 * (m : ℝ) ^ (d - 3) :=
            mul_nonneg (mul_nonneg hS (sq_nonneg u)) (by positivity)
          linarith [s1, s2pos, s3p, s4, s6', s8, s9, hE1, hE2, hGm, s7a, s7b, s7c, s7d]
        · have s3'' : -(|S₁p| * u ^ 2 * (m : ℝ) ^ (d - 3)) = S₁p * u ^ 2 * (m : ℝ) ^ (d - 3) := by
            have s3a : |S₁p| = -S₁p := abs_of_neg (not_le.mp hS)
            rw [s3a]; ring
          linarith [s1, s2, hS', s3'', s4, s6', s8, s9, hE1, hE2, hGm, s7a, s7b, s7c, s7d]
      have hlow : (c₀ / 4) * (m : ℝ) ^ (d - 2) ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f :=
        le_trans s7 hrawm
      have h1 : (c₀ / 4) * (m : ℝ) ^ (d - 2) ≤ (N : ℝ) := le_trans hlow hfN
      have h2 : (m : ℝ) ^ (d - 2) ≤ 4 * (N : ℝ) / c₀ := by
        rw [le_div_iff₀ hc₀]; linarith
      have h3 : (m : ℝ) ≤ (4 * (N : ℝ) / c₀) ^ (1 / ((d - 2 : ℕ) : ℝ)) := by
        have h3a : ((m : ℝ) ^ (d - 2)) ^ (1 / ((d - 2 : ℕ) : ℝ))
            ≤ (4 * (N : ℝ) / c₀) ^ (1 / ((d - 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
        have h3b : ((m : ℝ) ^ (d - 2)) ^ (1 / ((d - 2 : ℕ) : ℝ)) = (m : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have h3c : ((d - 2 : ℕ) : ℝ) * (1 / ((d - 2 : ℕ) : ℝ)) = 1 := by
            have h3d : ((d - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 2 ≠ 0)
            field_simp
          rw [h3c, Real.rpow_one]
        linarith
      have h4 : m ≤ Nat.floor ((4 * (N : ℝ) / c₀) ^ (1 / ((d - 2 : ℕ) : ℝ))) := Nat.le_floor h3
      simp only [M]; omega
    · simp only [M]; omega
  have hsub : (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ)) ⊆
      (Finset.Icc 0 M).biUnion (fun m =>
        ({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - δ * (m : ℝ))) (Nat.ceil (r * (m : ℝ) + δ * (m : ℝ)))) := by
    intro z hz
    have hmM := hmem z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hmM⟩, ?_⟩
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    have hlo : Nat.floor (r * (z.1 : ℝ) - δ * (z.1 : ℝ)) ≤ z.2 := by
      have h1 : r * (z.1 : ℝ) - δ * (z.1 : ℝ) ≤ (z.2 : ℝ) := by
        linarith [(abs_le.mp (le_of_lt hz2)).1]
      have h2 : Nat.floor (r * (z.1 : ℝ) - δ * (z.1 : ℝ)) ≤ Nat.floor (z.2 : ℝ) :=
        Nat.floor_mono h1
      have h3 : Nat.floor (z.2 : ℝ) = z.2 := by simp
      omega
    have hhi : z.2 ≤ Nat.ceil (r * (z.1 : ℝ) + δ * (z.1 : ℝ)) := by
      have h1 : (z.2 : ℝ) ≤ r * (z.1 : ℝ) + δ * (z.1 : ℝ) := by
        linarith [(abs_le.mp (le_of_lt hz2)).2]
      have h2 : (z.2 : ℝ) ≤ (Nat.ceil (r * (z.1 : ℝ) + δ * (z.1 : ℝ)) : ℝ) :=
        le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    exact ⟨rfl, hlo, hhi⟩
  have hcard : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 0 M, (2 * δ * (m : ℝ) + 3) := by
    have h1a := Finset.card_biUnion_le (s := Finset.Icc 0 M)
      (t := fun m => ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - δ * (m : ℝ))) (Nat.ceil (r * (m : ℝ) + δ * (m : ℝ))))
    have h1b : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
        |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
        ≤ ((∑ m ∈ Finset.Icc 0 M, (({m} : Finset ℕ) ×ˢ Finset.Icc
            (Nat.floor (r * (m : ℝ) - δ * (m : ℝ)))
            (Nat.ceil (r * (m : ℝ) + δ * (m : ℝ)))).card : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) h1a
    refine le_trans h1b ?_
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro m _
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    have hUm : 0 ≤ δ * (m : ℝ) := by positivity
    have hcard' := card_Icc_strip_le (mul_nonneg hr0 (Nat.cast_nonneg m)) hUm
    have heq : 2 * (δ * (m : ℝ)) + 3 = 2 * δ * (m : ℝ) + 3 := by ring
    linarith
  have hsum : ∑ m ∈ Finset.Icc 0 M, (2 * δ * (m : ℝ) + 3)
      ≤ (2 * δ + 3) * ((M : ℝ) + 1) ^ 2 := by
    have h1 : ∑ m ∈ Finset.Icc 0 M, (2 * δ * (m : ℝ) + 3)
        ≤ ∑ _m ∈ Finset.Icc 0 M, (2 * δ * (M : ℝ) + 3) := by
      apply Finset.sum_le_sum
      intro m hm
      have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
      have h1a : 0 ≤ 2 * δ := by positivity
      have h1b := mul_le_mul_of_nonneg_left hmM h1a
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (Finset.Icc 0 M).card = M + 1 := by rw [Nat.card_Icc]; omega
    rw [h2] at h1
    push_cast at h1
    have h3 : ((M : ℝ) + 1) * (2 * δ * (M : ℝ) + 3) ≤ (2 * δ + 3) * ((M : ℝ) + 1) ^ 2 := by
      have h3a : ((M : ℝ) + 1) * (2 * δ * (M : ℝ) + 3)
          = 2 * δ * (M : ℝ) * ((M : ℝ) + 1) + 3 * ((M : ℝ) + 1) := by ring
      have h3b : (2 * δ + 3) * ((M : ℝ) + 1) ^ 2
          = 2 * δ * ((M : ℝ) + 1) ^ 2 + 3 * ((M : ℝ) + 1) ^ 2 := by ring
      rw [h3a, h3b]
      have h3c : 2 * δ * (M : ℝ) * ((M : ℝ) + 1) ≤ 2 * δ * ((M : ℝ) + 1) ^ 2 := by
        have h3d : (M : ℝ) * ((M : ℝ) + 1) ≤ ((M : ℝ) + 1) ^ 2 := by
          have h3e : (M : ℝ) ≤ (M : ℝ) + 1 := by linarith
          have h3f := mul_le_mul_of_nonneg_right h3e (by positivity : (0 : ℝ) ≤ (M : ℝ) + 1)
          have h3g : ((M : ℝ) + 1) * ((M : ℝ) + 1) = ((M : ℝ) + 1) ^ 2 := by ring
          rw [h3g] at h3f
          exact h3f
        have h3h := mul_le_mul_of_nonneg_left h3d (by positivity : (0 : ℝ) ≤ 2 * δ)
        have h3i : 2 * δ * ((M : ℝ) * ((M : ℝ) + 1)) = 2 * δ * (M : ℝ) * ((M : ℝ) + 1) := by ring
        rw [h3i] at h3h
        exact h3h
      have h3h : 3 * ((M : ℝ) + 1) ≤ 3 * ((M : ℝ) + 1) ^ 2 := by
        have h3i : (M : ℝ) + 1 ≤ ((M : ℝ) + 1) ^ 2 := by
          have h3j : (1 : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ M + 1)
          nlinarith
        exact mul_le_mul_of_nonneg_left h3i (by positivity)
      linarith
    linarith
  have hMle : (M : ℝ) + 1 ≤ C₁ * (N : ℝ) ^ (1 / ((d - 2 : ℕ) : ℝ)) := by
    have h1 : (M : ℝ) ≤ (M₀ : ℝ) + (4 * (N : ℝ) / c₀) ^ (1 / ((d - 2 : ℕ) : ℝ)) := by
      simp only [M]; push_cast
      have h2 : ((Nat.floor ((4 * (N : ℝ) / c₀) ^ (1 / ((d - 2 : ℕ) : ℝ))) : ℕ) : ℝ)
          ≤ (4 * (N : ℝ) / c₀) ^ (1 / ((d - 2 : ℕ) : ℝ)) := Nat.floor_le (by positivity)
      linarith
    have h2 : (4 * (N : ℝ) / c₀) ^ (1 / ((d - 2 : ℕ) : ℝ))
        ≤ (1 + 4 / c₀) ^ (1 / ((d - 2 : ℕ) : ℝ)) * (N : ℝ) ^ (1 / ((d - 2 : ℕ) : ℝ)) := by
      have h2a : (4 * (N : ℝ) / c₀) ^ (1 / ((d - 2 : ℕ) : ℝ))
          ≤ (max 1 (4 * (N : ℝ) / c₀)) ^ (1 / ((d - 2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by positivity)
      have h2c : max 1 (4 * (N : ℝ) / c₀) ≤ (1 + 4 / c₀) * (N : ℝ) := by
        have h2c' : 4 * (N : ℝ) / c₀ = (4 / c₀) * (N : ℝ) := by ring
        rw [max_le_iff]
        constructor
        · have h2c'' : 0 ≤ 4 / c₀ := by positivity
          nlinarith
        · rw [h2c']
          have h2c'' : 0 ≤ (N : ℝ) := by positivity
          nlinarith
      have h2d : (max 1 (4 * (N : ℝ) / c₀)) ^ (1 / ((d - 2 : ℕ) : ℝ))
          ≤ ((1 + 4 / c₀) * (N : ℝ)) ^ (1 / ((d - 2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) h2c (by positivity)
      have h2e : ((1 + 4 / c₀) * (N : ℝ)) ^ (1 / ((d - 2 : ℕ) : ℝ))
          = (1 + 4 / c₀) ^ (1 / ((d - 2 : ℕ) : ℝ)) * (N : ℝ) ^ (1 / ((d - 2 : ℕ) : ℝ)) :=
        Real.mul_rpow (by positivity) (by positivity)
      linarith
    have h3 : (M₀ : ℝ) + 1 ≤ ((M₀ : ℝ) + 1) * (N : ℝ) ^ (1 / ((d - 2 : ℕ) : ℝ)) := by
      have h3a : (1 : ℝ) ≤ (N : ℝ) ^ (1 / ((d - 2 : ℕ) : ℝ)) :=
        Real.one_le_rpow hN1 (by positivity)
      exact le_mul_of_one_le_right (by positivity) h3a
    simp only [C₁]
    linarith
  have hfin : (2 * δ + 3) * ((M : ℝ) + 1) ^ 2 ≤ (2 * δ + 3) * C₁ ^ 2 * (N : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : ((M : ℝ) + 1) ^ 2 ≤ (C₁ * (N : ℝ) ^ (1 / ((d - 2 : ℕ) : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hMle 2
    have h2 : (C₁ * (N : ℝ) ^ (1 / ((d - 2 : ℕ) : ℝ))) ^ 2
        = C₁ ^ 2 * (N : ℝ) ^ (2 / ((d - 2 : ℕ) : ℝ)) := by
      rw [mul_pow]
      congr 1
      have h2a : ((N : ℝ) ^ (1 / ((d - 2 : ℕ) : ℝ))) ^ 2
          = ((N : ℝ) ^ (1 / ((d - 2 : ℕ) : ℝ))) ^ ((2 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
      rw [h2a, ← Real.rpow_mul (by positivity)]
      have h2b : (1 / ((d - 2 : ℕ) : ℝ)) * ((2 : ℕ) : ℝ) = 2 / ((d - 2 : ℕ) : ℝ) := by
        push_cast; ring
      rw [h2b]
    have h3 : (N : ℝ) ^ (2 / ((d - 2 : ℕ) : ℝ)) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hN1
      have h3a : (2 : ℝ) / ((d - 2 : ℕ) : ℝ) ≤ 2 / 3 := by
        have h3b : (3 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ d - 2)
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3b
      exact h3a
    have h4 : ((M : ℝ) + 1) ^ 2 ≤ C₁ ^ 2 * (N : ℝ) ^ (2 / 3 : ℝ) := by
      have h4a : C₁ ^ 2 * (N : ℝ) ^ (2 / ((d - 2 : ℕ) : ℝ)) ≤ C₁ ^ 2 * (N : ℝ) ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * δ + 3)
    linarith
  linarith

set_option maxHeartbeats 2000000 in

theorem strip_raw_d4_gen (f : MvPolynomial (Fin 2) ℝ)
    {r : ℝ} {R S₁ : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    (hd : 5 ≤ f.totalDegree) (α : ℝ) :
    ∃ (B₆ B₅ B₄ B₃ B₂ C₀ : ℝ), 0 ≤ B₆ ∧ 0 ≤ B₅ ∧ 0 ≤ B₄ ∧ 0 ≤ B₃ ∧ 0 ≤ B₂ ∧ 0 ≤ C₀ ∧
      ∀ m n : ℕ, 1 ≤ m → (n : ℝ) ≤ α * (m : ℝ) →
        (R.eval r * ((n : ℝ) - r * (m : ℝ)) ^ 2 + S₁.eval r * ((n : ℝ) - r * (m : ℝ))
          + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r)
            * (m : ℝ) ^ (f.totalDegree - 2)
          + (R.derivative.eval r * ((n : ℝ) - r * (m : ℝ)) ^ 3
              + S₁.derivative.eval r * ((n : ℝ) - r * (m : ℝ)) ^ 2
              + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).derivative.eval r
                * ((n : ℝ) - r * (m : ℝ))
              + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 3) f)).eval r)
            * (m : ℝ) ^ (f.totalDegree - 3)
          + (R.derivative.derivative.eval r / 2 * ((n : ℝ) - r * (m : ℝ)) ^ 4
              + S₁.derivative.derivative.eval r / 2 * ((n : ℝ) - r * (m : ℝ)) ^ 3
              + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).derivative.derivative.eval r
                / 2 * ((n : ℝ) - r * (m : ℝ)) ^ 2
              + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 3) f)).derivative.eval r
                * ((n : ℝ) - r * (m : ℝ))
              + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 4) f)).eval r)
            * (m : ℝ) ^ (f.totalDegree - 4)
          - (B₆ * |(n : ℝ) - r * (m : ℝ)| ^ 5 + B₅ * |(n : ℝ) - r * (m : ℝ)| ^ 4
              + B₄ * |(n : ℝ) - r * (m : ℝ)| ^ 3 + B₃ * ((n : ℝ) - r * (m : ℝ)) ^ 2
              + B₂ * |(n : ℝ) - r * (m : ℝ)| + C₀) * (m : ℝ) ^ (f.totalDegree - 5)
        ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
  set d := f.totalDegree
  set P : ℕ → Polynomial ℝ := fun i => sliceOne (MvPolynomial.homogeneousComponent i f)
  set c₂ : ℝ := R.eval r
  set b₁ : ℝ := S₁.eval r
  set b₂ : ℝ := (P (d - 2)).eval r
  set b₃ : ℝ := (P (d - 3)).eval r
  set b₄ : ℝ := (P (d - 4)).eval r
  set c₄ : ℝ := R.derivative.eval r
  set b₆ : ℝ := S₁.derivative.eval r
  set b₇ : ℝ := (P (d - 2)).derivative.eval r
  set b₈ : ℝ := (P (d - 3)).derivative.eval r
  set c₅ : ℝ := R.derivative.derivative.eval r / 2
  set b₉ : ℝ := S₁.derivative.derivative.eval r / 2
  set b₁₀ : ℝ := (P (d - 2)).derivative.derivative.eval r / 2
  have hBex : ∀ i, ∃ Bi : ℝ, 0 ≤ Bi ∧ ∀ s ∈ Set.Icc (0 : ℝ) α, |(P i).eval s| ≤ Bi := by
    intro i
    obtain ⟨Bi, hBi⟩ := isCompact_Icc.exists_bound_of_continuousOn (P i).continuous.continuousOn
    refine ⟨max Bi 0, le_max_right _ _, fun s hs => ?_⟩
    have h1 := hBi s hs
    have h2 : |(P i).eval s| ≤ Bi := by simpa [Real.norm_eq_abs] using h1
    exact le_trans h2 (le_max_left _ _)
  choose B hB0 hB using hBex
  obtain ⟨S₄, hS₄⟩ : ∃ S₄ : Polynomial ℝ, R = (Polynomial.X - Polynomial.C r) * S₄ + Polynomial.C c₂ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ R - Polynomial.C c₂ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [c₂])
    obtain ⟨S₄, hS₄⟩ := h1
    exact ⟨S₄, by linear_combination hS₄⟩
  obtain ⟨S₅, hS₅⟩ : ∃ S₅ : Polynomial ℝ, S₄ = (Polynomial.X - Polynomial.C r) * S₅ + Polynomial.C (S₄.eval r) := by
    have h1 : Polynomial.X - Polynomial.C r ∣ S₄ - Polynomial.C (S₄.eval r) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp)
    obtain ⟨S₅, hS₅⟩ := h1
    exact ⟨S₅, by linear_combination hS₅⟩
  obtain ⟨S₉, hS₉⟩ : ∃ S₉ : Polynomial ℝ, S₅ = (Polynomial.X - Polynomial.C r) * S₉ + Polynomial.C (S₅.eval r) := by
    have h1 : Polynomial.X - Polynomial.C r ∣ S₅ - Polynomial.C (S₅.eval r) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp)
    obtain ⟨S₉, hS₉⟩ := h1
    exact ⟨S₉, by linear_combination hS₉⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂ : Polynomial ℝ, S₁ = (Polynomial.X - Polynomial.C r) * S₂ + Polynomial.C b₁ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ S₁ - Polynomial.C b₁ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [b₁])
    obtain ⟨S₂, hS₂⟩ := h1
    exact ⟨S₂, by linear_combination hS₂⟩
  obtain ⟨S₆, hS₆⟩ : ∃ S₆ : Polynomial ℝ, S₂ = (Polynomial.X - Polynomial.C r) * S₆ + Polynomial.C (S₂.eval r) := by
    have h1 : Polynomial.X - Polynomial.C r ∣ S₂ - Polynomial.C (S₂.eval r) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp)
    obtain ⟨S₆, hS₆⟩ := h1
    exact ⟨S₆, by linear_combination hS₆⟩
  obtain ⟨S₁₀, hS₁₀⟩ : ∃ S₁₀ : Polynomial ℝ, S₆ = (Polynomial.X - Polynomial.C r) * S₁₀ + Polynomial.C (S₆.eval r) := by
    have h1 : Polynomial.X - Polynomial.C r ∣ S₆ - Polynomial.C (S₆.eval r) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp)
    obtain ⟨S₁₀, hS₁₀⟩ := h1
    exact ⟨S₁₀, by linear_combination hS₁₀⟩
  obtain ⟨S₃, hS₃⟩ : ∃ S₃ : Polynomial ℝ, P (d - 2) = (Polynomial.X - Polynomial.C r) * S₃ + Polynomial.C b₂ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ P (d - 2) - Polynomial.C b₂ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [b₂])
    obtain ⟨S₃, hS₃⟩ := h1
    exact ⟨S₃, by linear_combination hS₃⟩
  obtain ⟨S₇, hS₇⟩ : ∃ S₇ : Polynomial ℝ, S₃ = (Polynomial.X - Polynomial.C r) * S₇ + Polynomial.C (S₃.eval r) := by
    have h1 : Polynomial.X - Polynomial.C r ∣ S₃ - Polynomial.C (S₃.eval r) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp)
    obtain ⟨S₇, hS₇⟩ := h1
    exact ⟨S₇, by linear_combination hS₇⟩
  obtain ⟨S₁₁, hS₁₁⟩ : ∃ S₁₁ : Polynomial ℝ, S₇ = (Polynomial.X - Polynomial.C r) * S₁₁ + Polynomial.C (S₇.eval r) := by
    have h1 : Polynomial.X - Polynomial.C r ∣ S₇ - Polynomial.C (S₇.eval r) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp)
    obtain ⟨S₁₁, hS₁₁⟩ := h1
    exact ⟨S₁₁, by linear_combination hS₁₁⟩
  obtain ⟨S₈, hS₈⟩ : ∃ S₈ : Polynomial ℝ, P (d - 3) = (Polynomial.X - Polynomial.C r) * S₈ + Polynomial.C b₃ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ P (d - 3) - Polynomial.C b₃ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [b₃])
    obtain ⟨S₈, hS₈⟩ := h1
    exact ⟨S₈, by linear_combination hS₈⟩
  obtain ⟨S₁₂, hS₁₂⟩ : ∃ S₁₂ : Polynomial ℝ, S₈ = (Polynomial.X - Polynomial.C r) * S₁₂ + Polynomial.C (S₈.eval r) := by
    have h1 : Polynomial.X - Polynomial.C r ∣ S₈ - Polynomial.C (S₈.eval r) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp)
    obtain ⟨S₁₂, hS₁₂⟩ := h1
    exact ⟨S₁₂, by linear_combination hS₁₂⟩
  obtain ⟨S₁₃, hS₁₃⟩ : ∃ S₁₃ : Polynomial ℝ, P (d - 4) = (Polynomial.X - Polynomial.C r) * S₁₃ + Polynomial.C b₄ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ P (d - 4) - Polynomial.C b₄ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [b₄])
    obtain ⟨S₁₃, hS₁₃⟩ := h1
    exact ⟨S₁₃, by linear_combination hS₁₃⟩
  have hc₄ : S₄.eval r = c₄ := by
    have h1 : R.derivative = S₄ + (Polynomial.X - Polynomial.C r) * S₄.derivative := by
      conv_lhs => rw [hS₄]
      simp [Polynomial.derivative_mul]
    simp only [c₄]
    rw [h1]
    simp
  have hb₆ : S₂.eval r = b₆ := by
    have h1 : S₁.derivative = S₂ + (Polynomial.X - Polynomial.C r) * S₂.derivative := by
      conv_lhs => rw [hS₂]
      simp [Polynomial.derivative_mul]
    simp only [b₆]
    rw [h1]
    simp
  have hb₇ : S₃.eval r = b₇ := by
    have h1 : (P (d - 2)).derivative = S₃ + (Polynomial.X - Polynomial.C r) * S₃.derivative := by
      conv_lhs => rw [hS₃]
      simp [Polynomial.derivative_mul]
    simp only [b₇]
    rw [h1]
    simp
  have hb₈ : S₈.eval r = b₈ := by
    have h1 : (P (d - 3)).derivative = S₈ + (Polynomial.X - Polynomial.C r) * S₈.derivative := by
      conv_lhs => rw [hS₈]
      simp [Polynomial.derivative_mul]
    simp only [b₈]
    rw [h1]
    simp
  have hc₅ : S₅.eval r = c₅ := by
    have h0 : R = (Polynomial.X - Polynomial.C r) ^ 2 * S₅
        + (Polynomial.X - Polynomial.C r) * Polynomial.C (S₄.eval r) + Polynomial.C c₂ := by
      have hA : R = (Polynomial.X - Polynomial.C r) * S₄ + Polynomial.C c₂ := hS₄
      have hB : (Polynomial.X - Polynomial.C r) * S₄
          = (Polynomial.X - Polynomial.C r) * ((Polynomial.X - Polynomial.C r) * S₅
            + Polynomial.C (S₄.eval r)) := by conv_lhs => rw [hS₅]
      rw [hA, hB]
      ring
    have h1 : R.derivative.derivative
        = 2 * S₅ + 4 * (Polynomial.X - Polynomial.C r) * S₅.derivative
          + (Polynomial.X - Polynomial.C r) ^ 2 * S₅.derivative.derivative := by
      have hC : R.derivative = S₄ + (Polynomial.X - Polynomial.C r) * S₄.derivative := by
        conv_lhs => rw [hS₄]
        simp [Polynomial.derivative_mul]
      have hD : S₄.derivative = S₅ + (Polynomial.X - Polynomial.C r) * S₅.derivative := by
        conv_lhs => rw [hS₅]
        simp [Polynomial.derivative_mul]
      have hE : R.derivative.derivative
          = 2 * S₄.derivative + (Polynomial.X - Polynomial.C r) * S₄.derivative.derivative := by
        rw [hC]
        simp [Polynomial.derivative_mul]
        ring
      have hF : S₄.derivative.derivative
          = 2 * S₅.derivative + (Polynomial.X - Polynomial.C r) * S₅.derivative.derivative := by
        rw [hD]
        simp [Polynomial.derivative_mul]
        ring
      rw [hE, hF, hD]
      ring
    have h2 : R.derivative.derivative.eval r = 2 * S₅.eval r := by
      rw [h1]
      simp
    simp only [c₅]
    linarith
  have hb₉ : S₆.eval r = b₉ := by
    have h0 : S₁ = (Polynomial.X - Polynomial.C r) ^ 2 * S₆
        + (Polynomial.X - Polynomial.C r) * Polynomial.C (S₂.eval r) + Polynomial.C b₁ := by
      have hA : S₁ = (Polynomial.X - Polynomial.C r) * S₂ + Polynomial.C b₁ := hS₂
      have hB : (Polynomial.X - Polynomial.C r) * S₂
          = (Polynomial.X - Polynomial.C r) * ((Polynomial.X - Polynomial.C r) * S₆
            + Polynomial.C (S₂.eval r)) := by conv_lhs => rw [hS₆]
      rw [hA, hB]
      ring
    have h1 : S₁.derivative.derivative
        = 2 * S₆ + 4 * (Polynomial.X - Polynomial.C r) * S₆.derivative
          + (Polynomial.X - Polynomial.C r) ^ 2 * S₆.derivative.derivative := by
      have hC : S₁.derivative = S₂ + (Polynomial.X - Polynomial.C r) * S₂.derivative := by
        conv_lhs => rw [hS₂]
        simp [Polynomial.derivative_mul]
      have hD : S₂.derivative = S₆ + (Polynomial.X - Polynomial.C r) * S₆.derivative := by
        conv_lhs => rw [hS₆]
        simp [Polynomial.derivative_mul]
      have hE : S₁.derivative.derivative
          = 2 * S₂.derivative + (Polynomial.X - Polynomial.C r) * S₂.derivative.derivative := by
        rw [hC]
        simp [Polynomial.derivative_mul]
        ring
      have hF : S₂.derivative.derivative
          = 2 * S₆.derivative + (Polynomial.X - Polynomial.C r) * S₆.derivative.derivative := by
        rw [hD]
        simp [Polynomial.derivative_mul]
        ring
      rw [hE, hF, hD]
      ring
    have h2 : S₁.derivative.derivative.eval r = 2 * S₆.eval r := by
      rw [h1]
      simp
    simp only [b₉]
    linarith
  have hb₁₀ : S₇.eval r = b₁₀ := by
    have h0 : P (d - 2) = (Polynomial.X - Polynomial.C r) ^ 2 * S₇
        + (Polynomial.X - Polynomial.C r) * Polynomial.C (S₃.eval r) + Polynomial.C b₂ := by
      have hA : P (d - 2) = (Polynomial.X - Polynomial.C r) * S₃ + Polynomial.C b₂ := hS₃
      have hB : (Polynomial.X - Polynomial.C r) * S₃
          = (Polynomial.X - Polynomial.C r) * ((Polynomial.X - Polynomial.C r) * S₇
            + Polynomial.C (S₃.eval r)) := by conv_lhs => rw [hS₇]
      rw [hA, hB]
      ring
    have h1 : (P (d - 2)).derivative.derivative
        = 2 * S₇ + 4 * (Polynomial.X - Polynomial.C r) * S₇.derivative
          + (Polynomial.X - Polynomial.C r) ^ 2 * S₇.derivative.derivative := by
      have hC : (P (d - 2)).derivative = S₃ + (Polynomial.X - Polynomial.C r) * S₃.derivative := by
        conv_lhs => rw [hS₃]
        simp [Polynomial.derivative_mul]
      have hD : S₃.derivative = S₇ + (Polynomial.X - Polynomial.C r) * S₇.derivative := by
        conv_lhs => rw [hS₇]
        simp [Polynomial.derivative_mul]
      have hE : (P (d - 2)).derivative.derivative
          = 2 * S₃.derivative + (Polynomial.X - Polynomial.C r) * S₃.derivative.derivative := by
        rw [hC]
        simp [Polynomial.derivative_mul]
        ring
      have hF : S₃.derivative.derivative
          = 2 * S₇.derivative + (Polynomial.X - Polynomial.C r) * S₇.derivative.derivative := by
        rw [hD]
        simp [Polynomial.derivative_mul]
        ring
      rw [hE, hF, hD]
      ring
    have h2 : (P (d - 2)).derivative.derivative.eval r = 2 * S₇.eval r := by
      rw [h1]
      simp
    simp only [b₁₀]
    linarith
  obtain ⟨B₆, hB₆0, hB₆⟩ := exists_bound_Icc S₉ α
  obtain ⟨B₅, hB₅0, hB₅⟩ := exists_bound_Icc S₁₀ α
  obtain ⟨B₄, hB₄0, hB₄⟩ := exists_bound_Icc S₁₁ α
  obtain ⟨B₃, hB₃0, hB₃⟩ := exists_bound_Icc S₁₂ α
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_bound_Icc S₁₃ α
  set C₀ : ℝ := ∑ i ∈ Finset.range (d - 4), B i
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg (fun i _ => hB0 i)
  refine ⟨B₆, B₅, B₄, B₃, B₂, C₀, hB₆0, hB₅0, hB₄0, hB₃0, hB₂0, hC₀, fun m n hm1 hmn => ?_⟩
  have hmp : (0 : ℝ) < (m : ℝ) := by positivity
  set s : ℝ := (n : ℝ) / (m : ℝ)
  have hs0 : 0 ≤ s := by positivity
  have hsα : s ≤ α := by simp only [s]; rw [div_le_iff₀ hmp]; linarith
  set u : ℝ := (n : ℝ) - r * (m : ℝ)
  set t : ℝ := s - r
  have ht_eq : t = u / (m : ℝ) := by simp only [t, s, u]; field_simp
  have hpm4 : (m : ℝ) ^ (d - 4) = (m : ℝ) ^ (d - 5) * (m : ℝ) := by
    have : d - 4 = (d - 5) + 1 := by omega
    conv_lhs => rw [this]
    exact pow_succ _ _
  have hpm3 : (m : ℝ) ^ (d - 3) = (m : ℝ) ^ (d - 4) * (m : ℝ) := by
    have : d - 3 = (d - 4) + 1 := by omega
    conv_lhs => rw [this]
    exact pow_succ _ _
  have hpm2 : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 3) * (m : ℝ) := by
    have : d - 2 = (d - 3) + 1 := by omega
    conv_lhs => rw [this]
    exact pow_succ _ _
  have hsplit : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f
      = (m : ℝ) ^ d * (P d).eval s + (m : ℝ) ^ (d - 1) * (P (d - 1)).eval s
        + (m : ℝ) ^ (d - 2) * (P (d - 2)).eval s + (m : ℝ) ^ (d - 3) * (P (d - 3)).eval s
        + (m : ℝ) ^ (d - 4) * (P (d - 4)).eval s
        + ∑ i ∈ Finset.range (d - 4), (m : ℝ) ^ i * (P i).eval s := by
    rw [eval_eq_sum_pow_mul_slice f m n (by omega)]
    have h1 : d + 1 = (d - 4) + 1 + 1 + 1 + 1 + 1 := by omega
    have h2 : (d - 4) + 1 = d - 3 := by omega
    have h3 : (d - 4) + 1 + 1 = d - 2 := by omega
    have h4 : (d - 4) + 1 + 1 + 1 = d - 1 := by omega
    have h5 : (d - 4) + 1 + 1 + 1 + 1 = d := by omega
    conv_lhs => rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [h2, h3, h4, h5, s, P]
    ring
  have hQterm : (m : ℝ) ^ d * (P d).eval s
      ≥ u ^ 2 * (m : ℝ) ^ (d - 2) * c₂ + u ^ 3 * (m : ℝ) ^ (d - 3) * c₄
        + u ^ 4 * (m : ℝ) ^ (d - 4) * c₅ - B₆ * |u| ^ 5 * (m : ℝ) ^ (d - 5) := by
    have hQ' : P d = (Polynomial.X - Polynomial.C r) ^ 2 * R := hQ
    have h1 : (P d).eval s = t ^ 2 * R.eval s := by rw [hQ']; simp [t]
    have h2 : R.eval s = t ^ 3 * S₉.eval s + t ^ 2 * S₅.eval r + t * S₄.eval r + c₂ := by
      have h2a : S₅.eval s = t * S₉.eval s + S₅.eval r := by
        conv_lhs => rw [hS₉]
        simp [t]
      have h2b : S₄.eval s = t ^ 2 * S₉.eval s + t * S₅.eval r + S₄.eval r := by
        have h2b' : S₄.eval s = t * S₅.eval s + S₄.eval r := by
          conv_lhs => rw [hS₅]
          simp [t]
        rw [h2b', h2a]
        simp only [t]
        ring
      conv_lhs => rw [hS₄]
      have h2c : ((Polynomial.X - Polynomial.C r) * S₄ + Polynomial.C c₂).eval s
          = (s - r) * S₄.eval s + c₂ := by simp
      rw [h2c, h2b]
      simp only [t, c₂]
      ring
    rw [h1, h2]
    have h3a : (m : ℝ) ^ d * t ^ 5 * S₉.eval s = u ^ 5 * (m : ℝ) ^ (d - 5) * S₉.eval s := by
      have h1' : (m : ℝ) ^ d = (m : ℝ) ^ (d - 5) * (m : ℝ) ^ 5 := by
        have : d = (d - 5) + 5 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 5 ≠ 0 := by positivity
      field_simp
    have h3b : (m : ℝ) ^ d * t ^ 4 * S₅.eval r = u ^ 4 * (m : ℝ) ^ (d - 4) * S₅.eval r := by
      have h1' : (m : ℝ) ^ d = (m : ℝ) ^ (d - 4) * (m : ℝ) ^ 4 := by
        have : d = (d - 4) + 4 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 4 ≠ 0 := by positivity
      field_simp
    have h3c : (m : ℝ) ^ d * t ^ 3 * S₄.eval r = u ^ 3 * (m : ℝ) ^ (d - 3) * S₄.eval r := by
      have h1' : (m : ℝ) ^ d = (m : ℝ) ^ (d - 3) * (m : ℝ) ^ 3 := by
        have : d = (d - 3) + 3 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 3 ≠ 0 := by positivity
      field_simp
    have h3d : (m : ℝ) ^ d * t ^ 2 * c₂ = u ^ 2 * (m : ℝ) ^ (d - 2) * c₂ := by
      have h1' : (m : ℝ) ^ d = (m : ℝ) ^ (d - 2) * (m : ℝ) ^ 2 := by
        have : d = (d - 2) + 2 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    have h3 : (m : ℝ) ^ d * (t ^ 2 * (t ^ 3 * S₉.eval s + t ^ 2 * S₅.eval r + t * S₄.eval r + c₂))
        = u ^ 5 * (m : ℝ) ^ (d - 5) * S₉.eval s + u ^ 4 * (m : ℝ) ^ (d - 4) * S₅.eval r
          + u ^ 3 * (m : ℝ) ^ (d - 3) * S₄.eval r + u ^ 2 * (m : ℝ) ^ (d - 2) * c₂ := by
      calc (m : ℝ) ^ d * (t ^ 2 * (t ^ 3 * S₉.eval s + t ^ 2 * S₅.eval r + t * S₄.eval r + c₂))
          = (m : ℝ) ^ d * t ^ 5 * S₉.eval s + (m : ℝ) ^ d * t ^ 4 * S₅.eval r
            + (m : ℝ) ^ d * t ^ 3 * S₄.eval r + (m : ℝ) ^ d * t ^ 2 * c₂ := by ring
        _ = u ^ 5 * (m : ℝ) ^ (d - 5) * S₉.eval s + u ^ 4 * (m : ℝ) ^ (d - 4) * S₅.eval r
            + u ^ 3 * (m : ℝ) ^ (d - 3) * S₄.eval r + u ^ 2 * (m : ℝ) ^ (d - 2) * c₂ := by
            rw [h3a, h3b, h3c, h3d]
    rw [h3, hc₄, hc₅]
    have h4 : u ^ 5 * (m : ℝ) ^ (d - 5) * S₉.eval s ≥ -B₆ * |u| ^ 5 * (m : ℝ) ^ (d - 5) := by
      have h4a : |S₉.eval s| ≤ B₆ := hB₆ s ⟨hs0, hsα⟩
      have h4b : |u ^ 5 * (m : ℝ) ^ (d - 5) * S₉.eval s|
          = |u| ^ 5 * (m : ℝ) ^ (d - 5) * |S₉.eval s| := by
        have h4c : |(m : ℝ) ^ (d - 5)| = (m : ℝ) ^ (d - 5) := abs_of_nonneg (by positivity)
        rw [abs_mul, abs_mul, abs_pow, h4c]
      have h4d : |u ^ 5 * (m : ℝ) ^ (d - 5) * S₉.eval s| ≤ B₆ * |u| ^ 5 * (m : ℝ) ^ (d - 5) := by
        rw [h4b]
        have h4e : 0 ≤ |u| ^ 5 * (m : ℝ) ^ (d - 5) := by positivity
        have h4f := mul_le_mul_of_nonneg_left h4a h4e
        linarith
      have h4g := (abs_le.mp h4d).1
      linarith
    linarith
  have hP1term : (m : ℝ) ^ (d - 1) * (P (d - 1)).eval s
      ≥ u * (m : ℝ) ^ (d - 2) * b₁ + u ^ 2 * (m : ℝ) ^ (d - 3) * b₆
        + u ^ 3 * (m : ℝ) ^ (d - 4) * b₉ - B₅ * |u| ^ 4 * (m : ℝ) ^ (d - 5) := by
    have hP1' : P (d - 1) = (Polynomial.X - Polynomial.C r) * S₁ := hP1
    have h1 : (P (d - 1)).eval s = t * S₁.eval s := by rw [hP1']; simp [t]
    have h2 : S₁.eval s = t ^ 3 * S₁₀.eval s + t ^ 2 * S₆.eval r + t * S₂.eval r + b₁ := by
      have h2a : S₆.eval s = t * S₁₀.eval s + S₆.eval r := by
        conv_lhs => rw [hS₁₀]
        simp [t]
      have h2b : S₂.eval s = t ^ 2 * S₁₀.eval s + t * S₆.eval r + S₂.eval r := by
        have h2b' : S₂.eval s = t * S₆.eval s + S₂.eval r := by
          conv_lhs => rw [hS₆]
          simp [t]
        rw [h2b', h2a]
        simp only [t]
        ring
      conv_lhs => rw [hS₂]
      have h2c : ((Polynomial.X - Polynomial.C r) * S₂ + Polynomial.C b₁).eval s
          = (s - r) * S₂.eval s + b₁ := by simp
      rw [h2c, h2b]
      simp only [t, b₁]
      ring
    rw [h1, h2]
    have h3a : (m : ℝ) ^ (d - 1) * t ^ 4 * S₁₀.eval s = u ^ 4 * (m : ℝ) ^ (d - 5) * S₁₀.eval s := by
      have h1' : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 5) * (m : ℝ) ^ 4 := by
        have : d - 1 = (d - 5) + 4 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 4 ≠ 0 := by positivity
      field_simp
    have h3b : (m : ℝ) ^ (d - 1) * t ^ 3 * S₆.eval r = u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval r := by
      have h1' : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 4) * (m : ℝ) ^ 3 := by
        have : d - 1 = (d - 4) + 3 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 3 ≠ 0 := by positivity
      field_simp
    have h3c : (m : ℝ) ^ (d - 1) * t ^ 2 * S₂.eval r = u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval r := by
      have h1' : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 3) * (m : ℝ) ^ 2 := by
        have : d - 1 = (d - 3) + 2 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    have h3d : (m : ℝ) ^ (d - 1) * t * b₁ = u * (m : ℝ) ^ (d - 2) * b₁ := by
      have h1' : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 2) * (m : ℝ) := by
        have : d - 1 = (d - 2) + 1 := by omega
        conv_lhs => rw [this]
        exact pow_succ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ≠ 0 := ne_of_gt hmp
      field_simp
    have h3 : (m : ℝ) ^ (d - 1) * (t * (t ^ 3 * S₁₀.eval s + t ^ 2 * S₆.eval r + t * S₂.eval r + b₁))
        = u ^ 4 * (m : ℝ) ^ (d - 5) * S₁₀.eval s + u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval r
          + u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval r + u * (m : ℝ) ^ (d - 2) * b₁ := by
      calc (m : ℝ) ^ (d - 1) * (t * (t ^ 3 * S₁₀.eval s + t ^ 2 * S₆.eval r + t * S₂.eval r + b₁))
          = (m : ℝ) ^ (d - 1) * t ^ 4 * S₁₀.eval s + (m : ℝ) ^ (d - 1) * t ^ 3 * S₆.eval r
            + (m : ℝ) ^ (d - 1) * t ^ 2 * S₂.eval r + (m : ℝ) ^ (d - 1) * t * b₁ := by ring
        _ = u ^ 4 * (m : ℝ) ^ (d - 5) * S₁₀.eval s + u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval r
            + u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval r + u * (m : ℝ) ^ (d - 2) * b₁ := by
            rw [h3a, h3b, h3c, h3d]
    rw [h3, hb₆, hb₉]
    have h4 : u ^ 4 * (m : ℝ) ^ (d - 5) * S₁₀.eval s ≥ -B₅ * |u| ^ 4 * (m : ℝ) ^ (d - 5) := by
      have h4a : |S₁₀.eval s| ≤ B₅ := hB₅ s ⟨hs0, hsα⟩
      have h4b : |u ^ 4 * (m : ℝ) ^ (d - 5) * S₁₀.eval s|
          = |u| ^ 4 * (m : ℝ) ^ (d - 5) * |S₁₀.eval s| := by
        have h4c : |(m : ℝ) ^ (d - 5)| = (m : ℝ) ^ (d - 5) := abs_of_nonneg (by positivity)
        rw [abs_mul, abs_mul, abs_pow, h4c]
      have h4d : |u ^ 4 * (m : ℝ) ^ (d - 5) * S₁₀.eval s| ≤ B₅ * |u| ^ 4 * (m : ℝ) ^ (d - 5) := by
        rw [h4b]
        have h4e : 0 ≤ |u| ^ 4 * (m : ℝ) ^ (d - 5) := by positivity
        have h4f := mul_le_mul_of_nonneg_left h4a h4e
        linarith
      have h4g := (abs_le.mp h4d).1
      linarith
    linarith
  have hP2term : (m : ℝ) ^ (d - 2) * (P (d - 2)).eval s
      ≥ (m : ℝ) ^ (d - 2) * b₂ + u * (m : ℝ) ^ (d - 3) * b₇
        + u ^ 2 * (m : ℝ) ^ (d - 4) * b₁₀ - B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 5) := by
    have h1 : (P (d - 2)).eval s = t ^ 3 * S₁₁.eval s + t ^ 2 * S₇.eval r + t * S₃.eval r + b₂ := by
      have h1a : S₇.eval s = t * S₁₁.eval s + S₇.eval r := by
        conv_lhs => rw [hS₁₁]
        simp [t]
      have h1b : S₃.eval s = t ^ 2 * S₁₁.eval s + t * S₇.eval r + S₃.eval r := by
        have h1b' : S₃.eval s = t * S₇.eval s + S₃.eval r := by
          conv_lhs => rw [hS₇]
          simp [t]
        rw [h1b', h1a]
        simp only [t]
        ring
      conv_lhs => rw [hS₃]
      have h1c : ((Polynomial.X - Polynomial.C r) * S₃ + Polynomial.C b₂).eval s
          = (s - r) * S₃.eval s + b₂ := by simp
      rw [h1c, h1b]
      simp only [t, b₂]
      ring
    rw [h1]
    have h2a : (m : ℝ) ^ (d - 2) * t ^ 3 * S₁₁.eval s = u ^ 3 * (m : ℝ) ^ (d - 5) * S₁₁.eval s := by
      have h1' : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 5) * (m : ℝ) ^ 3 := by
        have : d - 2 = (d - 5) + 3 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 3 ≠ 0 := by positivity
      field_simp
    have h2b : (m : ℝ) ^ (d - 2) * t ^ 2 * S₇.eval r = u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval r := by
      have h1' : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 4) * (m : ℝ) ^ 2 := by
        have : d - 2 = (d - 4) + 2 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    have h2c : (m : ℝ) ^ (d - 2) * t * S₃.eval r = u * (m : ℝ) ^ (d - 3) * S₃.eval r := by
      rw [hpm2, ht_eq]
      have h2' : (m : ℝ) ≠ 0 := ne_of_gt hmp
      field_simp
    have h2 : (m : ℝ) ^ (d - 2) * (t ^ 3 * S₁₁.eval s + t ^ 2 * S₇.eval r + t * S₃.eval r + b₂)
        = u ^ 3 * (m : ℝ) ^ (d - 5) * S₁₁.eval s + u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval r
          + u * (m : ℝ) ^ (d - 3) * S₃.eval r + (m : ℝ) ^ (d - 2) * b₂ := by
      calc (m : ℝ) ^ (d - 2) * (t ^ 3 * S₁₁.eval s + t ^ 2 * S₇.eval r + t * S₃.eval r + b₂)
          = (m : ℝ) ^ (d - 2) * t ^ 3 * S₁₁.eval s + (m : ℝ) ^ (d - 2) * t ^ 2 * S₇.eval r
            + (m : ℝ) ^ (d - 2) * t * S₃.eval r + (m : ℝ) ^ (d - 2) * b₂ := by ring
        _ = u ^ 3 * (m : ℝ) ^ (d - 5) * S₁₁.eval s + u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval r
            + u * (m : ℝ) ^ (d - 3) * S₃.eval r + (m : ℝ) ^ (d - 2) * b₂ := by
            rw [h2a, h2b, h2c]
    rw [h2, hb₇, hb₁₀]
    have h3 : u ^ 3 * (m : ℝ) ^ (d - 5) * S₁₁.eval s ≥ -B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 5) := by
      have h3a : |S₁₁.eval s| ≤ B₄ := hB₄ s ⟨hs0, hsα⟩
      have h3b : |u ^ 3 * (m : ℝ) ^ (d - 5) * S₁₁.eval s|
          = |u| ^ 3 * (m : ℝ) ^ (d - 5) * |S₁₁.eval s| := by
        have h3c : |(m : ℝ) ^ (d - 5)| = (m : ℝ) ^ (d - 5) := abs_of_nonneg (by positivity)
        rw [abs_mul, abs_mul, abs_pow, h3c]
      have h3d : |u ^ 3 * (m : ℝ) ^ (d - 5) * S₁₁.eval s| ≤ B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 5) := by
        rw [h3b]
        have h3e : 0 ≤ |u| ^ 3 * (m : ℝ) ^ (d - 5) := by positivity
        have h3f := mul_le_mul_of_nonneg_left h3a h3e
        linarith
      have h3g := (abs_le.mp h3d).1
      linarith
    linarith
  have hP3term : (m : ℝ) ^ (d - 3) * (P (d - 3)).eval s
      ≥ (m : ℝ) ^ (d - 3) * b₃ + u * (m : ℝ) ^ (d - 4) * b₈
        - B₃ * u ^ 2 * (m : ℝ) ^ (d - 5) := by
    have h1 : (P (d - 3)).eval s = t ^ 2 * S₁₂.eval s + t * S₈.eval r + b₃ := by
      have h1a : S₈.eval s = t * S₁₂.eval s + S₈.eval r := by
        conv_lhs => rw [hS₁₂]
        simp [t]
      conv_lhs => rw [hS₈]
      have h1b : ((Polynomial.X - Polynomial.C r) * S₈ + Polynomial.C b₃).eval s
          = (s - r) * S₈.eval s + b₃ := by simp
      rw [h1b, h1a]
      simp only [t, b₃]
      ring
    rw [h1]
    have h2a : (m : ℝ) ^ (d - 3) * t ^ 2 * S₁₂.eval s = u ^ 2 * (m : ℝ) ^ (d - 5) * S₁₂.eval s := by
      have h1' : (m : ℝ) ^ (d - 3) = (m : ℝ) ^ (d - 5) * (m : ℝ) ^ 2 := by
        have : d - 3 = (d - 5) + 2 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    have h2b : (m : ℝ) ^ (d - 3) * t * S₈.eval r = u * (m : ℝ) ^ (d - 4) * S₈.eval r := by
      rw [hpm3, ht_eq]
      have h2' : (m : ℝ) ≠ 0 := ne_of_gt hmp
      field_simp
    have h2 : (m : ℝ) ^ (d - 3) * (t ^ 2 * S₁₂.eval s + t * S₈.eval r + b₃)
        = u ^ 2 * (m : ℝ) ^ (d - 5) * S₁₂.eval s + u * (m : ℝ) ^ (d - 4) * S₈.eval r
          + (m : ℝ) ^ (d - 3) * b₃ := by
      calc (m : ℝ) ^ (d - 3) * (t ^ 2 * S₁₂.eval s + t * S₈.eval r + b₃)
          = (m : ℝ) ^ (d - 3) * t ^ 2 * S₁₂.eval s + (m : ℝ) ^ (d - 3) * t * S₈.eval r
            + (m : ℝ) ^ (d - 3) * b₃ := by ring
        _ = u ^ 2 * (m : ℝ) ^ (d - 5) * S₁₂.eval s + u * (m : ℝ) ^ (d - 4) * S₈.eval r
            + (m : ℝ) ^ (d - 3) * b₃ := by rw [h2a, h2b]
    rw [h2, hb₈]
    have h3 : u ^ 2 * (m : ℝ) ^ (d - 5) * S₁₂.eval s ≥ -B₃ * u ^ 2 * (m : ℝ) ^ (d - 5) := by
      have h3a : |S₁₂.eval s| ≤ B₃ := hB₃ s ⟨hs0, hsα⟩
      have h3b : |u ^ 2 * (m : ℝ) ^ (d - 5) * S₁₂.eval s|
          = u ^ 2 * (m : ℝ) ^ (d - 5) * |S₁₂.eval s| := by
        have h3c : |(m : ℝ) ^ (d - 5)| = (m : ℝ) ^ (d - 5) := abs_of_nonneg (by positivity)
        have h3d : |u ^ 2| = u ^ 2 := by rw [abs_pow, sq_abs]
        rw [abs_mul, abs_mul, h3d, h3c]
      have h3e : |u ^ 2 * (m : ℝ) ^ (d - 5) * S₁₂.eval s| ≤ B₃ * u ^ 2 * (m : ℝ) ^ (d - 5) := by
        rw [h3b]
        have h3f : 0 ≤ u ^ 2 * (m : ℝ) ^ (d - 5) := by positivity
        have h3g := mul_le_mul_of_nonneg_left h3a h3f
        linarith
      have h3h := (abs_le.mp h3e).1
      linarith
    linarith
  have hP4term : (m : ℝ) ^ (d - 4) * (P (d - 4)).eval s
      ≥ (m : ℝ) ^ (d - 4) * b₄ - B₂ * |u| * (m : ℝ) ^ (d - 5) := by
    have h1 : (P (d - 4)).eval s = t * S₁₃.eval s + b₄ := by
      conv_lhs => rw [hS₁₃]
      simp [t, b₄]
    rw [h1]
    have h2 : (m : ℝ) ^ (d - 4) * (t * S₁₃.eval s + b₄)
        = u * (m : ℝ) ^ (d - 5) * S₁₃.eval s + (m : ℝ) ^ (d - 4) * b₄ := by
      rw [hpm4, ht_eq]
      have h2b : (m : ℝ) ≠ 0 := ne_of_gt hmp
      field_simp
    rw [h2]
    have h3 : u * (m : ℝ) ^ (d - 5) * S₁₃.eval s ≥ -B₂ * |u| * (m : ℝ) ^ (d - 5) := by
      have h3a : |S₁₃.eval s| ≤ B₂ := hB₂ s ⟨hs0, hsα⟩
      have h3b : |u * (m : ℝ) ^ (d - 5) * S₁₃.eval s| = |u| * (m : ℝ) ^ (d - 5) * |S₁₃.eval s| := by
        have h3c : |(m : ℝ) ^ (d - 5)| = (m : ℝ) ^ (d - 5) := abs_of_nonneg (by positivity)
        rw [abs_mul, abs_mul, h3c]
      have h3d : |u * (m : ℝ) ^ (d - 5) * S₁₃.eval s| ≤ B₂ * |u| * (m : ℝ) ^ (d - 5) := by
        rw [h3b]
        have h3e : 0 ≤ |u| * (m : ℝ) ^ (d - 5) := by positivity
        have h3f := mul_le_mul_of_nonneg_left h3a h3e
        linarith
      have h3g := (abs_le.mp h3d).1
      linarith
    linarith
  have hlow : -(C₀ * (m : ℝ) ^ (d - 5))
      ≤ ∑ i ∈ Finset.range (d - 4), (m : ℝ) ^ i * (P i).eval s := by
    have h1 : |∑ i ∈ Finset.range (d - 4), (m : ℝ) ^ i * (P i).eval s|
        ≤ ∑ i ∈ Finset.range (d - 4), |(m : ℝ) ^ i * (P i).eval s| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i ∈ Finset.range (d - 4), |(m : ℝ) ^ i * (P i).eval s| ≤ C₀ * (m : ℝ) ^ (d - 5) := by
      simp only [C₀]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ d - 5 := by have := Finset.mem_range.mp hi; omega
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have h3 : |(P i).eval s| ≤ B i := hB i s ⟨hs0, hsα⟩
      have h4 : (m : ℝ) ^ i ≤ (m : ℝ) ^ (d - 5) :=
        pow_le_pow_right₀ (by exact_mod_cast hm1) hi'
      calc (m : ℝ) ^ i * |(P i).eval s| ≤ (m : ℝ) ^ i * B i :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ (m : ℝ) ^ (d - 5) * B i := mul_le_mul_of_nonneg_right h4 (hB0 i)
        _ = B i * (m : ℝ) ^ (d - 5) := by ring
    have h3 := (abs_le.mp (le_trans h1 h2)).1
    linarith
  have hcomb1 : (R.eval r * u ^ 2 + S₁.eval r * u + (P (d - 2)).eval r) * (m : ℝ) ^ (d - 2)
      = u ^ 2 * (m : ℝ) ^ (d - 2) * c₂ + u * (m : ℝ) ^ (d - 2) * b₁ + (m : ℝ) ^ (d - 2) * b₂ := by
    simp only [c₂, b₁, b₂]
    ring
  have hcomb2 : (R.derivative.eval r * u ^ 3 + S₁.derivative.eval r * u ^ 2
      + (P (d - 2)).derivative.eval r * u + (P (d - 3)).eval r) * (m : ℝ) ^ (d - 3)
      = u ^ 3 * (m : ℝ) ^ (d - 3) * c₄ + u ^ 2 * (m : ℝ) ^ (d - 3) * b₆
        + u * (m : ℝ) ^ (d - 3) * b₇ + (m : ℝ) ^ (d - 3) * b₃ := by
    simp only [c₄, b₆, b₇, b₃]
    ring
  have hcomb3 : (R.derivative.derivative.eval r / 2 * u ^ 4 + S₁.derivative.derivative.eval r / 2 * u ^ 3
      + (P (d - 2)).derivative.derivative.eval r / 2 * u ^ 2
      + (P (d - 3)).derivative.eval r * u + (P (d - 4)).eval r) * (m : ℝ) ^ (d - 4)
      = u ^ 4 * (m : ℝ) ^ (d - 4) * c₅ + u ^ 3 * (m : ℝ) ^ (d - 4) * b₉
        + u ^ 2 * (m : ℝ) ^ (d - 4) * b₁₀ + u * (m : ℝ) ^ (d - 4) * b₈
        + (m : ℝ) ^ (d - 4) * b₄ := by
    simp only [c₅, b₉, b₁₀, b₈, b₄]
    ring
  have hcomb4 : (B₆ * |u| ^ 5 + B₅ * |u| ^ 4 + B₄ * |u| ^ 3 + B₃ * u ^ 2 + B₂ * |u| + C₀)
      * (m : ℝ) ^ (d - 5)
      = B₆ * |u| ^ 5 * (m : ℝ) ^ (d - 5) + B₅ * |u| ^ 4 * (m : ℝ) ^ (d - 5)
        + B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 5) + B₃ * u ^ 2 * (m : ℝ) ^ (d - 5)
        + B₂ * |u| * (m : ℝ) ^ (d - 5) + C₀ * (m : ℝ) ^ (d - 5) := by ring
  linarith [hsplit, hQterm, hP1term, hP2term, hP3term, hP4term, hlow, hcomb1, hcomb2, hcomb3,
    hcomb4]

set_option maxHeartbeats 4000000 in

theorem strip_card_le_d4_hole {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 6 ≤ f.totalDegree)
    {r u₀ η ρ a b κ : ℝ} (hr0 : 0 ≤ r) (hη : 0 < η) (hρ : 0 < ρ) (hκ : 0 ≤ κ)
    {R S₁ : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    (hR : 0 < R.eval r)
    (hφsq : ∀ u : ℝ, R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r
      = R.eval r * (u - u₀) ^ 2)
    (hψ : ∀ u : ℝ, |u - u₀| ≤ ρ →
      |R.derivative.eval r * u ^ 3 + S₁.derivative.eval r * u ^ 2
        + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).derivative.eval r * u
        + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 3) f)).eval r
        - a * (u - u₀)| ≤ κ * |u - u₀|)
    (hχ : ∀ u : ℝ, |u - u₀| ≤ ρ →
      b - κ ≤ R.derivative.derivative.eval r / 2 * u ^ 4
        + S₁.derivative.derivative.eval r / 2 * u ^ 3
        + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).derivative.derivative.eval r
          / 2 * u ^ 2
        + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 3) f)).derivative.eval r * u
        + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 4) f)).eval r)
    (hdisc : (|a| + κ) ^ 2 < 4 * R.eval r * (b - κ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < η ∧
          |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀| ≤ ρ)).card : ℝ) ≤ K * (N : ℝ) ^ (1 / 2 : ℝ) := by
  set d := f.totalDegree
  obtain ⟨B₆, B₅, B₄, B₃, B₂, C₀, hB₆0, hB₅0, hB₄0, hB₃0, hB₂0, hC₀0, hraw⟩ :=
    strip_raw_d4_gen f hQ hP1 (by omega) α
  set A : ℝ := |a| + κ
  have hA0 : 0 ≤ A := by simp only [A]; positivity
  set γ : ℝ := b - κ - A ^ 2 / (4 * R.eval r)
  have hγ : 0 < γ := by
    have h1 : A ^ 2 / (4 * R.eval r) < b - κ := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    simp only [γ]
    linarith
  set W : ℝ := |u₀| + ρ
  have hW0 : 0 ≤ W := by simp only [W]; positivity
  set E₀ : ℝ := B₆ * W ^ 5 + B₅ * W ^ 4 + B₄ * W ^ 3 + B₃ * W ^ 2 + B₂ * W + C₀
  have hE₀ : 0 ≤ E₀ := by positivity
  set M₀ : ℕ := Nat.ceil (2 * E₀ / γ) + 1
  have hM₀1 : 1 ≤ M₀ := by simp only [M₀]; omega
  set C₁ : ℝ := (M₀ : ℝ) + 1 + (1 + 2 / γ) ^ (1 / 2 : ℝ)
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨(2 * η + 3) * C₁, by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set M : ℕ := M₀ + Nat.floor ((2 * (N : ℝ) / γ) ^ (1 / ((d - 4 : ℕ) : ℝ)))
  have hmem : ∀ z ∈ (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η ∧
      |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀| ≤ ρ), z.1 ≤ M := by
    intro z hz
    obtain ⟨hzL, hzS, hzS'⟩ := Finset.mem_filter.mp hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzL
    obtain ⟨hzSec, hzf⟩ := sectorInv_spec f hbij k
    have hkN : (k : ℝ) ≤ (N : ℝ) := by
      have : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact_mod_cast this
    set m : ℕ := (sectorInv f hbij k).1
    set n : ℕ := (sectorInv f hbij k).2
    have hmn : (n : ℝ) ≤ α * (m : ℝ) := hzSec
    have hstrip : |(n : ℝ) - r * (m : ℝ)| < η := hzS
    have hhole : |(n : ℝ) - r * (m : ℝ) - u₀| ≤ ρ := hzS'
    have hfN : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f ≤ (N : ℝ) := by rw [hzf]; exact hkN
    by_cases hM₀m : M₀ ≤ m
    · have hm1 : 1 ≤ m := le_trans hM₀1 hM₀m
      have hrawm := hraw m n hm1 hmn
      have hmp : (0 : ℝ) < (m : ℝ) := by positivity
      set u : ℝ := (n : ℝ) - r * (m : ℝ)
      set v : ℝ := u - u₀
      have huη : |u| ≤ η := le_of_lt hstrip
      have hvρ : |v| ≤ ρ := hhole
      have huW : |u| ≤ W := by
        have h1 : |u| - |u₀| ≤ |u - u₀| := abs_sub_abs_le_abs_sub u u₀
        simp only [W]
        linarith
      have hpm4 : (m : ℝ) ^ (d - 4) = (m : ℝ) ^ (d - 5) * (m : ℝ) := by
        have : d - 4 = (d - 5) + 1 := by omega
        conv_lhs => rw [this]
        exact pow_succ _ _
      have hE : B₆ * |u| ^ 5 + B₅ * |u| ^ 4 + B₄ * |u| ^ 3 + B₃ * u ^ 2 + B₂ * |u| + C₀ ≤ E₀ := by
        have h1 : |u| ^ 5 ≤ W ^ 5 := pow_le_pow_left₀ (abs_nonneg u) huW 5
        have h2 : |u| ^ 4 ≤ W ^ 4 := pow_le_pow_left₀ (abs_nonneg u) huW 4
        have h3 : |u| ^ 3 ≤ W ^ 3 := pow_le_pow_left₀ (abs_nonneg u) huW 3
        have h4 : u ^ 2 ≤ W ^ 2 := by
          have h4a : |u| ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (abs_nonneg u) huW 2
          rw [sq_abs] at h4a
          exact h4a
        have h5 : B₆ * |u| ^ 5 ≤ B₆ * W ^ 5 := mul_le_mul_of_nonneg_left h1 hB₆0
        have h6 : B₅ * |u| ^ 4 ≤ B₅ * W ^ 4 := mul_le_mul_of_nonneg_left h2 hB₅0
        have h7 : B₄ * |u| ^ 3 ≤ B₄ * W ^ 3 := mul_le_mul_of_nonneg_left h3 hB₄0
        have h8 : B₃ * u ^ 2 ≤ B₃ * W ^ 2 := mul_le_mul_of_nonneg_left h4 hB₃0
        have h9 : B₂ * |u| ≤ B₂ * W := mul_le_mul_of_nonneg_left huW hB₂0
        simp only [E₀]
        linarith
      have hφ : R.eval r * u ^ 2 + S₁.eval r * u
          + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).eval r
          = R.eval r * v ^ 2 := hφsq u
      have hψlb : -(A * |v|) ≤ R.derivative.eval r * u ^ 3 + S₁.derivative.eval r * u ^ 2
          + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).derivative.eval r * u
          + (sliceOne (MvPolynomial.homogeneousComponent (d - 3) f)).eval r := by
        set ψe : ℝ := R.derivative.eval r * u ^ 3 + S₁.derivative.eval r * u ^ 2
          + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).derivative.eval r * u
          + (sliceOne (MvPolynomial.homogeneousComponent (d - 3) f)).eval r
        have h1 : |ψe - a * v| ≤ κ * |v| := hψ u hvρ
        have h2 : -(κ * |v|) ≤ ψe - a * v := (abs_le.mp h1).1
        have h3 : -(|a| * |v|) ≤ a * v := by
          have h3a : |a * v| = |a| * |v| := abs_mul a v
          have h3b := neg_abs_le (a * v)
          linarith
        have h5 : -(A * |v|) = -(|a| * |v|) - κ * |v| := by simp only [A]; ring
        rw [h5]
        linarith
      have hχlb : b - κ ≤ R.derivative.derivative.eval r / 2 * u ^ 4
          + S₁.derivative.derivative.eval r / 2 * u ^ 3
          + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).derivative.derivative.eval r
            / 2 * u ^ 2
          + (sliceOne (MvPolynomial.homogeneousComponent (d - 3) f)).derivative.eval r * u
          + (sliceOne (MvPolynomial.homogeneousComponent (d - 4) f)).eval r := hχ u hvρ
      have hq : -(A ^ 2 / (4 * R.eval r))
          ≤ R.eval r * (m : ℝ) ^ 2 * v ^ 2 - A * |v| * (m : ℝ) := by
        have h1 : 0 ≤ (2 * R.eval r * (m : ℝ) * |v| - A) ^ 2 := sq_nonneg _
        have h2 : |v| ^ 2 = v ^ 2 := sq_abs v
        have h3 : 0 < 4 * R.eval r := by positivity
        have h1' : (2 * R.eval r * (m : ℝ) * |v| - A) ^ 2
            = 4 * (R.eval r) ^ 2 * (m : ℝ) ^ 2 * |v| ^ 2
              - 4 * R.eval r * A * |v| * (m : ℝ) + A ^ 2 := by ring
        rw [h1', h2] at h1
        have h4 : -(A ^ 2)
            ≤ 4 * R.eval r * (R.eval r * (m : ℝ) ^ 2 * v ^ 2 - A * |v| * (m : ℝ)) := by
          have h4' : 4 * R.eval r * (R.eval r * (m : ℝ) ^ 2 * v ^ 2 - A * |v| * (m : ℝ))
              = 4 * (R.eval r) ^ 2 * (m : ℝ) ^ 2 * v ^ 2
                - 4 * R.eval r * A * |v| * (m : ℝ) := by ring
          rw [h4']
          linarith
        have h5 : -(A ^ 2) / (4 * R.eval r)
            ≤ R.eval r * (m : ℝ) ^ 2 * v ^ 2 - A * |v| * (m : ℝ) := by
          rw [div_le_iff₀ h3]
          have h6 : (R.eval r * (m : ℝ) ^ 2 * v ^ 2 - A * |v| * (m : ℝ)) * (4 * R.eval r)
              = 4 * R.eval r * (R.eval r * (m : ℝ) ^ 2 * v ^ 2 - A * |v| * (m : ℝ)) := by ring
          rw [h6]
          exact h4
        have h7 : -(A ^ 2 / (4 * R.eval r)) = -(A ^ 2) / (4 * R.eval r) := by ring
        rw [h7]
        exact h5
      have hγm : γ * (m : ℝ) ^ (d - 4) ≤ (b - κ) * (m : ℝ) ^ (d - 4)
          - (A ^ 2 / (4 * R.eval r)) * (m : ℝ) ^ (d - 4) :=
        le_of_eq (by simp only [γ]; ring)
      have hEm : E₀ * (m : ℝ) ^ (d - 5) ≤ (γ / 2) * (m : ℝ) ^ (d - 4) := by
        have h1 : 2 * E₀ / γ < (m : ℝ) := by
          have h1a : 2 * E₀ / γ ≤ (Nat.ceil (2 * E₀ / γ) : ℝ) := Nat.le_ceil _
          have h1b : (Nat.ceil (2 * E₀ / γ) : ℝ) + 1 = (M₀ : ℝ) := by
            simp only [M₀]; push_cast; ring
          have h1c : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM₀m
          linarith
        have h2 : 2 * E₀ < γ * (m : ℝ) := by
          have h2a := mul_lt_mul_of_pos_right h1 hγ
          have h2b : 2 * E₀ / γ * γ = 2 * E₀ := div_mul_cancel₀ _ (ne_of_gt hγ)
          linarith
        have h3 : (γ / 2) * (m : ℝ) ^ (d - 4) = (m : ℝ) ^ (d - 5) * ((γ / 2) * (m : ℝ)) := by
          rw [hpm4]; ring
        rw [h3]
        have h4 : 0 ≤ (m : ℝ) ^ (d - 5) := by positivity
        have h5 : E₀ ≤ (γ / 2) * (m : ℝ) := by linarith
        have h6 := mul_le_mul_of_nonneg_left h5 h4
        linarith
      have hlow : (γ / 2) * (m : ℝ) ^ (d - 4) ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
        have h1 : R.eval r * (m : ℝ) ^ (d - 2) * v ^ 2 = R.eval r * (m : ℝ) ^ 2 * v ^ 2 * (m : ℝ) ^ (d - 4) := by
          have h1a : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ 2 * (m : ℝ) ^ (d - 4) := by
            have : d - 2 = 2 + (d - 4) := by omega
            conv_lhs => rw [this]
            exact pow_add _ _ _
          rw [h1a]; ring
        have h2 : (A * |v|) * (m : ℝ) ^ (d - 3) = A * |v| * (m : ℝ) * (m : ℝ) ^ (d - 4) := by
          have h2a : (m : ℝ) ^ (d - 3) = (m : ℝ) * (m : ℝ) ^ (d - 4) := by
            have : d - 3 = 1 + (d - 4) := by omega
            conv_lhs => rw [this]
            rw [pow_add, pow_one]
          rw [h2a]; ring
        have h3 : (b - κ) * (m : ℝ) ^ (d - 4)
            - (A ^ 2 / (4 * R.eval r)) * (m : ℝ) ^ (d - 4)
            = (b - κ) * (m : ℝ) ^ (d - 4) - (A ^ 2 / (4 * R.eval r)) * (m : ℝ) ^ (d - 4) := rfl
        have h4 : (m : ℝ) ^ (d - 4) * ((m : ℝ) ^ (d - 4)) = (m : ℝ) ^ (d - 4) * (m : ℝ) ^ (d - 4) := rfl
        have h5 : (R.eval r * (m : ℝ) ^ 2 * v ^ 2) * (m : ℝ) ^ (d - 4)
            - (A * |v| * (m : ℝ)) * (m : ℝ) ^ (d - 4)
            ≥ -(A ^ 2 / (4 * R.eval r)) * (m : ℝ) ^ (d - 4) := by
          have h5a := mul_le_mul_of_nonneg_right hq (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 4))
          linarith
        have h6 : (R.derivative.eval r * u ^ 3 + S₁.derivative.eval r * u ^ 2
            + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).derivative.eval r * u
            + (sliceOne (MvPolynomial.homogeneousComponent (d - 3) f)).eval r) * (m : ℝ) ^ (d - 3)
            ≥ -(A * |v|) * (m : ℝ) ^ (d - 3) := by
          have h6a := mul_le_mul_of_nonneg_right hψlb (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 3))
          linarith
        have h7 : (R.derivative.derivative.eval r / 2 * u ^ 4
            + S₁.derivative.derivative.eval r / 2 * u ^ 3
            + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).derivative.derivative.eval r
              / 2 * u ^ 2
            + (sliceOne (MvPolynomial.homogeneousComponent (d - 3) f)).derivative.eval r * u
            + (sliceOne (MvPolynomial.homogeneousComponent (d - 4) f)).eval r) * (m : ℝ) ^ (d - 4)
            ≥ (b - κ) * (m : ℝ) ^ (d - 4) := by
          have h7a := mul_le_mul_of_nonneg_right hχlb (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 4))
          linarith
        have h8 : (B₆ * |u| ^ 5 + B₅ * |u| ^ 4 + B₄ * |u| ^ 3 + B₃ * u ^ 2 + B₂ * |u| + C₀)
            * (m : ℝ) ^ (d - 5) ≤ E₀ * (m : ℝ) ^ (d - 5) :=
          mul_le_mul_of_nonneg_right hE (by positivity)
        have h9 : (R.eval r * u ^ 2 + S₁.eval r * u
            + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).eval r) * (m : ℝ) ^ (d - 2)
            = R.eval r * (m : ℝ) ^ (d - 2) * v ^ 2 := by
          rw [hφ]; ring
        linarith
      have h1 : (γ / 2) * (m : ℝ) ^ (d - 4) ≤ (N : ℝ) := le_trans hlow hfN
      have h2 : (m : ℝ) ^ (d - 4) ≤ 2 * (N : ℝ) / γ := by
        rw [le_div_iff₀ hγ]; linarith
      have h3 : (m : ℝ) ≤ (2 * (N : ℝ) / γ) ^ (1 / ((d - 4 : ℕ) : ℝ)) := by
        have h3a : ((m : ℝ) ^ (d - 4)) ^ (1 / ((d - 4 : ℕ) : ℝ))
            ≤ (2 * (N : ℝ) / γ) ^ (1 / ((d - 4 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
        have h3b : ((m : ℝ) ^ (d - 4)) ^ (1 / ((d - 4 : ℕ) : ℝ)) = (m : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have h3c : ((d - 4 : ℕ) : ℝ) * (1 / ((d - 4 : ℕ) : ℝ)) = 1 := by
            have h3d : ((d - 4 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 4 ≠ 0)
            field_simp
          rw [h3c, Real.rpow_one]
        linarith
      have h4 : m ≤ Nat.floor ((2 * (N : ℝ) / γ) ^ (1 / ((d - 4 : ℕ) : ℝ))) := Nat.le_floor h3
      simp only [M]; omega
    · simp only [M]; omega
  have hsub : (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η ∧
      |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀| ≤ ρ) ⊆
      (Finset.Icc 0 M).biUnion (fun m =>
        ({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - η)) (Nat.ceil (r * (m : ℝ) + η))) := by
    intro z hz
    have hmM := hmem z hz
    obtain ⟨hz1, hz2, _⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hmM⟩, ?_⟩
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    have hlo : Nat.floor (r * (z.1 : ℝ) - η) ≤ z.2 := by
      have h1 : r * (z.1 : ℝ) - η ≤ (z.2 : ℝ) := by linarith [(abs_le.mp (le_of_lt hz2)).1]
      have h2 : Nat.floor (r * (z.1 : ℝ) - η) ≤ Nat.floor (z.2 : ℝ) := Nat.floor_mono h1
      have h3 : Nat.floor (z.2 : ℝ) = z.2 := by simp
      omega
    have hhi : z.2 ≤ Nat.ceil (r * (z.1 : ℝ) + η) := by
      have h1 : (z.2 : ℝ) ≤ r * (z.1 : ℝ) + η := by linarith [(abs_le.mp (le_of_lt hz2)).2]
      have h2 : (z.2 : ℝ) ≤ (Nat.ceil (r * (z.1 : ℝ) + η) : ℝ) := le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    exact ⟨rfl, hlo, hhi⟩
  have hcard : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η ∧
      |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀| ≤ ρ)).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 0 M, (2 * η + 3) := by
    have h1a := Finset.card_biUnion_le (s := Finset.Icc 0 M)
      (t := fun m => ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - η)) (Nat.ceil (r * (m : ℝ) + η)))
    have h1b : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
        |(z.2 : ℝ) - r * (z.1 : ℝ)| < η ∧
        |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀| ≤ ρ)).card : ℝ)
        ≤ ((∑ m ∈ Finset.Icc 0 M, (({m} : Finset ℕ) ×ˢ Finset.Icc
            (Nat.floor (r * (m : ℝ) - η)) (Nat.ceil (r * (m : ℝ) + η))).card : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) h1a
    refine le_trans h1b ?_
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro m _
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact card_Icc_strip_le (mul_nonneg hr0 (Nat.cast_nonneg m)) (le_of_lt hη)
  have hsum : ∑ m ∈ Finset.Icc 0 M, (2 * η + 3) ≤ (2 * η + 3) * ((M : ℝ) + 1) := by
    have h1 : ∑ _m ∈ Finset.Icc 0 M, (2 * η + 3) = (Finset.Icc 0 M).card * (2 * η + 3) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (Finset.Icc 0 M).card = M + 1 := by rw [Nat.card_Icc]; omega
    rw [h1, h2]
    push_cast
    have h3 : (0 : ℝ) ≤ 2 * η + 3 := by positivity
    nlinarith
  have hMle : (M : ℝ) + 1 ≤ C₁ * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (M : ℝ) ≤ (M₀ : ℝ) + (2 * (N : ℝ) / γ) ^ (1 / ((d - 4 : ℕ) : ℝ)) := by
      simp only [M]; push_cast
      have h2 : ((Nat.floor ((2 * (N : ℝ) / γ) ^ (1 / ((d - 4 : ℕ) : ℝ))) : ℕ) : ℝ)
          ≤ (2 * (N : ℝ) / γ) ^ (1 / ((d - 4 : ℕ) : ℝ)) := Nat.floor_le (by positivity)
      linarith
    have hNhalf : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have h2 : (2 * (N : ℝ) / γ) ^ (1 / ((d - 4 : ℕ) : ℝ))
        ≤ (1 + 2 / γ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h2a : (2 * (N : ℝ) / γ) ^ (1 / ((d - 4 : ℕ) : ℝ))
          ≤ (max 1 (2 * (N : ℝ) / γ)) ^ (1 / ((d - 4 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by positivity)
      have h2b : (max 1 (2 * (N : ℝ) / γ)) ^ (1 / ((d - 4 : ℕ) : ℝ))
          ≤ (max 1 (2 * (N : ℝ) / γ)) ^ (1 / 2 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
        have h2b' : (1 : ℝ) / ((d - 4 : ℕ) : ℝ) ≤ 1 / 2 := by
          have h2b'' : (2 : ℝ) ≤ ((d - 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d - 4)
          exact one_div_le_one_div_of_le (by norm_num) h2b''
        exact h2b'
      have h2c : max 1 (2 * (N : ℝ) / γ) ≤ (1 + 2 / γ) * (N : ℝ) := by
        have h2c' : 2 * (N : ℝ) / γ = (2 / γ) * (N : ℝ) := by ring
        rw [max_le_iff]
        constructor
        · have h2c'' : 0 ≤ 2 / γ := by positivity
          nlinarith
        · rw [h2c']
          have h2c'' : 0 ≤ (N : ℝ) := by positivity
          nlinarith
      have h2d : (max 1 (2 * (N : ℝ) / γ)) ^ (1 / 2 : ℝ)
          ≤ ((1 + 2 / γ) * (N : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h2c (by positivity)
      have h2e : ((1 + 2 / γ) * (N : ℝ)) ^ (1 / 2 : ℝ)
          = (1 + 2 / γ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
        Real.mul_rpow (by positivity) (by positivity)
      linarith
    have h3 : (M₀ : ℝ) + 1 ≤ ((M₀ : ℝ) + 1) * (N : ℝ) ^ (1 / 2 : ℝ) :=
      le_mul_of_one_le_right (by positivity) hNhalf
    simp only [C₁]
    linarith
  have hfin : (2 * η + 3) * ((M : ℝ) + 1) ≤ (2 * η + 3) * C₁ * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hMle (by positivity : (0 : ℝ) ≤ 2 * η + 3)
    linarith
  linarith

set_option maxHeartbeats 4000000 in

theorem strip_card_le_d4_square {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 6 ≤ f.totalDegree)
    {r u₀ a b κ : ℝ} (hr0 : 0 ≤ r) (hκ : 0 ≤ κ) {R S₁ : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    (hR : 0 < R.eval r)
    (hφsq : ∀ u : ℝ, R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r
      = R.eval r * (u - u₀) ^ 2)
    (hψ : ∀ u : ℝ, |u - u₀| ≤ 1 →
      |R.derivative.eval r * u ^ 3 + S₁.derivative.eval r * u ^ 2
        + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).derivative.eval r * u
        + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 3) f)).eval r
        - a * (u - u₀)| ≤ κ * |u - u₀|)
    (hχ : ∀ u : ℝ, |u - u₀| ≤ 1 →
      b - κ ≤ R.derivative.derivative.eval r / 2 * u ^ 4
        + S₁.derivative.derivative.eval r / 2 * u ^ 3
        + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).derivative.derivative.eval r
          / 2 * u ^ 2
        + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 3) f)).derivative.eval r * u
        + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 4) f)).eval r)
    (hdisc : (|a| + κ) ^ 2 < 4 * R.eval r * (b - κ)) :
    ∃ (δ K : ℝ), 0 < δ ∧ 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
        ≤ K * (N : ℝ) ^ (2 / 3 : ℝ) := by
  set ρ : ℝ := 1 / 2
  have hρ : 0 < ρ := by simp only [ρ]; norm_num
  set η : ℝ := 2 * |u₀| + 1
  have hη : 0 < η := by simp only [η]; positivity
  have hφC : ∀ u : ℝ, η ≤ |u| → (R.eval r / 4) * u ^ 2 ≤ R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r := by
    intro u hu
    rw [hφsq u]
    have h1 : |u| / 2 ≤ |u - u₀| := by
      have h1a : |u| - |u₀| ≤ |u - u₀| := abs_sub_abs_le_abs_sub u u₀
      have h1c : |u₀| ≤ |u| / 2 := by
        simp only [η] at hu
        linarith [abs_nonneg u₀]
      linarith
    have h2 : u ^ 2 / 4 ≤ (u - u₀) ^ 2 := by
      have h2a : (|u| / 2) ^ 2 ≤ |u - u₀| ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have h2b : (|u| / 2) ^ 2 = u ^ 2 / 4 := by
        rw [div_pow, sq_abs]
        ring
      have h2c : |u - u₀| ^ 2 = (u - u₀) ^ 2 := sq_abs (u - u₀)
      linarith
    have h3 : (R.eval r / 4) * u ^ 2 ≤ R.eval r * (u - u₀) ^ 2 := by
      have h3a : 0 ≤ R.eval r := le_of_lt hR
      have h3b := mul_le_mul_of_nonneg_left h2 h3a
      linarith
    exact h3
  obtain ⟨δ, K_C, hδ, hK_C0, hC⟩ :=
    strip_card_le_d2_far f hbij (by omega) hr0 hQ hP1 (by positivity) hη hφC
  have hφA : ∀ u : ℝ, |u| ≤ η → ρ ≤ |u - u₀| → R.eval r * ρ ^ 2 ≤ R.eval r * u ^ 2
      + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r := by
    intro u _ h2
    rw [hφsq u]
    have h3 : ρ ^ 2 ≤ (u - u₀) ^ 2 := by
      have h3a : ρ ^ 2 ≤ |u - u₀| ^ 2 := pow_le_pow_left₀ (le_of_lt hρ) h2 2
      rwa [sq_abs] at h3a
    exact mul_le_mul_of_nonneg_left h3 (le_of_lt hR)
  obtain ⟨K_A, hK_A0, hA⟩ :=
    strip_card_le_d2_hole f hbij (by omega) hr0 hQ hP1 (by positivity) hη hφA
  have hψB : ∀ u : ℝ, |u - u₀| ≤ ρ →
      |R.derivative.eval r * u ^ 3 + S₁.derivative.eval r * u ^ 2
        + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).derivative.eval r * u
        + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 3) f)).eval r
        - a * (u - u₀)| ≤ κ * |u - u₀| := by
    intro u hu
    have hu' : |u - u₀| ≤ 1 := by simp only [ρ] at hu; linarith
    exact hψ u hu'
  have hχB : ∀ u : ℝ, |u - u₀| ≤ ρ →
      b - κ ≤ R.derivative.derivative.eval r / 2 * u ^ 4
        + S₁.derivative.derivative.eval r / 2 * u ^ 3
        + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).derivative.derivative.eval r
          / 2 * u ^ 2
        + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 3) f)).derivative.eval r * u
        + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 4) f)).eval r := by
    intro u hu
    have hu' : |u - u₀| ≤ 1 := by simp only [ρ] at hu; linarith
    exact hχ u hu'
  obtain ⟨K_B, hK_B0, hB⟩ :=
    strip_card_le_d4_hole f hbij hd hr0 hη hρ hκ hQ hP1 hR hφsq hψB hχB hdisc
  refine ⟨δ, K_A + K_B + K_C, hδ, by linarith [hK_A0, hK_B0, hK_C0], fun N hN => ?_⟩
  set T := (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))
  set TA := (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η ∧
      ρ ≤ |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀|)
  set TB := (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η ∧
      |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀| ≤ ρ)
  set TC := (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      η ≤ |(z.2 : ℝ) - r * (z.1 : ℝ)| ∧
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))
  have hsub : T ⊆ TA ∪ TB ∪ TC := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
    rw [Finset.mem_union, Finset.mem_union]
    by_cases h1 : |(z.2 : ℝ) - r * (z.1 : ℝ)| < η
    · by_cases h2 : |(z.2 : ℝ) - r * (z.1 : ℝ) - u₀| ≤ ρ
      · left; right
        exact Finset.mem_filter.mpr ⟨hz1, h1, h2⟩
      · left; left
        exact Finset.mem_filter.mpr ⟨hz1, h1, le_of_lt (not_le.mp h2)⟩
    · right
      exact Finset.mem_filter.mpr ⟨hz1, not_lt.mp h1, hz2⟩
  have hcard : (T.card : ℝ) ≤ (TA.card : ℝ) + (TB.card : ℝ) + (TC.card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (TA ∪ TB) TC
    have h3 := Finset.card_union_le TA TB
    have h4 : (T.card : ℝ) ≤ ((TA ∪ TB ∪ TC).card : ℝ) := by exact_mod_cast h1
    have h5 : ((TA ∪ TB ∪ TC).card : ℝ) ≤ ((TA ∪ TB).card : ℝ) + (TC.card : ℝ) := by
      exact_mod_cast h2
    have h6 : ((TA ∪ TB).card : ℝ) ≤ (TA.card : ℝ) + (TB.card : ℝ) := by exact_mod_cast h3
    linarith
  have hAc : (TA.card : ℝ) ≤ K_A * (N : ℝ) ^ (1 / 2 : ℝ) := hA N hN
  have hBc : (TB.card : ℝ) ≤ K_B * (N : ℝ) ^ (1 / 2 : ℝ) := hB N hN
  have hCc : (TC.card : ℝ) ≤ K_C * (N : ℝ) ^ (2 / 3 : ℝ) := hC N hN
  have hNhalf : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
    norm_num
  have hA' : K_A * (N : ℝ) ^ (1 / 2 : ℝ) ≤ K_A * (N : ℝ) ^ (2 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left hNhalf hK_A0
  have hB' : K_B * (N : ℝ) ^ (1 / 2 : ℝ) ≤ K_B * (N : ℝ) ^ (2 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left hNhalf hK_B0
  have hK : (K_A + K_B + K_C) * (N : ℝ) ^ (2 / 3 : ℝ)
      = K_A * (N : ℝ) ^ (2 / 3 : ℝ) + K_B * (N : ℝ) ^ (2 / 3 : ℝ)
        + K_C * (N : ℝ) ^ (2 / 3 : ℝ) := by ring
  linarith

set_option maxHeartbeats 2000000 in

theorem strip_raw_d3_gen_cube (f : MvPolynomial (Fin 2) ℝ)
    {r : ℝ} {R S₁ S₉ : Polynomial ℝ} {ε : ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    (hd : 4 ≤ f.totalDegree) (α : ℝ)
    (hR : R = (Polynomial.X - Polynomial.C r) * S₉)
    (hS₉ : ∀ s ∈ Set.Icc (0 : ℝ) α, ε ≤ S₉.eval s)
    (hsign : ∀ m n : ℕ, 1 ≤ m → (n : ℝ) ≤ α * (m : ℝ) → 0 ≤ (n : ℝ) - r * (m : ℝ)) :
    ∃ (B₄ B₃ B₂ C₀ : ℝ), 0 ≤ B₄ ∧ 0 ≤ B₃ ∧ 0 ≤ B₂ ∧ 0 ≤ C₀ ∧
      ∀ m n : ℕ, 1 ≤ m → (n : ℝ) ≤ α * (m : ℝ) →
        (S₁.eval r * ((n : ℝ) - r * (m : ℝ))
          + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r)
            * (m : ℝ) ^ (f.totalDegree - 2)
          + (ε * ((n : ℝ) - r * (m : ℝ)) ^ 3
              + S₁.derivative.eval r * ((n : ℝ) - r * (m : ℝ)) ^ 2
              + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).derivative.eval r
                * ((n : ℝ) - r * (m : ℝ))
              + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 3) f)).eval r)
            * (m : ℝ) ^ (f.totalDegree - 3)
          - (B₄ * |(n : ℝ) - r * (m : ℝ)| ^ 3
              + B₃ * ((n : ℝ) - r * (m : ℝ)) ^ 2 + B₂ * |(n : ℝ) - r * (m : ℝ)| + C₀)
            * (m : ℝ) ^ (f.totalDegree - 4)
        ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
  set d := f.totalDegree
  set P : ℕ → Polynomial ℝ := fun i => sliceOne (MvPolynomial.homogeneousComponent i f)
  set b₁ : ℝ := S₁.eval r
  set b₂ : ℝ := (P (d - 2)).eval r
  set b₃ : ℝ := (P (d - 3)).eval r
  set b₆ : ℝ := S₁.derivative.eval r
  set b₇ : ℝ := (P (d - 2)).derivative.eval r
  have hBex : ∀ i, ∃ Bi : ℝ, 0 ≤ Bi ∧ ∀ s ∈ Set.Icc (0 : ℝ) α, |(P i).eval s| ≤ Bi := by
    intro i
    obtain ⟨Bi, hBi⟩ := isCompact_Icc.exists_bound_of_continuousOn (P i).continuous.continuousOn
    refine ⟨max Bi 0, le_max_right _ _, fun s hs => ?_⟩
    have h1 := hBi s hs
    have h2 : |(P i).eval s| ≤ Bi := by simpa [Real.norm_eq_abs] using h1
    exact le_trans h2 (le_max_left _ _)
  choose B hB0 hB using hBex
  obtain ⟨S₂, hS₂⟩ : ∃ S₂ : Polynomial ℝ, S₁ = (Polynomial.X - Polynomial.C r) * S₂ + Polynomial.C b₁ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ S₁ - Polynomial.C b₁ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [b₁])
    obtain ⟨S₂, hS₂⟩ := h1
    exact ⟨S₂, by linear_combination hS₂⟩
  obtain ⟨S₆, hS₆⟩ : ∃ S₆ : Polynomial ℝ, S₂ = (Polynomial.X - Polynomial.C r) * S₆ + Polynomial.C (S₂.eval r) := by
    have h1 : Polynomial.X - Polynomial.C r ∣ S₂ - Polynomial.C (S₂.eval r) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp)
    obtain ⟨S₆, hS₆⟩ := h1
    exact ⟨S₆, by linear_combination hS₆⟩
  obtain ⟨S₃, hS₃⟩ : ∃ S₃ : Polynomial ℝ, P (d - 2) = (Polynomial.X - Polynomial.C r) * S₃ + Polynomial.C b₂ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ P (d - 2) - Polynomial.C b₂ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [b₂])
    obtain ⟨S₃, hS₃⟩ := h1
    exact ⟨S₃, by linear_combination hS₃⟩
  obtain ⟨S₇, hS₇⟩ : ∃ S₇ : Polynomial ℝ, S₃ = (Polynomial.X - Polynomial.C r) * S₇ + Polynomial.C (S₃.eval r) := by
    have h1 : Polynomial.X - Polynomial.C r ∣ S₃ - Polynomial.C (S₃.eval r) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp)
    obtain ⟨S₇, hS₇⟩ := h1
    exact ⟨S₇, by linear_combination hS₇⟩
  obtain ⟨S₈, hS₈⟩ : ∃ S₈ : Polynomial ℝ, P (d - 3) = (Polynomial.X - Polynomial.C r) * S₈ + Polynomial.C b₃ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ P (d - 3) - Polynomial.C b₃ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [b₃])
    obtain ⟨S₈, hS₈⟩ := h1
    exact ⟨S₈, by linear_combination hS₈⟩
  have hb₆ : S₂.eval r = b₆ := by
    have h1 : S₁.derivative = S₂ + (Polynomial.X - Polynomial.C r) * S₂.derivative := by
      conv_lhs => rw [hS₂]
      simp [Polynomial.derivative_mul]
    simp only [b₆]
    rw [h1]
    simp
  have hb₇ : S₃.eval r = b₇ := by
    have h1 : (P (d - 2)).derivative = S₃ + (Polynomial.X - Polynomial.C r) * S₃.derivative := by
      conv_lhs => rw [hS₃]
      simp [Polynomial.derivative_mul]
    simp only [b₇]
    rw [h1]
    simp
  obtain ⟨B₄, hB₄0, hB₄⟩ := exists_bound_Icc S₆ α
  obtain ⟨B₃, hB₃0, hB₃⟩ := exists_bound_Icc S₇ α
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_bound_Icc S₈ α
  set C₀ : ℝ := ∑ i ∈ Finset.range (d - 3), B i
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg (fun i _ => hB0 i)
  refine ⟨B₄, B₃, B₂, C₀, hB₄0, hB₃0, hB₂0, hC₀, fun m n hm1 hmn => ?_⟩
  have hmp : (0 : ℝ) < (m : ℝ) := by positivity
  set s : ℝ := (n : ℝ) / (m : ℝ)
  have hs0 : 0 ≤ s := by positivity
  have hsα : s ≤ α := by simp only [s]; rw [div_le_iff₀ hmp]; linarith
  set u : ℝ := (n : ℝ) - r * (m : ℝ)
  set t : ℝ := s - r
  have ht_eq : t = u / (m : ℝ) := by simp only [t, s, u]; field_simp
  have hpm3 : (m : ℝ) ^ (d - 3) = (m : ℝ) ^ (d - 4) * (m : ℝ) := by
    have : d - 3 = (d - 4) + 1 := by omega
    conv_lhs => rw [this]
    exact pow_succ _ _
  have hpm2 : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 3) * (m : ℝ) := by
    have : d - 2 = (d - 3) + 1 := by omega
    conv_lhs => rw [this]
    exact pow_succ _ _
  have hsplit : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f
      = (m : ℝ) ^ d * (P d).eval s + (m : ℝ) ^ (d - 1) * (P (d - 1)).eval s
        + (m : ℝ) ^ (d - 2) * (P (d - 2)).eval s + (m : ℝ) ^ (d - 3) * (P (d - 3)).eval s
        + ∑ i ∈ Finset.range (d - 3), (m : ℝ) ^ i * (P i).eval s := by
    rw [eval_eq_sum_pow_mul_slice f m n (by omega)]
    have h1 : d + 1 = (d - 3) + 1 + 1 + 1 + 1 := by omega
    have h2 : (d - 3) + 1 = d - 2 := by omega
    have h3 : (d - 3) + 1 + 1 = d - 1 := by omega
    have h4 : (d - 3) + 1 + 1 + 1 = d := by omega
    conv_lhs => rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    simp only [h2, h3, h4, s, P]
    ring
  have hQterm : (m : ℝ) ^ d * (P d).eval s ≥ ε * u ^ 3 * (m : ℝ) ^ (d - 3) := by
    have hQ' : P d = (Polynomial.X - Polynomial.C r) ^ 2 * R := hQ
    have h1 : (P d).eval s = t ^ 2 * R.eval s := by rw [hQ']; simp [t]
    have h2 : R.eval s = t * S₉.eval s := by
      conv_lhs => rw [hR]
      simp [t]
    rw [h1, h2]
    have h3 : (m : ℝ) ^ d * (t ^ 2 * (t * S₉.eval s))
        = S₉.eval s * u ^ 3 * (m : ℝ) ^ (d - 3) := by
      have h1' : (m : ℝ) ^ d = (m : ℝ) ^ (d - 3) * (m : ℝ) ^ 3 := by
        have : d = (d - 3) + 3 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 3 ≠ 0 := by positivity
      field_simp
    rw [h3]
    simp only [s]
    have h4 : ε ≤ S₉.eval s := hS₉ s ⟨hs0, hsα⟩
    have h5b : 0 ≤ u ^ 3 := pow_nonneg (hsign m n hm1 hmn) 3
    have h5c := mul_le_mul_of_nonneg_left h4 h5b
    have h5d := mul_le_mul_of_nonneg_right h5c (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 3))
    have h5e : S₉.eval ((n : ℝ) / (m : ℝ)) * u ^ 3 * (m : ℝ) ^ (d - 3)
        = u ^ 3 * S₉.eval ((n : ℝ) / (m : ℝ)) * (m : ℝ) ^ (d - 3) := by ring
    have h5f : ε * u ^ 3 * (m : ℝ) ^ (d - 3) = u ^ 3 * ε * (m : ℝ) ^ (d - 3) := by ring
    rw [h5e, h5f]
    exact h5d
  have hP1term : (m : ℝ) ^ (d - 1) * (P (d - 1)).eval s
      ≥ u * (m : ℝ) ^ (d - 2) * b₁ + u ^ 2 * (m : ℝ) ^ (d - 3) * b₆
        - B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 4) := by
    have hP1' : P (d - 1) = (Polynomial.X - Polynomial.C r) * S₁ := hP1
    have h1 : (P (d - 1)).eval s = t * S₁.eval s := by rw [hP1']; simp [t]
    have h2 : S₁.eval s = t ^ 2 * S₆.eval s + t * S₂.eval r + b₁ := by
      have h2a : S₂.eval s = t * S₆.eval s + S₂.eval r := by
        conv_lhs => rw [hS₆]
        simp [t]
      conv_lhs => rw [hS₂]
      have h2b : ((Polynomial.X - Polynomial.C r) * S₂ + Polynomial.C b₁).eval s
          = (s - r) * S₂.eval s + b₁ := by simp
      rw [h2b, h2a]
      simp only [t, b₁]
      ring
    rw [h1, h2]
    have h3a : (m : ℝ) ^ (d - 1) * t ^ 3 * S₆.eval s = u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval s := by
      have h1' : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 4) * (m : ℝ) ^ 3 := by
        have : d - 1 = (d - 4) + 3 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 3 ≠ 0 := by positivity
      field_simp
    have h3b : (m : ℝ) ^ (d - 1) * t ^ 2 * S₂.eval r = u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval r := by
      have h1' : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 3) * (m : ℝ) ^ 2 := by
        have : d - 1 = (d - 3) + 2 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    have h3c : (m : ℝ) ^ (d - 1) * t * b₁ = u * (m : ℝ) ^ (d - 2) * b₁ := by
      have h1' : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 2) * (m : ℝ) := by
        have : d - 1 = (d - 2) + 1 := by omega
        conv_lhs => rw [this]
        exact pow_succ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ≠ 0 := ne_of_gt hmp
      field_simp
    have h3 : (m : ℝ) ^ (d - 1) * (t * (t ^ 2 * S₆.eval s + t * S₂.eval r + b₁))
        = u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval s + u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval r
          + u * (m : ℝ) ^ (d - 2) * b₁ := by
      calc (m : ℝ) ^ (d - 1) * (t * (t ^ 2 * S₆.eval s + t * S₂.eval r + b₁))
          = (m : ℝ) ^ (d - 1) * t ^ 3 * S₆.eval s + (m : ℝ) ^ (d - 1) * t ^ 2 * S₂.eval r
            + (m : ℝ) ^ (d - 1) * t * b₁ := by ring
        _ = u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval s + u ^ 2 * (m : ℝ) ^ (d - 3) * S₂.eval r
            + u * (m : ℝ) ^ (d - 2) * b₁ := by rw [h3a, h3b, h3c]
    rw [h3, hb₆]
    have h4 : u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval s ≥ -B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 4) := by
      have h4a : |S₆.eval s| ≤ B₄ := hB₄ s ⟨hs0, hsα⟩
      have h4b : |u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval s|
          = |u| ^ 3 * (m : ℝ) ^ (d - 4) * |S₆.eval s| := by
        have h4c : |(m : ℝ) ^ (d - 4)| = (m : ℝ) ^ (d - 4) := abs_of_nonneg (by positivity)
        rw [abs_mul, abs_mul, abs_pow, h4c]
      have h4d : |u ^ 3 * (m : ℝ) ^ (d - 4) * S₆.eval s| ≤ B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 4) := by
        rw [h4b]
        have h4e : 0 ≤ |u| ^ 3 * (m : ℝ) ^ (d - 4) := by positivity
        have h4f := mul_le_mul_of_nonneg_left h4a h4e
        linarith
      have h4g := (abs_le.mp h4d).1
      linarith
    linarith
  have hP2term : (m : ℝ) ^ (d - 2) * (P (d - 2)).eval s
      ≥ (m : ℝ) ^ (d - 2) * b₂ + u * (m : ℝ) ^ (d - 3) * b₇
        - B₃ * u ^ 2 * (m : ℝ) ^ (d - 4) := by
    have h1 : (P (d - 2)).eval s = t ^ 2 * S₇.eval s + t * S₃.eval r + b₂ := by
      have h1a : S₃.eval s = t * S₇.eval s + S₃.eval r := by
        conv_lhs => rw [hS₇]
        simp [t]
      conv_lhs => rw [hS₃]
      have h1b : ((Polynomial.X - Polynomial.C r) * S₃ + Polynomial.C b₂).eval s
          = (s - r) * S₃.eval s + b₂ := by simp
      rw [h1b, h1a]
      simp only [t, b₂]
      ring
    rw [h1]
    have h2a : (m : ℝ) ^ (d - 2) * t ^ 2 * S₇.eval s = u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval s := by
      have h1' : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 4) * (m : ℝ) ^ 2 := by
        have : d - 2 = (d - 4) + 2 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    have h2b : (m : ℝ) ^ (d - 2) * t * S₃.eval r = u * (m : ℝ) ^ (d - 3) * S₃.eval r := by
      rw [hpm2, ht_eq]
      have h2' : (m : ℝ) ≠ 0 := ne_of_gt hmp
      field_simp
    have h2 : (m : ℝ) ^ (d - 2) * (t ^ 2 * S₇.eval s + t * S₃.eval r + b₂)
        = u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval s + u * (m : ℝ) ^ (d - 3) * S₃.eval r
          + (m : ℝ) ^ (d - 2) * b₂ := by
      calc (m : ℝ) ^ (d - 2) * (t ^ 2 * S₇.eval s + t * S₃.eval r + b₂)
          = (m : ℝ) ^ (d - 2) * t ^ 2 * S₇.eval s + (m : ℝ) ^ (d - 2) * t * S₃.eval r
            + (m : ℝ) ^ (d - 2) * b₂ := by ring
        _ = u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval s + u * (m : ℝ) ^ (d - 3) * S₃.eval r
            + (m : ℝ) ^ (d - 2) * b₂ := by rw [h2a, h2b]
    rw [h2, hb₇]
    have h3 : u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval s ≥ -B₃ * u ^ 2 * (m : ℝ) ^ (d - 4) := by
      have h3a : |S₇.eval s| ≤ B₃ := hB₃ s ⟨hs0, hsα⟩
      have h3b : |u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval s|
          = u ^ 2 * (m : ℝ) ^ (d - 4) * |S₇.eval s| := by
        have h3c : |(m : ℝ) ^ (d - 4)| = (m : ℝ) ^ (d - 4) := abs_of_nonneg (by positivity)
        have h3d : |u ^ 2| = u ^ 2 := by rw [abs_pow, sq_abs]
        rw [abs_mul, abs_mul, h3d, h3c]
      have h3e : |u ^ 2 * (m : ℝ) ^ (d - 4) * S₇.eval s| ≤ B₃ * u ^ 2 * (m : ℝ) ^ (d - 4) := by
        rw [h3b]
        have h3f : 0 ≤ u ^ 2 * (m : ℝ) ^ (d - 4) := by positivity
        have h3g := mul_le_mul_of_nonneg_left h3a h3f
        linarith
      have h3h := (abs_le.mp h3e).1
      linarith
    linarith
  have hP3term : (m : ℝ) ^ (d - 3) * (P (d - 3)).eval s
      ≥ (m : ℝ) ^ (d - 3) * b₃ - B₂ * |u| * (m : ℝ) ^ (d - 4) := by
    have h1 : (P (d - 3)).eval s = t * S₈.eval s + b₃ := by
      conv_lhs => rw [hS₈]
      simp [t, b₃]
    rw [h1]
    have h2 : (m : ℝ) ^ (d - 3) * (t * S₈.eval s + b₃)
        = u * (m : ℝ) ^ (d - 4) * S₈.eval s + (m : ℝ) ^ (d - 3) * b₃ := by
      rw [hpm3, ht_eq]
      have h2b : (m : ℝ) ≠ 0 := ne_of_gt hmp
      field_simp
    rw [h2]
    have h3 : u * (m : ℝ) ^ (d - 4) * S₈.eval s ≥ -B₂ * |u| * (m : ℝ) ^ (d - 4) := by
      have h3a : |S₈.eval s| ≤ B₂ := hB₂ s ⟨hs0, hsα⟩
      have h3b : |u * (m : ℝ) ^ (d - 4) * S₈.eval s| = |u| * (m : ℝ) ^ (d - 4) * |S₈.eval s| := by
        have h3c : |(m : ℝ) ^ (d - 4)| = (m : ℝ) ^ (d - 4) := abs_of_nonneg (by positivity)
        rw [abs_mul, abs_mul, h3c]
      have h3d : |u * (m : ℝ) ^ (d - 4) * S₈.eval s| ≤ B₂ * |u| * (m : ℝ) ^ (d - 4) := by
        rw [h3b]
        have h3e : 0 ≤ |u| * (m : ℝ) ^ (d - 4) := by positivity
        have h3f := mul_le_mul_of_nonneg_left h3a h3e
        linarith
      have h3g := (abs_le.mp h3d).1
      linarith
    linarith
  have hlow : -(C₀ * (m : ℝ) ^ (d - 4))
      ≤ ∑ i ∈ Finset.range (d - 3), (m : ℝ) ^ i * (P i).eval s := by
    have h1 : |∑ i ∈ Finset.range (d - 3), (m : ℝ) ^ i * (P i).eval s|
        ≤ ∑ i ∈ Finset.range (d - 3), |(m : ℝ) ^ i * (P i).eval s| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i ∈ Finset.range (d - 3), |(m : ℝ) ^ i * (P i).eval s| ≤ C₀ * (m : ℝ) ^ (d - 4) := by
      simp only [C₀]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ d - 4 := by have := Finset.mem_range.mp hi; omega
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have h3 : |(P i).eval s| ≤ B i := hB i s ⟨hs0, hsα⟩
      have h4 : (m : ℝ) ^ i ≤ (m : ℝ) ^ (d - 4) :=
        pow_le_pow_right₀ (by exact_mod_cast hm1) hi'
      calc (m : ℝ) ^ i * |(P i).eval s| ≤ (m : ℝ) ^ i * B i :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ (m : ℝ) ^ (d - 4) * B i := mul_le_mul_of_nonneg_right h4 (hB0 i)
        _ = B i * (m : ℝ) ^ (d - 4) := by ring
    have h3 := (abs_le.mp (le_trans h1 h2)).1
    linarith
  have hcomb1 : (S₁.eval r * u + (P (d - 2)).eval r) * (m : ℝ) ^ (d - 2)
      = u * (m : ℝ) ^ (d - 2) * b₁ + (m : ℝ) ^ (d - 2) * b₂ := by
    simp only [b₁, b₂]
    ring
  have hcomb2 : (ε * u ^ 3 + S₁.derivative.eval r * u ^ 2
      + (P (d - 2)).derivative.eval r * u + (P (d - 3)).eval r) * (m : ℝ) ^ (d - 3)
      = ε * u ^ 3 * (m : ℝ) ^ (d - 3)
        + u ^ 2 * (m : ℝ) ^ (d - 3) * b₆
        + u * (m : ℝ) ^ (d - 3) * b₇ + (m : ℝ) ^ (d - 3) * b₃ := by
    simp only [b₆, b₇, b₃]
    ring
  have hcomb3 : (B₄ * |u| ^ 3 + B₃ * u ^ 2 + B₂ * |u| + C₀) * (m : ℝ) ^ (d - 4)
      = B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 4) + B₃ * u ^ 2 * (m : ℝ) ^ (d - 4)
        + B₂ * |u| * (m : ℝ) ^ (d - 4) + C₀ * (m : ℝ) ^ (d - 4) := by ring
  linarith [hsplit, hQterm, hP1term, hP2term, hP3term, hlow, hcomb1, hcomb2, hcomb3]

set_option maxHeartbeats 4000000 in

theorem strip_card_le_d2_pos {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 5 ≤ f.totalDegree)
    {r η ε c : ℝ} (hr0 : 0 ≤ r) (hη : 0 < η) (hε : 0 < ε) (hc : 0 < c) {R S₁ : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    (hφA : ∀ u : ℝ, |u| ≤ η → ε ≤ R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r)
    (hφC : ∀ u : ℝ, η ≤ |u| → c * u ^ 2 ≤ R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r) :
    ∃ (δ K : ℝ), 0 < δ ∧ 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
        ≤ K * (N : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨K_A, hK_A0, hA⟩ :=
    strip_card_le_d2_const f hbij (by omega) hr0 hQ hP1 hε hη hφA
  obtain ⟨δ, K_C, hδ, hK_C0, hC⟩ :=
    strip_card_le_d2_far f hbij (by omega) hr0 hQ hP1 hc hη hφC
  refine ⟨δ, K_A + K_C, hδ, by linarith [hK_A0, hK_C0], fun N hN => ?_⟩
  set T := (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))
  set TA := (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η)
  set TC := (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      η ≤ |(z.2 : ℝ) - r * (z.1 : ℝ)| ∧
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))
  have hsub : T ⊆ TA ∪ TC := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
    rw [Finset.mem_union]
    by_cases h1 : |(z.2 : ℝ) - r * (z.1 : ℝ)| < η
    · left
      exact Finset.mem_filter.mpr ⟨hz1, h1⟩
    · right
      exact Finset.mem_filter.mpr ⟨hz1, not_lt.mp h1, hz2⟩
  have hcard : (T.card : ℝ) ≤ (TA.card : ℝ) + (TC.card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le TA TC
    have h3 : (T.card : ℝ) ≤ ((TA ∪ TC).card : ℝ) := by exact_mod_cast h1
    have h4 : ((TA ∪ TC).card : ℝ) ≤ (TA.card : ℝ) + (TC.card : ℝ) := by exact_mod_cast h2
    linarith
  have hAc : (TA.card : ℝ) ≤ K_A * (N : ℝ) ^ (1 / 2 : ℝ) := hA N hN
  have hCc : (TC.card : ℝ) ≤ K_C * (N : ℝ) ^ (2 / 3 : ℝ) := hC N hN
  have hNhalf : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
    norm_num
  have hA' : K_A * (N : ℝ) ^ (1 / 2 : ℝ) ≤ K_A * (N : ℝ) ^ (2 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left hNhalf hK_A0
  have hK : (K_A + K_C) * (N : ℝ) ^ (2 / 3 : ℝ)
      = K_A * (N : ℝ) ^ (2 / 3 : ℝ) + K_C * (N : ℝ) ^ (2 / 3 : ℝ) := by ring
  linarith

set_option maxHeartbeats 4000000 in

theorem strip_card_le_d2_far_d4 {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 4 ≤ f.totalDegree)
    {r : ℝ} (hr0 : 0 ≤ r) {R S₁ : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hφ : ∀ u : ℝ, η ≤ |u| → c * u ^ 2 ≤ R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r) :
    ∃ (δ K : ℝ), 0 < δ ∧ 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          η ≤ |(z.2 : ℝ) - r * (z.1 : ℝ)| ∧
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
        ≤ K * (N : ℝ) ^ (3 / 4 : ℝ) := by
  set d := f.totalDegree
  obtain ⟨B₄, B₂, B₃, C₀, hB₄0, hB₂0, hB₃0, hC₀0, hraw⟩ :=
    strip_raw_d2_gen f hQ hP1 (by omega) α
  set M₀ : ℕ := max (Nat.ceil (8 * B₂ / c) + 1)
    (max (Nat.ceil (8 * B₃ / (c * η)) + 1) (Nat.ceil (8 * C₀ / (c * η ^ 2)) + 1))
  have hM₀1 : 1 ≤ M₀ := by
    have : Nat.ceil (8 * B₂ / c) + 1 ≤ M₀ := le_max_left _ _
    omega
  set δ : ℝ := min (min 1 (c / (8 * (B₄ + 1)))) ((1 / (c * (M₀ : ℝ) ^ d)) ^ (1 / 2 : ℝ))
  have hδ : 0 < δ := lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
  have hδB : δ ≤ c / (8 * (B₄ + 1)) := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδM : δ ≤ (1 / (c * (M₀ : ℝ) ^ d)) ^ (1 / 2 : ℝ) := min_le_right _ _
  set C₁ : ℝ := (M₀ : ℝ) + 1 + (1 + 2 / (c * η ^ 2)) ^ (1 / 2 : ℝ)
  have hC₁ : 0 ≤ C₁ := by positivity
  set W : ℝ := δ ^ (1 / 2 : ℝ) * (2 / c) ^ (1 / 4 : ℝ)
  have hW0 : 0 ≤ W := by positivity
  refine ⟨δ, (2 * W + 3) * C₁, hδ, by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set X : ℕ → ℝ := fun m => (2 * (N : ℝ) / (c * (m : ℝ) ^ (d - 2))) ^ (1 / 2 : ℝ)
  set w : ℕ → ℝ := fun m => Real.sqrt (δ * (m : ℝ) * X m)
  have hX0 : ∀ m : ℕ, 0 ≤ X m := fun m => by simp only [X]; positivity
  have hw0 : ∀ m : ℕ, 0 ≤ w m := fun m => by simp only [w]; exact Real.sqrt_nonneg _
  set M : ℕ := M₀ + Nat.floor ((2 * (N : ℝ) / (c * η ^ 2)) ^ (1 / ((d - 2 : ℕ) : ℝ)))
  have hlow_all : ∀ m n : ℕ, 1 ≤ m → M₀ ≤ m → (n : ℝ) ≤ α * (m : ℝ) →
      η ≤ |(n : ℝ) - r * (m : ℝ)| → |(n : ℝ) - r * (m : ℝ)| ≤ δ * (m : ℝ) →
      (c / 2) * ((n : ℝ) - r * (m : ℝ)) ^ 2 * (m : ℝ) ^ (d - 2)
        ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
    intro m n hm1 hM₀m hmn hlo huδ
    have hrawm := hraw m n hm1 hmn
    set u : ℝ := (n : ℝ) - r * (m : ℝ)
    have hφu : c * u ^ 2 ≤ R.eval r * u ^ 2 + S₁.eval r * u
        + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).eval r := hφ u hlo
    have hmp : (0 : ℝ) < (m : ℝ) := by positivity
    have hM₀m' : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM₀m
    have hpm : (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (d - 3) * (m : ℝ) := by
      have : d - 2 = (d - 3) + 1 := by omega
      conv_lhs => rw [this]
      exact pow_succ _ _
    have hE1 : B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 3) ≤ (c / 8) * u ^ 2 * (m : ℝ) ^ (d - 2) := by
      have h1 : |u| ^ 3 = |u| * u ^ 2 := by
        calc |u| ^ 3 = |u| * |u| ^ 2 := by ring
          _ = |u| * u ^ 2 := by rw [sq_abs]
      have h3 : B₄ * |u| ^ 3 * (m : ℝ) ^ (d - 3) = B₄ * |u| * (u ^ 2 * (m : ℝ) ^ (d - 3)) := by
        rw [h1]; ring
      rw [h3]
      have h5 : B₄ * |u| * (u ^ 2 * (m : ℝ) ^ (d - 3))
          ≤ B₄ * (δ * (m : ℝ)) * (u ^ 2 * (m : ℝ) ^ (d - 3)) := by
        have h5a : B₄ * |u| ≤ B₄ * (δ * (m : ℝ)) := mul_le_mul_of_nonneg_left huδ hB₄0
        exact mul_le_mul_of_nonneg_right h5a (by positivity)
      have h6 : B₄ * (δ * (m : ℝ)) * (u ^ 2 * (m : ℝ) ^ (d - 3))
          = (B₄ * δ) * u ^ 2 * ((m : ℝ) ^ (d - 3) * (m : ℝ)) := by ring
      have h7 : B₄ * δ ≤ c / 8 := by
        have h7b : B₄ * δ ≤ B₄ * (c / (8 * (B₄ + 1))) :=
          mul_le_mul_of_nonneg_left hδB hB₄0
        have h7c : B₄ * (c / (8 * (B₄ + 1))) ≤ c / 8 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          have h7d : 0 ≤ c := le_of_lt hc
          nlinarith
        linarith
      have h8 : (B₄ * δ) * u ^ 2 * ((m : ℝ) ^ (d - 3) * (m : ℝ))
          ≤ (c / 8) * u ^ 2 * ((m : ℝ) ^ (d - 3) * (m : ℝ)) := by
        have h8a : (B₄ * δ) * u ^ 2 ≤ (c / 8) * u ^ 2 :=
          mul_le_mul_of_nonneg_right h7 (sq_nonneg u)
        exact mul_le_mul_of_nonneg_right h8a (by positivity)
      rw [hpm]
      linarith
    have hE2 : B₂ * u ^ 2 * (m : ℝ) ^ (d - 3) ≤ (c / 8) * u ^ 2 * (m : ℝ) ^ (d - 2) := by
      have h1 : 8 * B₂ / c ≤ (m : ℝ) := by
        have h1a : 8 * B₂ / c ≤ (Nat.ceil (8 * B₂ / c) : ℝ) := Nat.le_ceil _
        have h1b : Nat.ceil (8 * B₂ / c) + 1 ≤ M₀ := le_max_left _ _
        have h1c : (Nat.ceil (8 * B₂ / c) : ℝ) + 1 ≤ (M₀ : ℝ) := by exact_mod_cast h1b
        linarith
      have h2 : B₂ ≤ (c / 8) * (m : ℝ) := by
        rw [div_le_iff₀ hc] at h1; linarith
      rw [hpm]
      have h4 : B₂ * (u ^ 2 * (m : ℝ) ^ (d - 3))
          ≤ ((c / 8) * (m : ℝ)) * (u ^ 2 * (m : ℝ) ^ (d - 3)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have h5 : ((c / 8) * (m : ℝ)) * (u ^ 2 * (m : ℝ) ^ (d - 3))
          = (c / 8) * u ^ 2 * ((m : ℝ) ^ (d - 3) * (m : ℝ)) := by ring
      linarith
    have hE3 : B₃ * |u| * (m : ℝ) ^ (d - 3) ≤ (c / 8) * u ^ 2 * (m : ℝ) ^ (d - 2) := by
      have h1 : 8 * B₃ / (c * η) ≤ (m : ℝ) := by
        have h1a : 8 * B₃ / (c * η) ≤ (Nat.ceil (8 * B₃ / (c * η)) : ℝ) := Nat.le_ceil _
        have h1b : Nat.ceil (8 * B₃ / (c * η)) + 1 ≤ M₀ :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        have h1c : (Nat.ceil (8 * B₃ / (c * η)) : ℝ) + 1 ≤ (M₀ : ℝ) := by exact_mod_cast h1b
        linarith
      have h2 : B₃ ≤ (c / 8) * (m : ℝ) * η := by
        rw [div_le_iff₀ (by positivity)] at h1; linarith
      have h3 : B₃ * |u| ≤ (c / 8) * (m : ℝ) * u ^ 2 := by
        have h3a : B₃ * |u| ≤ ((c / 8) * (m : ℝ) * η) * |u| :=
          mul_le_mul_of_nonneg_right h2 (abs_nonneg u)
        have h3b : ((c / 8) * (m : ℝ) * η) * |u| ≤ ((c / 8) * (m : ℝ)) * u ^ 2 := by
          have h3c : η * |u| ≤ u ^ 2 := by
            have h3d : η * |u| ≤ |u| * |u| := mul_le_mul_of_nonneg_right hlo (abs_nonneg u)
            have h3e : |u| * |u| = u ^ 2 := by
              calc |u| * |u| = |u| ^ 2 := by ring
                _ = u ^ 2 := sq_abs u
            linarith
          have h3f : 0 ≤ (c / 8) * (m : ℝ) := by positivity
          have h3g := mul_le_mul_of_nonneg_left h3c h3f
          linarith
        linarith
      rw [hpm]
      have h5 : B₃ * |u| * (m : ℝ) ^ (d - 3)
          ≤ ((c / 8) * (m : ℝ) * u ^ 2) * (m : ℝ) ^ (d - 3) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      have h6 : ((c / 8) * (m : ℝ) * u ^ 2) * (m : ℝ) ^ (d - 3)
          = (c / 8) * u ^ 2 * ((m : ℝ) ^ (d - 3) * (m : ℝ)) := by ring
      linarith
    have hE4 : C₀ * (m : ℝ) ^ (d - 3) ≤ (c / 8) * u ^ 2 * (m : ℝ) ^ (d - 2) := by
      have h1 : 8 * C₀ / (c * η ^ 2) ≤ (m : ℝ) := by
        have h1a : 8 * C₀ / (c * η ^ 2) ≤ (Nat.ceil (8 * C₀ / (c * η ^ 2)) : ℝ) := Nat.le_ceil _
        have h1b : Nat.ceil (8 * C₀ / (c * η ^ 2)) + 1 ≤ M₀ :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        have h1c : (Nat.ceil (8 * C₀ / (c * η ^ 2)) : ℝ) + 1 ≤ (M₀ : ℝ) := by exact_mod_cast h1b
        linarith
      have h2 : C₀ ≤ (c / 8) * (m : ℝ) * η ^ 2 := by
        rw [div_le_iff₀ (by positivity)] at h1; linarith
      have h3 : C₀ ≤ (c / 8) * (m : ℝ) * u ^ 2 := by
        have h3a : η ^ 2 ≤ u ^ 2 := by
          have h3b := pow_le_pow_left₀ (le_of_lt hη) hlo 2
          rwa [sq_abs] at h3b
        have h3d : 0 ≤ (c / 8) * (m : ℝ) := by positivity
        have h3e := mul_le_mul_of_nonneg_left h3a h3d
        linarith
      rw [hpm]
      have h5 : C₀ * (m : ℝ) ^ (d - 3)
          ≤ ((c / 8) * (m : ℝ) * u ^ 2) * (m : ℝ) ^ (d - 3) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      have h6 : ((c / 8) * (m : ℝ) * u ^ 2) * (m : ℝ) ^ (d - 3)
          = (c / 8) * u ^ 2 * ((m : ℝ) ^ (d - 3) * (m : ℝ)) := by ring
      linarith
    have h1 : c * u ^ 2 * (m : ℝ) ^ (d - 2)
        ≤ (R.eval r * u ^ 2 + S₁.eval r * u
            + (sliceOne (MvPolynomial.homogeneousComponent (d - 2) f)).eval r)
          * (m : ℝ) ^ (d - 2) :=
      mul_le_mul_of_nonneg_right hφu (by positivity)
    linarith
  have hmem : ∀ z ∈ (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      η ≤ |(z.2 : ℝ) - r * (z.1 : ℝ)| ∧
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ)),
      z.1 ≤ M ∧ |(z.2 : ℝ) - r * (z.1 : ℝ)| ≤ w z.1 := by
    intro z hz
    obtain ⟨hzL, hzS, hzS'⟩ := Finset.mem_filter.mp hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzL
    obtain ⟨hzSec, hzf⟩ := sectorInv_spec f hbij k
    have hkN : (k : ℝ) ≤ (N : ℝ) := by
      have : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact_mod_cast this
    set m : ℕ := (sectorInv f hbij k).1
    set n : ℕ := (sectorInv f hbij k).2
    have hmn : (n : ℝ) ≤ α * (m : ℝ) := hzSec
    have hstrip : |(n : ℝ) - r * (m : ℝ)| < δ * (m : ℝ) := hzS'
    have hlo : η ≤ |(n : ℝ) - r * (m : ℝ)| := hzS
    have hfN : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f ≤ (N : ℝ) := by rw [hzf]; exact hkN
    set u : ℝ := (n : ℝ) - r * (m : ℝ)
    have huδ : |u| ≤ δ * (m : ℝ) := le_of_lt hstrip
    have hm0 : m ≠ 0 := by
      intro h0
      have h0' : |(n : ℝ) - r * (m : ℝ)| < 0 := by
        have h0a := hstrip
        rw [h0] at h0a
        push_cast at h0a
        linarith
      linarith [abs_nonneg ((n : ℝ) - r * (m : ℝ))]
    have hm1 : 1 ≤ m := by omega
    have hmp : (0 : ℝ) < (m : ℝ) := by positivity
    have hXm : |u| ≤ X m := by
      by_cases hM₀m : M₀ ≤ m
      · have hlow := hlow_all m n hm1 hM₀m hmn hlo huδ
        have h1 : (c / 2) * u ^ 2 * (m : ℝ) ^ (d - 2) ≤ (N : ℝ) := le_trans hlow hfN
        have h2 : u ^ 2 * (m : ℝ) ^ (d - 2) ≤ 2 * (N : ℝ) / c := by
          rw [le_div_iff₀ hc]; linarith
        have h3 : u ^ 2 ≤ 2 * (N : ℝ) / (c * (m : ℝ) ^ (d - 2)) := by
          rw [le_div_iff₀ (by positivity)]
          have h3a : u ^ 2 * (c * (m : ℝ) ^ (d - 2)) = u ^ 2 * (m : ℝ) ^ (d - 2) * c := by ring
          rw [h3a]
          rw [le_div_iff₀ hc] at h2
          linarith
        simp only [X]
        have h4a : |u| = Real.sqrt (u ^ 2) := (Real.sqrt_sq_eq_abs u).symm
        rw [h4a, Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow (by positivity) h3 (by positivity)
      · have hM₀m' : (m : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (le_of_lt (not_le.mp hM₀m))
        have h1 : δ ^ 2 * (m : ℝ) ^ d ≤ 1 / c := by
          have h1a : δ ^ 2 ≤ 1 / (c * (M₀ : ℝ) ^ d) := by
            have h1b : δ ^ 2 ≤ ((1 / (c * (M₀ : ℝ) ^ d)) ^ (1 / 2 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (le_of_lt hδ) hδM 2
            have h1c : ((1 / (c * (M₀ : ℝ) ^ d)) ^ (1 / 2 : ℝ)) ^ 2
                = 1 / (c * (M₀ : ℝ) ^ d) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              have h1d : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
              rw [h1d, Real.rpow_one]
            linarith
          have h1e : (m : ℝ) ^ d ≤ (M₀ : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hM₀m' d
          have h1f : δ ^ 2 * (m : ℝ) ^ d ≤ δ ^ 2 * (M₀ : ℝ) ^ d :=
            mul_le_mul_of_nonneg_left h1e (by positivity)
          have h1g : δ ^ 2 * (M₀ : ℝ) ^ d ≤ 1 / c := by
            rw [le_div_iff₀ hc]
            have h1h : δ ^ 2 * (M₀ : ℝ) ^ d * c = δ ^ 2 * (c * (M₀ : ℝ) ^ d) := by ring
            rw [h1h]
            have h1i : 1 / (c * (M₀ : ℝ) ^ d) * (c * (M₀ : ℝ) ^ d) = 1 :=
              one_div_mul_cancel (by positivity)
            have h1j := mul_le_mul_of_nonneg_right h1a
              (by positivity : (0 : ℝ) ≤ c * (M₀ : ℝ) ^ d)
            linarith
          linarith
        have h2 : (δ * (m : ℝ)) ^ 2 ≤ 2 * (N : ℝ) / (c * (m : ℝ) ^ (d - 2)) := by
          rw [le_div_iff₀ (by positivity)]
          have h2a : (δ * (m : ℝ)) ^ 2 * (c * (m : ℝ) ^ (d - 2)) = c * δ ^ 2 * (m : ℝ) ^ d := by
            have h2b : (m : ℝ) ^ d = (m : ℝ) ^ 2 * (m : ℝ) ^ (d - 2) := by
              have : d = 2 + (d - 2) := by omega
              conv_lhs => rw [this]
              exact pow_add _ _ _
            rw [h2b]; ring
          rw [h2a]
          have h2c : c * δ ^ 2 * (m : ℝ) ^ d ≤ 2 := by
            have h2d : c * δ ^ 2 * (m : ℝ) ^ d ≤ c * (1 / c) := by
              have h2e := mul_le_mul_of_nonneg_left h1 (le_of_lt hc)
              linarith
            have h2f : c * (1 / c) = 1 := mul_one_div_cancel (ne_of_gt hc)
            linarith
          linarith
        simp only [X]
        have h3c : δ * (m : ℝ) ≤ Real.sqrt (2 * (N : ℝ) / (c * (m : ℝ) ^ (d - 2))) := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ δ * (m : ℝ))]
          exact Real.sqrt_le_sqrt h2
        have h3d : Real.sqrt (2 * (N : ℝ) / (c * (m : ℝ) ^ (d - 2)))
            = (2 * (N : ℝ) / (c * (m : ℝ) ^ (d - 2))) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
        linarith
    have huw : |u| ≤ w m := by
      simp only [w]
      have h1 : |u| * |u| ≤ δ * (m : ℝ) * X m :=
        mul_le_mul huδ hXm (abs_nonneg u) (by positivity)
      have h2 : |u| ^ 2 ≤ δ * (m : ℝ) * X m := by
        have h2a : |u| ^ 2 = |u| * |u| := by ring
        linarith
      have h3 : |u| = Real.sqrt (|u| ^ 2) := (Real.sqrt_sq (abs_nonneg u)).symm
      rw [h3]
      exact Real.sqrt_le_sqrt h2
    have hmM : m ≤ M := by
      by_cases hM₀m : M₀ ≤ m
      · have hlow := hlow_all m n hm1 hM₀m hmn hlo huδ
        have h1 : (c / 2) * u ^ 2 * (m : ℝ) ^ (d - 2) ≤ (N : ℝ) := le_trans hlow hfN
        have h3 : (m : ℝ) ^ (d - 2) ≤ 2 * (N : ℝ) / (c * η ^ 2) := by
          have h3a : η ^ 2 ≤ u ^ 2 := by
            have h3b := pow_le_pow_left₀ (le_of_lt hη) hlo 2
            rwa [sq_abs] at h3b
          have h3c : (m : ℝ) ^ (d - 2) * (c * η ^ 2) ≤ (m : ℝ) ^ (d - 2) * (c * u ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          have h3d : (m : ℝ) ^ (d - 2) * (c * u ^ 2) ≤ 2 * (N : ℝ) := by
            have h3e : (m : ℝ) ^ (d - 2) * (c * u ^ 2) = u ^ 2 * (m : ℝ) ^ (d - 2) * c := by ring
            rw [h3e]
            have h3f : u ^ 2 * (m : ℝ) ^ (d - 2) * c ≤ 2 * (N : ℝ) := by linarith
            exact h3f
          rw [le_div_iff₀ (by positivity)]
          linarith
        have h4 : (m : ℝ) ≤ (2 * (N : ℝ) / (c * η ^ 2)) ^ (1 / ((d - 2 : ℕ) : ℝ)) := by
          have h4a : ((m : ℝ) ^ (d - 2)) ^ (1 / ((d - 2 : ℕ) : ℝ))
              ≤ (2 * (N : ℝ) / (c * η ^ 2)) ^ (1 / ((d - 2 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) h3 (by positivity)
          have h4b : ((m : ℝ) ^ (d - 2)) ^ (1 / ((d - 2 : ℕ) : ℝ)) = (m : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            have h4c : ((d - 2 : ℕ) : ℝ) * (1 / ((d - 2 : ℕ) : ℝ)) = 1 := by
              have h4d : ((d - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 2 ≠ 0)
              field_simp
            rw [h4c, Real.rpow_one]
          linarith
        have h5 : m ≤ Nat.floor ((2 * (N : ℝ) / (c * η ^ 2)) ^ (1 / ((d - 2 : ℕ) : ℝ))) :=
          Nat.le_floor h4
        simp only [M]; omega
      · simp only [M]; omega
    exact ⟨hmM, huw⟩
  have hw_bound : ∀ m : ℕ, 1 ≤ m → w m ≤ W * (N : ℝ) ^ (1 / 4 : ℝ) := by
    intro m hm1
    have hmp : (0 : ℝ) < (m : ℝ) := by positivity
    have hmd : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hw2 : w m ^ 2 ≤ δ * (2 * (N : ℝ) / c) ^ (1 / 2 : ℝ) := by
      have hA : w m ^ 2 = δ * (m : ℝ) * X m := Real.sq_sqrt (by positivity)
      rw [hA]
      simp only [X]
      have hB : δ * (m : ℝ) * (2 * (N : ℝ) / (c * (m : ℝ) ^ (d - 2))) ^ (1 / 2 : ℝ)
          = δ * (2 * (N : ℝ) / c) ^ (1 / 2 : ℝ)
            * ((m : ℝ) ^ 2 / (m : ℝ) ^ (d - 2)) ^ (1 / 2 : ℝ) := by
        have hB1 : (2 * (N : ℝ) / (c * (m : ℝ) ^ (d - 2))) ^ (1 / 2 : ℝ)
            = (2 * (N : ℝ) / c) ^ (1 / 2 : ℝ) / ((m : ℝ) ^ (d - 2)) ^ (1 / 2 : ℝ) := by
          have hB1a : 2 * (N : ℝ) / (c * (m : ℝ) ^ (d - 2))
              = (2 * (N : ℝ) / c) / (m : ℝ) ^ (d - 2) := by ring
          rw [hB1a, Real.div_rpow (by positivity) (by positivity)]
        have hB3 : ((m : ℝ) ^ 2 / (m : ℝ) ^ (d - 2)) ^ (1 / 2 : ℝ)
            = (m : ℝ) / ((m : ℝ) ^ (d - 2)) ^ (1 / 2 : ℝ) := by
          rw [Real.div_rpow (by positivity) (by positivity)]
          have hB2 : ((m : ℝ) ^ 2) ^ (1 / 2 : ℝ) = (m : ℝ) := by
            rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
          rw [hB2]
        rw [hB1, hB3]
        ring
      rw [hB]
      have hC : (m : ℝ) ^ 2 / (m : ℝ) ^ (d - 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact pow_le_pow_right₀ hmd (by omega : 2 ≤ d - 2)
      have hD : ((m : ℝ) ^ 2 / (m : ℝ) ^ (d - 2)) ^ (1 / 2 : ℝ) ≤ 1 := by
        have hD1 : (0 : ℝ) ≤ ((m : ℝ) ^ 2 / (m : ℝ) ^ (d - 2)) := by positivity
        have hD2 : ((m : ℝ) ^ 2 / (m : ℝ) ^ (d - 2)) ^ (1 / 2 : ℝ) ≤ (1 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hD1 hC (by positivity)
        rw [Real.one_rpow] at hD2
        exact hD2
      have hE := mul_le_mul_of_nonneg_left hD
        (by positivity : (0 : ℝ) ≤ δ * (2 * (N : ℝ) / c) ^ (1 / 2 : ℝ))
      linarith
    have h1 : w m = Real.sqrt (w m ^ 2) := (Real.sqrt_sq (hw0 m)).symm
    have h2 : Real.sqrt (w m ^ 2) ≤ Real.sqrt (δ * (2 * (N : ℝ) / c) ^ (1 / 2 : ℝ)) :=
      Real.sqrt_le_sqrt hw2
    have h6 : Real.sqrt (δ * (2 * (N : ℝ) / c) ^ (1 / 2 : ℝ)) = W * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h3 : Real.sqrt (δ * (2 * (N : ℝ) / c) ^ (1 / 2 : ℝ))
          = δ ^ (1 / 2 : ℝ) * ((2 * (N : ℝ) / c) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity)]
      have h4 : ((2 * (N : ℝ) / c) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ)
          = (2 * (N : ℝ) / c) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_mul (by positivity)]
        norm_num
      have h5 : (2 * (N : ℝ) / c) ^ (1 / 4 : ℝ)
          = (2 / c) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow (by norm_num) (by positivity)]
        conv_rhs => rw [Real.div_rpow (by norm_num) (by positivity)]
        ring
      rw [h3, h4, h5]
      simp only [W]
      ring
    linarith
  have hsub : (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      η ≤ |(z.2 : ℝ) - r * (z.1 : ℝ)| ∧
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ)) ⊆
      (Finset.Icc 0 M).biUnion (fun m =>
        ({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - w m)) (Nat.ceil (r * (m : ℝ) + w m))) := by
    intro z hz
    obtain ⟨hmM, huw⟩ := hmem z hz
    refine Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hmM⟩, ?_⟩
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    have hlo' : Nat.floor (r * (z.1 : ℝ) - w z.1) ≤ z.2 := by
      have h1 : r * (z.1 : ℝ) - w z.1 ≤ (z.2 : ℝ) := by linarith [(abs_le.mp huw).1]
      have h2 : Nat.floor (r * (z.1 : ℝ) - w z.1) ≤ Nat.floor (z.2 : ℝ) := Nat.floor_mono h1
      have h3 : Nat.floor (z.2 : ℝ) = z.2 := by simp
      omega
    have hhi' : z.2 ≤ Nat.ceil (r * (z.1 : ℝ) + w z.1) := by
      have h1 : (z.2 : ℝ) ≤ r * (z.1 : ℝ) + w z.1 := by linarith [(abs_le.mp huw).2]
      have h2 : (z.2 : ℝ) ≤ (Nat.ceil (r * (z.1 : ℝ) + w z.1) : ℝ) := le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    exact ⟨rfl, hlo', hhi'⟩
  have hcard : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      η ≤ |(z.2 : ℝ) - r * (z.1 : ℝ)| ∧
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 0 M, (2 * w m + 3) := by
    have h1a := Finset.card_biUnion_le (s := Finset.Icc 0 M)
      (t := fun m => ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - w m)) (Nat.ceil (r * (m : ℝ) + w m)))
    have h1b : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
        η ≤ |(z.2 : ℝ) - r * (z.1 : ℝ)| ∧
        |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
        ≤ ((∑ m ∈ Finset.Icc 0 M, (({m} : Finset ℕ) ×ˢ Finset.Icc
            (Nat.floor (r * (m : ℝ) - w m)) (Nat.ceil (r * (m : ℝ) + w m))).card : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) h1a
    refine le_trans h1b ?_
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro m _
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact card_Icc_strip_le (mul_nonneg hr0 (Nat.cast_nonneg m)) (hw0 m)
  have hsum : ∑ m ∈ Finset.Icc 0 M, (2 * w m + 3)
      ≤ (2 * W * (N : ℝ) ^ (1 / 4 : ℝ) + 3) * ((M : ℝ) + 1) := by
    have h1 : ∑ m ∈ Finset.Icc 0 M, (2 * w m + 3)
        ≤ ∑ _m ∈ Finset.Icc 0 M, (2 * W * (N : ℝ) ^ (1 / 4 : ℝ) + 3) := by
      apply Finset.sum_le_sum
      intro m _
      by_cases hm1 : 1 ≤ m
      · have h1a := hw_bound m hm1
        linarith
      · have hm0 : m = 0 := by omega
        subst hm0
        have h1a : w 0 = 0 := by simp [w]
        have h1b : 0 ≤ W * (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
        linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (Finset.Icc 0 M).card = M + 1 := by rw [Nat.card_Icc]; omega
    rw [h2] at h1
    push_cast at h1
    linarith
  have hMle : (M : ℝ) + 1 ≤ C₁ * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (M : ℝ) ≤ (M₀ : ℝ) + (2 * (N : ℝ) / (c * η ^ 2)) ^ (1 / ((d - 2 : ℕ) : ℝ)) := by
      simp only [M]; push_cast
      have h2 : ((Nat.floor ((2 * (N : ℝ) / (c * η ^ 2)) ^ (1 / ((d - 2 : ℕ) : ℝ))) : ℕ) : ℝ)
          ≤ (2 * (N : ℝ) / (c * η ^ 2)) ^ (1 / ((d - 2 : ℕ) : ℝ)) := Nat.floor_le (by positivity)
      linarith
    have h2 : (2 * (N : ℝ) / (c * η ^ 2)) ^ (1 / ((d - 2 : ℕ) : ℝ))
        ≤ (1 + 2 / (c * η ^ 2)) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h2a : (2 * (N : ℝ) / (c * η ^ 2)) ^ (1 / ((d - 2 : ℕ) : ℝ))
          ≤ (max 1 (2 * (N : ℝ) / (c * η ^ 2))) ^ (1 / ((d - 2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by positivity)
      have h2b : (max 1 (2 * (N : ℝ) / (c * η ^ 2))) ^ (1 / ((d - 2 : ℕ) : ℝ))
          ≤ (max 1 (2 * (N : ℝ) / (c * η ^ 2))) ^ (1 / 2 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
        have h2b'' : (2 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d - 2)
        exact one_div_le_one_div_of_le (by norm_num) h2b''
      have h2c : max 1 (2 * (N : ℝ) / (c * η ^ 2)) ≤ (1 + 2 / (c * η ^ 2)) * (N : ℝ) := by
        have h2c' : 2 * (N : ℝ) / (c * η ^ 2) = (2 / (c * η ^ 2)) * (N : ℝ) := by ring
        rw [max_le_iff]
        constructor
        · have h2c'' : 0 ≤ 2 / (c * η ^ 2) := by positivity
          nlinarith
        · rw [h2c']
          have h2c'' : 0 ≤ (N : ℝ) := by positivity
          nlinarith
      have h2d : (max 1 (2 * (N : ℝ) / (c * η ^ 2))) ^ (1 / 2 : ℝ)
          ≤ ((1 + 2 / (c * η ^ 2)) * (N : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h2c (by positivity)
      have h2e : ((1 + 2 / (c * η ^ 2)) * (N : ℝ)) ^ (1 / 2 : ℝ)
          = (1 + 2 / (c * η ^ 2)) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
        Real.mul_rpow (by positivity) (by positivity)
      linarith
    have h3 : (M₀ : ℝ) + 1 ≤ ((M₀ : ℝ) + 1) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h3a : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      exact le_mul_of_one_le_right (by positivity) h3a
    simp only [C₁]
    linarith
  have hfin : (2 * W * (N : ℝ) ^ (1 / 4 : ℝ) + 3) * ((M : ℝ) + 1)
      ≤ (2 * W + 3) * C₁ * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hMle
      (by positivity : (0 : ℝ) ≤ 2 * W * (N : ℝ) ^ (1 / 4 : ℝ) + 3)
    have h2 : (2 * W * (N : ℝ) ^ (1 / 4 : ℝ) + 3) * (C₁ * (N : ℝ) ^ (1 / 2 : ℝ))
        = 2 * W * C₁ * (N : ℝ) ^ (3 / 4 : ℝ) + 3 * C₁ * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h2a : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]
        norm_num
      have h2b : (2 * W * (N : ℝ) ^ (1 / 4 : ℝ) + 3) * (C₁ * (N : ℝ) ^ (1 / 2 : ℝ))
          = 2 * W * C₁ * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ))
            + 3 * C₁ * (N : ℝ) ^ (1 / 2 : ℝ) := by ring
      rw [h2b, h2a]
    have h3 : 3 * C₁ * (N : ℝ) ^ (1 / 2 : ℝ) ≤ 3 * C₁ * (N : ℝ) ^ (3 / 4 : ℝ) := by
      have h3a : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      exact mul_le_mul_of_nonneg_left h3a (by positivity)
    have h4 : 2 * W * C₁ * (N : ℝ) ^ (3 / 4 : ℝ) + 3 * C₁ * (N : ℝ) ^ (3 / 4 : ℝ)
        = (2 * W + 3) * C₁ * (N : ℝ) ^ (3 / 4 : ℝ) := by ring
    linarith
  linarith

set_option maxHeartbeats 4000000 in

theorem strip_card_le_d2_pos_d4 {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 4 ≤ f.totalDegree)
    {r η ε c : ℝ} (hr0 : 0 ≤ r) (hη : 0 < η) (hε : 0 < ε) (hc : 0 < c) {R S₁ : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    (hφA : ∀ u : ℝ, |u| ≤ η → ε ≤ R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r)
    (hφC : ∀ u : ℝ, η ≤ |u| → c * u ^ 2 ≤ R.eval r * u ^ 2 + S₁.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r) :
    ∃ (δ K : ℝ), 0 < δ ∧ 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))).card : ℝ)
        ≤ K * (N : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨K_A, hK_A0, hA⟩ :=
    strip_card_le_d2_const f hbij (by omega) hr0 hQ hP1 hε hη hφA
  obtain ⟨δ, K_C, hδ, hK_C0, hC⟩ :=
    strip_card_le_d2_far_d4 f hbij (by omega) hr0 hQ hP1 hc hη hφC
  refine ⟨δ, K_A + K_C, hδ, by linarith [hK_A0, hK_C0], fun N hN => ?_⟩
  set T := (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))
  set TA := (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η)
  set TC := (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      η ≤ |(z.2 : ℝ) - r * (z.1 : ℝ)| ∧
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < δ * (z.1 : ℝ))
  have hsub : T ⊆ TA ∪ TC := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
    rw [Finset.mem_union]
    by_cases h1 : |(z.2 : ℝ) - r * (z.1 : ℝ)| < η
    · left
      exact Finset.mem_filter.mpr ⟨hz1, h1⟩
    · right
      exact Finset.mem_filter.mpr ⟨hz1, not_lt.mp h1, hz2⟩
  have hcard : (T.card : ℝ) ≤ (TA.card : ℝ) + (TC.card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le TA TC
    have h3 : (T.card : ℝ) ≤ ((TA ∪ TC).card : ℝ) := by exact_mod_cast h1
    have h4 : ((TA ∪ TC).card : ℝ) ≤ (TA.card : ℝ) + (TC.card : ℝ) := by exact_mod_cast h2
    linarith
  have hAc : (TA.card : ℝ) ≤ K_A * (N : ℝ) ^ (1 / 2 : ℝ) := hA N hN
  have hCc : (TC.card : ℝ) ≤ K_C * (N : ℝ) ^ (3 / 4 : ℝ) := hC N hN
  have hNhalf : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
    norm_num
  have hA' : K_A * (N : ℝ) ^ (1 / 2 : ℝ) ≤ K_A * (N : ℝ) ^ (3 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_left hNhalf hK_A0
  have hK : (K_A + K_C) * (N : ℝ) ^ (3 / 4 : ℝ)
      = K_A * (N : ℝ) ^ (3 / 4 : ℝ) + K_C * (N : ℝ) ^ (3 / 4 : ℝ) := by ring
  linarith

set_option maxHeartbeats 2000000 in

theorem strip_raw_d1_gen (f : MvPolynomial (Fin 2) ℝ)
    {r : ℝ} {R : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) * R)
    (hd : 2 ≤ f.totalDegree) (α : ℝ) :
    ∃ (B₂ B₁ C₀ : ℝ), 0 ≤ B₂ ∧ 0 ≤ B₁ ∧ 0 ≤ C₀ ∧
      ∀ m n : ℕ, 1 ≤ m → (n : ℝ) ≤ α * (m : ℝ) →
        (R.eval r * ((n : ℝ) - r * (m : ℝ))
          + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)).eval r)
            * (m : ℝ) ^ (f.totalDegree - 1)
          - (B₂ * ((n : ℝ) - r * (m : ℝ)) ^ 2 + B₁ * |(n : ℝ) - r * (m : ℝ)| + C₀)
            * (m : ℝ) ^ (f.totalDegree - 2)
        ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
  set d := f.totalDegree
  set P : ℕ → Polynomial ℝ := fun i => sliceOne (MvPolynomial.homogeneousComponent i f)
  set c₂ : ℝ := R.eval r
  set b₁ : ℝ := (P (d - 1)).eval r
  have hBex : ∀ i, ∃ Bi : ℝ, 0 ≤ Bi ∧ ∀ s ∈ Set.Icc (0 : ℝ) α, |(P i).eval s| ≤ Bi := by
    intro i
    obtain ⟨Bi, hBi⟩ := isCompact_Icc.exists_bound_of_continuousOn (P i).continuous.continuousOn
    refine ⟨max Bi 0, le_max_right _ _, fun s hs => ?_⟩
    have h1 := hBi s hs
    have h2 : |(P i).eval s| ≤ Bi := by simpa [Real.norm_eq_abs] using h1
    exact le_trans h2 (le_max_left _ _)
  choose B hB0 hB using hBex
  obtain ⟨S₄, hS₄⟩ : ∃ S₄ : Polynomial ℝ, R = (Polynomial.X - Polynomial.C r) * S₄ + Polynomial.C c₂ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ R - Polynomial.C c₂ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [c₂])
    obtain ⟨S₄, hS₄⟩ := h1
    exact ⟨S₄, by linear_combination hS₄⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂ : Polynomial ℝ, P (d - 1) = (Polynomial.X - Polynomial.C r) * S₂ + Polynomial.C b₁ := by
    have h1 : Polynomial.X - Polynomial.C r ∣ P (d - 1) - Polynomial.C b₁ :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [b₁])
    obtain ⟨S₂, hS₂⟩ := h1
    exact ⟨S₂, by linear_combination hS₂⟩
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_bound_Icc S₄ α
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_bound_Icc S₂ α
  set C₀ : ℝ := ∑ i ∈ Finset.range (d - 1), B i
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg (fun i _ => hB0 i)
  refine ⟨B₂, B₁, C₀, hB₂0, hB₁0, hC₀, fun m n hm1 hmn => ?_⟩
  have hmp : (0 : ℝ) < (m : ℝ) := by positivity
  set s : ℝ := (n : ℝ) / (m : ℝ)
  have hs0 : 0 ≤ s := by positivity
  have hsα : s ≤ α := by simp only [s]; rw [div_le_iff₀ hmp]; linarith
  set u : ℝ := (n : ℝ) - r * (m : ℝ)
  set t : ℝ := s - r
  have ht_eq : t = u / (m : ℝ) := by simp only [t, s, u]; field_simp
  have hsplit : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f
      = (m : ℝ) ^ d * (P d).eval s + (m : ℝ) ^ (d - 1) * (P (d - 1)).eval s
        + ∑ i ∈ Finset.range (d - 1), (m : ℝ) ^ i * (P i).eval s := by
    rw [eval_eq_sum_pow_mul_slice f m n (by omega)]
    have h1 : d + 1 = (d - 1) + 1 + 1 := by omega
    have h2 : (d - 1) + 1 = d := by omega
    conv_lhs => rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [h2, s, P]
    ring
  have hQterm : (m : ℝ) ^ d * (P d).eval s
      ≥ u * (m : ℝ) ^ (d - 1) * c₂ - B₂ * u ^ 2 * (m : ℝ) ^ (d - 2) := by
    have hQ' : P d = (Polynomial.X - Polynomial.C r) * R := hQ
    have h1 : (P d).eval s = t * R.eval s := by rw [hQ']; simp [t]
    have h2 : R.eval s = t * S₄.eval s + c₂ := by
      conv_lhs => rw [hS₄]
      simp [t, c₂]
    rw [h1, h2]
    have h3a : (m : ℝ) ^ d * t ^ 2 * S₄.eval s = u ^ 2 * (m : ℝ) ^ (d - 2) * S₄.eval s := by
      have h1' : (m : ℝ) ^ d = (m : ℝ) ^ (d - 2) * (m : ℝ) ^ 2 := by
        have : d = (d - 2) + 2 := by omega
        conv_lhs => rw [this]
        exact pow_add _ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    have h3b : (m : ℝ) ^ d * t * c₂ = u * (m : ℝ) ^ (d - 1) * c₂ := by
      have h1' : (m : ℝ) ^ d = (m : ℝ) ^ (d - 1) * (m : ℝ) := by
        have : d = (d - 1) + 1 := by omega
        conv_lhs => rw [this]
        exact pow_succ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ≠ 0 := ne_of_gt hmp
      field_simp
    have h3 : (m : ℝ) ^ d * (t * (t * S₄.eval s + c₂))
        = u ^ 2 * (m : ℝ) ^ (d - 2) * S₄.eval s + u * (m : ℝ) ^ (d - 1) * c₂ := by
      calc (m : ℝ) ^ d * (t * (t * S₄.eval s + c₂))
          = (m : ℝ) ^ d * t ^ 2 * S₄.eval s + (m : ℝ) ^ d * t * c₂ := by ring
        _ = u ^ 2 * (m : ℝ) ^ (d - 2) * S₄.eval s + u * (m : ℝ) ^ (d - 1) * c₂ := by
            rw [h3a, h3b]
    rw [h3]
    have h4 : u ^ 2 * (m : ℝ) ^ (d - 2) * S₄.eval s ≥ -B₂ * u ^ 2 * (m : ℝ) ^ (d - 2) := by
      have h4a : |S₄.eval s| ≤ B₂ := hB₂ s ⟨hs0, hsα⟩
      have h4b : |u ^ 2 * (m : ℝ) ^ (d - 2) * S₄.eval s|
          = u ^ 2 * (m : ℝ) ^ (d - 2) * |S₄.eval s| := by
        have h4c : |(m : ℝ) ^ (d - 2)| = (m : ℝ) ^ (d - 2) := abs_of_nonneg (by positivity)
        have h4d : |u ^ 2| = u ^ 2 := by rw [abs_pow, sq_abs]
        rw [abs_mul, abs_mul, h4d, h4c]
      have h4e : |u ^ 2 * (m : ℝ) ^ (d - 2) * S₄.eval s| ≤ B₂ * u ^ 2 * (m : ℝ) ^ (d - 2) := by
        rw [h4b]
        have h4f : 0 ≤ u ^ 2 * (m : ℝ) ^ (d - 2) := by positivity
        have h4g := mul_le_mul_of_nonneg_left h4a h4f
        linarith
      have h4h := (abs_le.mp h4e).1
      linarith
    linarith
  have hP1term : (m : ℝ) ^ (d - 1) * (P (d - 1)).eval s
      ≥ b₁ * (m : ℝ) ^ (d - 1) - B₁ * |u| * (m : ℝ) ^ (d - 2) := by
    have h1 : (P (d - 1)).eval s = t * S₂.eval s + b₁ := by
      conv_lhs => rw [hS₂]
      simp [t, b₁]
    rw [h1]
    have h2a : (m : ℝ) ^ (d - 1) * t * S₂.eval s = u * (m : ℝ) ^ (d - 2) * S₂.eval s := by
      have h1' : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 2) * (m : ℝ) := by
        have : d - 1 = (d - 2) + 1 := by omega
        conv_lhs => rw [this]
        exact pow_succ _ _
      rw [h1', ht_eq]
      have h2' : (m : ℝ) ≠ 0 := ne_of_gt hmp
      field_simp
    have h2 : (m : ℝ) ^ (d - 1) * (t * S₂.eval s + b₁)
        = u * (m : ℝ) ^ (d - 2) * S₂.eval s + b₁ * (m : ℝ) ^ (d - 1) := by
      calc (m : ℝ) ^ (d - 1) * (t * S₂.eval s + b₁)
          = (m : ℝ) ^ (d - 1) * t * S₂.eval s + (m : ℝ) ^ (d - 1) * b₁ := by ring
        _ = u * (m : ℝ) ^ (d - 2) * S₂.eval s + b₁ * (m : ℝ) ^ (d - 1) := by
            rw [h2a]; ring
    rw [h2]
    have h3 : u * (m : ℝ) ^ (d - 2) * S₂.eval s ≥ -B₁ * |u| * (m : ℝ) ^ (d - 2) := by
      have h3a : |S₂.eval s| ≤ B₁ := hB₁ s ⟨hs0, hsα⟩
      have h3b : |u * (m : ℝ) ^ (d - 2) * S₂.eval s| = |u| * (m : ℝ) ^ (d - 2) * |S₂.eval s| := by
        have h3c : |(m : ℝ) ^ (d - 2)| = (m : ℝ) ^ (d - 2) := abs_of_nonneg (by positivity)
        rw [abs_mul, abs_mul, h3c]
      have h3d : |u * (m : ℝ) ^ (d - 2) * S₂.eval s| ≤ B₁ * |u| * (m : ℝ) ^ (d - 2) := by
        rw [h3b]
        have h3e : 0 ≤ |u| * (m : ℝ) ^ (d - 2) := by positivity
        have h3f := mul_le_mul_of_nonneg_left h3a h3e
        linarith
      have h3g := (abs_le.mp h3d).1
      linarith
    linarith
  have hlow : -(C₀ * (m : ℝ) ^ (d - 2))
      ≤ ∑ i ∈ Finset.range (d - 1), (m : ℝ) ^ i * (P i).eval s := by
    have h1 : |∑ i ∈ Finset.range (d - 1), (m : ℝ) ^ i * (P i).eval s|
        ≤ ∑ i ∈ Finset.range (d - 1), |(m : ℝ) ^ i * (P i).eval s| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i ∈ Finset.range (d - 1), |(m : ℝ) ^ i * (P i).eval s| ≤ C₀ * (m : ℝ) ^ (d - 2) := by
      simp only [C₀]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ d - 2 := by have := Finset.mem_range.mp hi; omega
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have h3 : |(P i).eval s| ≤ B i := hB i s ⟨hs0, hsα⟩
      have h4 : (m : ℝ) ^ i ≤ (m : ℝ) ^ (d - 2) :=
        pow_le_pow_right₀ (by exact_mod_cast hm1) hi'
      calc (m : ℝ) ^ i * |(P i).eval s| ≤ (m : ℝ) ^ i * B i :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ (m : ℝ) ^ (d - 2) * B i := mul_le_mul_of_nonneg_right h4 (hB0 i)
        _ = B i * (m : ℝ) ^ (d - 2) := by ring
    have h3 := (abs_le.mp (le_trans h1 h2)).1
    linarith
  have hcomb1 : (R.eval r * u + (P (d - 1)).eval r) * (m : ℝ) ^ (d - 1)
      = u * (m : ℝ) ^ (d - 1) * c₂ + b₁ * (m : ℝ) ^ (d - 1) := by
    simp only [c₂, b₁]
    ring
  have hcomb2 : (B₂ * u ^ 2 + B₁ * |u| + C₀) * (m : ℝ) ^ (d - 2)
      = B₂ * u ^ 2 * (m : ℝ) ^ (d - 2) + B₁ * |u| * (m : ℝ) ^ (d - 2)
        + C₀ * (m : ℝ) ^ (d - 2) := by ring
  linarith [hsplit, hQterm, hP1term, hlow, hcomb1, hcomb2]

set_option maxHeartbeats 4000000 in

theorem strip_card_le_d1_const {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 2 ≤ f.totalDegree)
    {r : ℝ} (hr0 : 0 ≤ r) {R : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) * R)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hφ : ∀ u : ℝ, |u| ≤ η → ε ≤ R.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)).eval r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < η)).card : ℝ)
        ≤ K * (N : ℝ) ^ (1 / ((f.totalDegree - 1 : ℕ) : ℝ)) := by
  set d := f.totalDegree
  obtain ⟨B₂, B₁, C₀, hB₂0, hB₁0, hC₀0, hraw⟩ := strip_raw_d1_gen f hQ hd α
  set E₀ : ℝ := B₂ * η ^ 2 + B₁ * η + C₀
  have hE₀ : 0 ≤ E₀ := by positivity
  set M₀ : ℕ := Nat.ceil (2 * E₀ / ε) + 1
  have hM₀1 : 1 ≤ M₀ := by simp only [M₀]; omega
  set C₁ : ℝ := (M₀ : ℝ) + 1 + (1 + 2 / ε) ^ (1 / ((d - 1 : ℕ) : ℝ))
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨(2 * η + 3) * C₁, by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set M : ℕ := M₀ + Nat.floor ((2 * (N : ℝ) / ε) ^ (1 / ((d - 1 : ℕ) : ℝ)))
  have hmem : ∀ z ∈ (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η), z.1 ≤ M := by
    intro z hz
    obtain ⟨hzL, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzL
    obtain ⟨hzSec, hzf⟩ := sectorInv_spec f hbij k
    have hkN : (k : ℝ) ≤ (N : ℝ) := by
      have : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact_mod_cast this
    set m : ℕ := (sectorInv f hbij k).1
    set n : ℕ := (sectorInv f hbij k).2
    have hmn : (n : ℝ) ≤ α * (m : ℝ) := hzSec
    have hstrip : |(n : ℝ) - r * (m : ℝ)| < η := hzS
    have hfN : MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f ≤ (N : ℝ) := by rw [hzf]; exact hkN
    by_cases hM₀m : M₀ ≤ m
    · have hm1 : 1 ≤ m := le_trans hM₀1 hM₀m
      have hrawm := hraw m n hm1 hmn
      set u : ℝ := (n : ℝ) - r * (m : ℝ)
      have huη : |u| ≤ η := le_of_lt hstrip
      have hφu : ε ≤ R.eval r * u
          + (sliceOne (MvPolynomial.homogeneousComponent (d - 1) f)).eval r := hφ u huη
      have hE : B₂ * u ^ 2 + B₁ * |u| + C₀ ≤ E₀ := by
        have h1 : u ^ 2 ≤ η ^ 2 := by
          have h1a : |u| ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (abs_nonneg u) huη 2
          rwa [sq_abs] at h1a
        have h2 : B₂ * u ^ 2 ≤ B₂ * η ^ 2 := mul_le_mul_of_nonneg_left h1 hB₂0
        have h3 : B₁ * |u| ≤ B₁ * η := mul_le_mul_of_nonneg_left huη hB₁0
        simp only [E₀]
        linarith
      have hmbig : 2 * E₀ / ε < (m : ℝ) := by
        have h1 : 2 * E₀ / ε ≤ (Nat.ceil (2 * E₀ / ε) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (2 * E₀ / ε) : ℝ) + 1 = (M₀ : ℝ) := by
          simp only [M₀]; push_cast; ring
        have h3 : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM₀m
        linarith
      have h2E : 2 * E₀ < ε * (m : ℝ) := by
        have h1 := mul_lt_mul_of_pos_right hmbig hε
        have h2 : 2 * E₀ / ε * ε = 2 * E₀ := div_mul_cancel₀ (2 * E₀) (ne_of_gt hε)
        linarith
      have hpm : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 2) * (m : ℝ) := by
        have h1 : d - 1 = (d - 2) + 1 := by omega
        conv_lhs => rw [h1]
        exact pow_succ _ _
      have hlow : (ε / 2) * (m : ℝ) ^ (d - 1) ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f := by
        have h1 : ε * (m : ℝ) ^ (d - 1)
            ≤ (R.eval r * u + (sliceOne (MvPolynomial.homogeneousComponent (d - 1) f)).eval r)
              * (m : ℝ) ^ (d - 1) :=
          mul_le_mul_of_nonneg_right hφu (by positivity)
        have h2 : (B₂ * u ^ 2 + B₁ * |u| + C₀) * (m : ℝ) ^ (d - 2)
            ≤ E₀ * (m : ℝ) ^ (d - 2) :=
          mul_le_mul_of_nonneg_right hE (by positivity)
        have h3 : (ε / 2) * (m : ℝ) ^ (d - 1)
            = (m : ℝ) ^ (d - 2) * ((ε / 2) * (m : ℝ)) := by rw [hpm]; ring
        have h4 : ε * (m : ℝ) ^ (d - 1) - E₀ * (m : ℝ) ^ (d - 2)
            = (m : ℝ) ^ (d - 2) * (ε * (m : ℝ) - E₀) := by rw [hpm]; ring
        have h5 : (m : ℝ) ^ (d - 2) * ((ε / 2) * (m : ℝ))
            ≤ (m : ℝ) ^ (d - 2) * (ε * (m : ℝ) - E₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have h1 : (ε / 2) * (m : ℝ) ^ (d - 1) ≤ (N : ℝ) := le_trans hlow hfN
      have h2 : (m : ℝ) ^ (d - 1) ≤ 2 * (N : ℝ) / ε := by
        rw [le_div_iff₀ hε]; linarith
      have h3 : (m : ℝ) ≤ (2 * (N : ℝ) / ε) ^ (1 / ((d - 1 : ℕ) : ℝ)) := by
        have h3a : ((m : ℝ) ^ (d - 1)) ^ (1 / ((d - 1 : ℕ) : ℝ))
            ≤ (2 * (N : ℝ) / ε) ^ (1 / ((d - 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
        have h3b : ((m : ℝ) ^ (d - 1)) ^ (1 / ((d - 1 : ℕ) : ℝ)) = (m : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have h3c : ((d - 1 : ℕ) : ℝ) * (1 / ((d - 1 : ℕ) : ℝ)) = 1 := by
            have h3d : ((d - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 1 ≠ 0)
            field_simp
          rw [h3c, Real.rpow_one]
        linarith
      have h4 : m ≤ Nat.floor ((2 * (N : ℝ) / ε) ^ (1 / ((d - 1 : ℕ) : ℝ))) := Nat.le_floor h3
      simp only [M]; omega
    · simp only [M]; omega
  have hsub : (sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η) ⊆
      (Finset.Icc 0 M).biUnion (fun m =>
        ({m} : Finset ℕ) ×ˢ Finset.Icc
          (Nat.floor (r * (m : ℝ) - η)) (Nat.ceil (r * (m : ℝ) + η))) := by
    intro z hz
    have hmM := hmem z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hmM⟩, ?_⟩
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    have hlo : Nat.floor (r * (z.1 : ℝ) - η) ≤ z.2 := by
      have h1 : r * (z.1 : ℝ) - η ≤ (z.2 : ℝ) := by linarith [(abs_le.mp (le_of_lt hz2)).1]
      have h2 : Nat.floor (r * (z.1 : ℝ) - η) ≤ Nat.floor (z.2 : ℝ) := Nat.floor_mono h1
      have h3 : Nat.floor (z.2 : ℝ) = z.2 := by simp
      omega
    have hhi : z.2 ≤ Nat.ceil (r * (z.1 : ℝ) + η) := by
      have h1 : (z.2 : ℝ) ≤ r * (z.1 : ℝ) + η := by linarith [(abs_le.mp (le_of_lt hz2)).2]
      have h2 : (z.2 : ℝ) ≤ (Nat.ceil (r * (z.1 : ℝ) + η) : ℝ) := le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    exact ⟨rfl, hlo, hhi⟩
  have hcard : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
      |(z.2 : ℝ) - r * (z.1 : ℝ)| < η)).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 0 M, (2 * η + 3) := by
    have h1a := Finset.card_biUnion_le (s := Finset.Icc 0 M)
      (t := fun m => ({m} : Finset ℕ) ×ˢ Finset.Icc
        (Nat.floor (r * (m : ℝ) - η)) (Nat.ceil (r * (m : ℝ) + η)))
    have h1b : (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
        |(z.2 : ℝ) - r * (z.1 : ℝ)| < η)).card : ℝ)
        ≤ ((∑ m ∈ Finset.Icc 0 M, (({m} : Finset ℕ) ×ˢ Finset.Icc
            (Nat.floor (r * (m : ℝ) - η)) (Nat.ceil (r * (m : ℝ) + η))).card : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) h1a
    refine le_trans h1b ?_
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro m _
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact card_Icc_strip_le (mul_nonneg hr0 (Nat.cast_nonneg m)) (le_of_lt hη)
  have hsum : ∑ m ∈ Finset.Icc 0 M, (2 * η + 3) ≤ (2 * η + 3) * ((M : ℝ) + 1) := by
    have h1 : ∑ _m ∈ Finset.Icc 0 M, (2 * η + 3) = (Finset.Icc 0 M).card * (2 * η + 3) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (Finset.Icc 0 M).card = M + 1 := by rw [Nat.card_Icc]; omega
    rw [h1, h2]
    push_cast
    have h3 : (0 : ℝ) ≤ 2 * η + 3 := by positivity
    nlinarith
  have hMle : (M : ℝ) + 1 ≤ C₁ * (N : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) := by
    have h1 : (M : ℝ) ≤ (M₀ : ℝ) + (2 * (N : ℝ) / ε) ^ (1 / ((d - 1 : ℕ) : ℝ)) := by
      simp only [M]; push_cast
      have h2 : ((Nat.floor ((2 * (N : ℝ) / ε) ^ (1 / ((d - 1 : ℕ) : ℝ))) : ℕ) : ℝ)
          ≤ (2 * (N : ℝ) / ε) ^ (1 / ((d - 1 : ℕ) : ℝ)) := Nat.floor_le (by positivity)
      linarith
    have h2 : (2 * (N : ℝ) / ε) ^ (1 / ((d - 1 : ℕ) : ℝ))
        ≤ (1 + 2 / ε) ^ (1 / ((d - 1 : ℕ) : ℝ)) * (N : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) := by
      have h2a : (2 * (N : ℝ) / ε) ^ (1 / ((d - 1 : ℕ) : ℝ))
          ≤ (max 1 (2 * (N : ℝ) / ε)) ^ (1 / ((d - 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by positivity)
      have h2c : max 1 (2 * (N : ℝ) / ε) ≤ (1 + 2 / ε) * (N : ℝ) := by
        have h2c' : 2 * (N : ℝ) / ε = (2 / ε) * (N : ℝ) := by ring
        rw [max_le_iff]
        constructor
        · have h2c'' : 0 ≤ 2 / ε := by positivity
          nlinarith
        · rw [h2c']
          have h2c'' : 0 ≤ (N : ℝ) := by positivity
          nlinarith
      have h2d : (max 1 (2 * (N : ℝ) / ε)) ^ (1 / ((d - 1 : ℕ) : ℝ))
          ≤ ((1 + 2 / ε) * (N : ℝ)) ^ (1 / ((d - 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) h2c (by positivity)
      have h2e : ((1 + 2 / ε) * (N : ℝ)) ^ (1 / ((d - 1 : ℕ) : ℝ))
          = (1 + 2 / ε) ^ (1 / ((d - 1 : ℕ) : ℝ)) * (N : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) :=
        Real.mul_rpow (by positivity) (by positivity)
      linarith
    have h3 : (M₀ : ℝ) + 1 ≤ ((M₀ : ℝ) + 1) * (N : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) := by
      have h3a : (1 : ℝ) ≤ (N : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) :=
        Real.one_le_rpow hN1 (by positivity)
      exact le_mul_of_one_le_right (by positivity) h3a
    simp only [C₁]
    linarith
  have hfin : (2 * η + 3) * ((M : ℝ) + 1) ≤ (2 * η + 3) * C₁ * (N : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hMle (by positivity : (0 : ℝ) ≤ 2 * η + 3)
    linarith
  linarith

end GoldbachCircleToolkit.SectorStripCount
