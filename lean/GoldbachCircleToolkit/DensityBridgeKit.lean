import Mathlib

/-
Copyright (c) 2026 Moskaunia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moskaunia

Density-to-mass bridge for weighted finite sets (pure Mathlib).

Given a finite ambient set `W`, a subset `S` of `W` whose density in `W` is at least `σ`, and a
nonnegative weight `large` that is bounded below on `S` by a constant times `Real.log X`, the total
weight over `W` is at least `σ` times that constant times `W.card * Real.log X`. Two versions are
provided: coefficient `132301 / 100000`, and the weaker per-point shape with coefficient `1`. The
third result records the arithmetic behind the density threshold: a target coefficient of
`10 ^ (-5)` needs only `σ = 1 / 132301`, which is strictly below `1 / 1000`.

Main results (namespace `GoldbachCircleToolkit.DensityBridge`):

* `hbig_of_density` : the bridge with coefficient `132301 / 100000`;
* `hbig_of_density_log` : the weaker per-point shape with coefficient `1`;
* `density_needed` : the three arithmetic identities and the bound for the required density.

Dependencies: `Mathlib` only. Expected kernel footprint
`[propext, Classical.choice, Quot.sound]`; no printing command is kept in the module body.
-/

namespace GoldbachCircleToolkit.DensityBridge

-- 桥接引理：类 W_q 的任意有限集 W 上，若「有大素因子」那一小撮 S 的密度
-- 至少为 sigma，且 S 上每个元素都给出 c * log X 的下界（c = 132301/100000），
-- 则 W 上的总和对数质量至少是 sigma * c * |W| * log X。
-- 全部为实数不等式，只走 le_trans 链。

theorem hbig_of_density
    (X : ℕ) (hX : 1 ≤ X) (W S : Finset ℕ) (hSW : S ⊆ W)
    (σ : ℝ) (hσ : 0 ≤ σ)
    (hdens : σ * (W.card : ℝ) ≤ (S.card : ℝ))
    (large : ℕ → ℝ)
    (hlarge : ∀ n ∈ S, (132301/100000 : ℝ) * Real.log (X : ℝ) ≤ large n)
    (hnonneg : ∀ n ∈ W, 0 ≤ large n) :
    (σ * (132301/100000) : ℝ) * (W.card : ℝ) * Real.log (X : ℝ) ≤ ∑ n ∈ W, large n := by
  have _ : (0 : ℝ) ≤ σ := hσ
  have hL : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hc : (0 : ℝ) ≤ 132301 / 100000 := by norm_num
  have h1 : (σ * (W.card : ℝ)) * ((132301/100000 : ℝ) * Real.log (X : ℝ))
      ≤ (S.card : ℝ) * ((132301/100000 : ℝ) * Real.log (X : ℝ)) :=
    mul_le_mul_of_nonneg_right hdens (mul_nonneg hc hL)
  have hsumS : (S.card : ℝ) * ((132301/100000 : ℝ) * Real.log (X : ℝ)) ≤ ∑ n ∈ S, large n := by
    have h := Finset.sum_le_sum (fun n hn => hlarge n hn)
    have hconst : ∑ n ∈ S, ((132301/100000 : ℝ) * Real.log (X : ℝ))
        = (S.card : ℝ) * ((132301/100000 : ℝ) * Real.log (X : ℝ)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst] at h
    exact h
  have hmono : ∑ n ∈ S, large n ≤ ∑ n ∈ W, large n :=
    Finset.sum_le_sum_of_subset_of_nonneg hSW (fun n hnW _ => hnonneg n hnW)
  have hchain : (σ * (W.card : ℝ)) * ((132301/100000 : ℝ) * Real.log (X : ℝ))
      ≤ ∑ n ∈ W, large n :=
    le_trans h1 (le_trans hsumS hmono)
  have heq : (σ * (W.card : ℝ)) * ((132301/100000 : ℝ) * Real.log (X : ℝ))
      = (σ * (132301/100000 : ℝ)) * (W.card : ℝ) * Real.log (X : ℝ) := by ring
  rw [← heq]
  exact hchain

-- 更弱的逐点形状：S 上只要求 large n ≥ log X（系数取 1）。
-- 适用于「P > n^1.323 而 n ≥ X」时 log P ≥ log X 的用法。

theorem hbig_of_density_log
    (X : ℕ) (hX : 1 ≤ X) (W S : Finset ℕ) (hSW : S ⊆ W)
    (σ : ℝ) (hσ : 0 ≤ σ)
    (hdens : σ * (W.card : ℝ) ≤ (S.card : ℝ))
    (large : ℕ → ℝ)
    (hlarge : ∀ n ∈ S, Real.log (X : ℝ) ≤ large n)
    (hnonneg : ∀ n ∈ W, 0 ≤ large n) :
    σ * (W.card : ℝ) * Real.log (X : ℝ) ≤ ∑ n ∈ W, large n := by
  have _ : (0 : ℝ) ≤ σ := hσ
  have hL : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have h1 : σ * (W.card : ℝ) * Real.log (X : ℝ) ≤ (S.card : ℝ) * Real.log (X : ℝ) :=
    mul_le_mul_of_nonneg_right hdens hL
  have hsumS : (S.card : ℝ) * Real.log (X : ℝ) ≤ ∑ n ∈ S, large n := by
    have h := Finset.sum_le_sum (fun n hn => hlarge n hn)
    have hconst : ∑ n ∈ S, Real.log (X : ℝ) = (S.card : ℝ) * Real.log (X : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst] at h
    exact h
  have hmono : ∑ n ∈ S, large n ≤ ∑ n ∈ W, large n :=
    Finset.sum_le_sum_of_subset_of_nonneg hSW (fun n hnW _ => hnonneg n hnW)
  exact le_trans h1 (le_trans hsumS hmono)

-- 密度常数：目标系数取 1e-5 时，sigma 只需 (1/100000)/(132301/100000)，
-- 它等于 100000⁻¹ * (100000/132301)，也就是 1/132301，远小于千分之一。
-- 注意 100000/132301 本身约为 0.7558，不小于 1/1000，所以「千分之一以下」说的是 sigma 而不是这个商。

theorem density_needed :
    (1/100000 : ℝ) / (132301/100000) = 1/132301 ∧
    (1/100000 : ℝ) / (132301/100000) = (100000 : ℝ)⁻¹ * (100000/132301) ∧
    (1/100000 : ℝ) / (132301/100000) < 1/1000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end GoldbachCircleToolkit.DensityBridge
