/-
Copyright (c) 2026 goldbach-desk contributors. Apache-2.0 (see LICENSE).

Pure-Mathlib Lean 4.36.0 toolkit: explicit decay of the complex Gamma function
along a vertical strip, via a finite product expansion.

`GammaSeq_normSq_eq` writes the squared norm of the complex Gamma sequence at
`σ + i y` as the real Gamma sequence squared times a product of elementary
factors `(σ+j)^2 / ((σ+j)^2 + y^2)`. The remaining lemmas compare `|Γ(σ+iy)|^2`
against `Γ(σ)^2`, show the strip-factor product converges and is monotone in the
strip width, and supply a classical normalisation bound.

Motivation: any argument needing `|Γ(σ + i t)|` controlled uniformly in `t` while
keeping the `σ`-dependence explicit. Mathlib has the Weierstrass product and the
reflection formula but no ready-made strip decay with the product form written out.

Depends ONLY on Mathlib. Static-guard clean.
-/

import Mathlib

open scoped BigOperators
open scoped ComplexConjugate
open Filter

namespace GoldbachCircleToolkit

/-- 复数伽马序列在竖条上的模平方：显式有限乘积展开。
左端是复序列的模平方，右端是实序列的平方乘上一串单因子。 -/
theorem GammaSeq_normSq_eq (σ y : ℝ) (hσ : 0 < σ) (n : ℕ) :
    ‖Complex.GammaSeq ((σ : ℂ) + (y : ℂ) * Complex.I) n‖ ^ 2
      = (Real.GammaSeq σ n) ^ 2
        * ∏ j ∈ Finset.range (n + 1), ((σ + j) ^ 2 / ((σ + j) ^ 2 + y ^ 2)) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have hz : ((σ : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
      intro h
      have h1 : σ = 0 := by
        have := congrArg Complex.re h
        simpa using this
      exact hσ.ne' h1
    simp only [Complex.GammaSeq, Real.GammaSeq, Nat.factorial_zero, Nat.cast_one,
      Nat.cast_zero, Complex.zero_cpow hz, Real.zero_rpow hσ.ne', zero_mul, zero_div,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hσj : ∀ j ∈ Finset.range (n + 1), (0 : ℝ) < σ + j := by
      intro j hj
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have h1 : Complex.normSq ((n : ℂ) ^ ((σ : ℂ) + (y : ℂ) * Complex.I))
        = ((n : ℝ) ^ σ) ^ 2 := by
      rw [← Complex.sq_norm, Complex.norm_natCast_cpow_of_pos hn]
      simp
    have h2 : Complex.normSq ((Nat.factorial n : ℂ)) = ((Nat.factorial n : ℝ)) ^ 2 := by
      rw [Complex.normSq_natCast]
      ring
    have h3 : Complex.normSq (∏ j ∈ Finset.range (n + 1),
        ((σ : ℂ) + (y : ℂ) * Complex.I + (j : ℂ)))
        = ∏ j ∈ Finset.range (n + 1), ((σ + j) ^ 2 + y ^ 2) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hz : ((σ : ℂ) + (y : ℂ) * Complex.I + (j : ℂ))
          = ((σ + j : ℝ) : ℂ) + (y : ℂ) * Complex.I := by push_cast; ring
      rw [hz, Complex.normSq_add_mul_I]
    have hD : (∏ j ∈ Finset.range (n + 1), ((σ + j) ^ 2 + y ^ 2)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hpos : (0 : ℝ) < σ + j := hσj j hj
      have h : (0 : ℝ) < (σ + j) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
      exact h.ne'
    have hA : (∏ j ∈ Finset.range (n + 1), ((σ + (j : ℝ)) ^ 2)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hpos : (0 : ℝ) < σ + (j : ℝ) := hσj j hj
      exact pow_ne_zero 2 hpos.ne'
    have hL : ‖Complex.GammaSeq ((σ : ℂ) + (y : ℂ) * Complex.I) n‖ ^ 2
        = ((n : ℝ) ^ σ) ^ 2 * ((Nat.factorial n : ℝ)) ^ 2
          / ∏ j ∈ Finset.range (n + 1), ((σ + j) ^ 2 + y ^ 2) := by
      rw [Complex.GammaSeq, Complex.sq_norm, Complex.normSq_div, Complex.normSq_mul, h1, h2, h3]
    have hR : (Real.GammaSeq σ n) ^ 2
        * ∏ j ∈ Finset.range (n + 1), ((σ + j) ^ 2 / ((σ + j) ^ 2 + y ^ 2))
        = ((n : ℝ) ^ σ) ^ 2 * ((Nat.factorial n : ℝ)) ^ 2
          / ∏ j ∈ Finset.range (n + 1), ((σ + j) ^ 2 + y ^ 2) := by
      rw [Real.GammaSeq, div_pow, mul_pow, Finset.prod_div_distrib, ← Finset.prod_pow]
      field_simp
    rw [hL, hR]

/-- 单个乘积因子落在闭区间 [0,1] 内。 -/
private theorem stripFactor_mem (σ y : ℝ) (hσ : 0 < σ) (j : ℕ) :
    0 ≤ (σ + (j : ℝ)) ^ 2 / ((σ + (j : ℝ)) ^ 2 + y ^ 2)
      ∧ (σ + (j : ℝ)) ^ 2 / ((σ + (j : ℝ)) ^ 2 + y ^ 2) ≤ 1 := by
  have hpos : (0 : ℝ) < (σ + (j : ℝ)) ^ 2 + y ^ 2 := by
    have hσj : (0 : ℝ) < σ + (j : ℝ) := by positivity
    nlinarith [sq_nonneg y]
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hpos]
  nlinarith [sq_nonneg y]

/-- 乘积的每一步部分积都不超过 1。 -/
private theorem stripProd_le_one (σ y : ℝ) (hσ : 0 < σ) (n : ℕ) :
    ∏ j ∈ Finset.range n, ((σ + (j : ℝ)) ^ 2 / ((σ + (j : ℝ)) ^ 2 + y ^ 2)) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hk := stripFactor_mem σ y hσ k
    calc (∏ j ∈ Finset.range k, ((σ + (j : ℝ)) ^ 2 / ((σ + (j : ℝ)) ^ 2 + y ^ 2)))
          * ((σ + (k : ℝ)) ^ 2 / ((σ + (k : ℝ)) ^ 2 + y ^ 2))
        ≤ 1 * 1 := mul_le_mul ih hk.2 hk.1 zero_le_one
      _ = 1 := one_mul 1

/-- 乘积因子族可乘：由单因子与 1 之差的可和性得到。 -/
private theorem multipliable_stripFactor (σ y : ℝ) (hσ : 0 < σ) :
    Multipliable (fun n : ℕ => (σ + n) ^ 2 / ((σ + n) ^ 2 + y ^ 2)) := by
  have hbaseR : Summable (fun n : ℕ => 1 / (σ + (n : ℝ)) ^ (2 : ℝ)) := by
    refine ((Real.summable_one_div_nat_add_rpow σ 2).mpr (by norm_num)).congr ?_
    intro n
    rw [abs_of_nonneg (by positivity), add_comm]
  have hbase : Summable (fun n : ℕ => 1 / (σ + (n : ℝ)) ^ 2) :=
    hbaseR.congr (fun n =>
      congrArg (fun t => 1 / t) (Real.rpow_natCast (σ + (n : ℝ)) 2))
  have hbase' : Summable (fun n : ℕ => y ^ 2 / (σ + (n : ℝ)) ^ 2) :=
    (hbase.mul_left (y ^ 2)).congr (fun n => by rw [mul_one_div])
  have hg : Summable (fun n : ℕ => ‖y ^ 2 / ((σ + n) ^ 2 + y ^ 2)‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hbase'
    have hpos2 : (0 : ℝ) < (σ + (n : ℝ)) ^ 2 := by positivity
    have hle : (σ + (n : ℝ)) ^ 2 ≤ (σ + (n : ℝ)) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (sq_nonneg y) hpos2 hle
  refine (multipliable_one_sub_of_summable hg).congr (fun n => ?_)
  have hpos : (0 : ℝ) < (σ + (n : ℝ)) ^ 2 + y ^ 2 := by
    have hσn : (0 : ℝ) < σ + (n : ℝ) := by positivity
    nlinarith [sq_nonneg y]
  rw [eq_div_iff hpos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
  ring

/-- 竖条上伽马函数模平方的无穷乘积展开：有限乘积取极限。
单因子 (σ+n)²/((σ+n)²+y²) 恒小于 1，故右端对 y 呈衰减。 -/
theorem normSq_Gamma_strip_eq (σ y : ℝ) (hσ : 0 < σ) :
    ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2
      = Real.Gamma σ ^ 2 * (∏' n : ℕ, ((σ + n) ^ 2 / ((σ + n) ^ 2 + y ^ 2))) := by
  have hleft : Tendsto (fun n : ℕ => ‖Complex.GammaSeq ((σ : ℂ) + (y : ℂ) * Complex.I) n‖ ^ 2)
      atTop (nhds (‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2)) :=
    (Complex.GammaSeq_tendsto_Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)).norm.pow 2
  have hright : Tendsto (fun n : ℕ => (Real.GammaSeq σ n) ^ 2
      * ∏ j ∈ Finset.range (n + 1), ((σ + j) ^ 2 / ((σ + j) ^ 2 + y ^ 2)))
      atTop (nhds (Real.Gamma σ ^ 2 * (∏' j : ℕ, ((σ + j) ^ 2 / ((σ + j) ^ 2 + y ^ 2))))) := by
    refine Filter.Tendsto.mul ((Real.GammaSeq_tendsto_Gamma σ).pow 2) ?_
    exact (multipliable_stripFactor σ y hσ).tendsto_prod_tprod_nat.comp (tendsto_add_atTop_nat 1)
  refine (tendsto_nhds_unique ?_ hleft).symm
  refine hright.congr' ?_
  filter_upwards with n using (GammaSeq_normSq_eq σ y hσ n).symm

/-- 竖条上模平方不超过中心线上值的平方：沿虚方向不增长。
这是无穷乘积展开的直接推论，单因子恒不超过 1。 -/
theorem normSq_Gamma_strip_le_gamma (σ y : ℝ) (hσ : 0 < σ) :
    ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 ≤ Real.Gamma σ ^ 2 := by
  rw [normSq_Gamma_strip_eq σ y hσ]
  have h1 : (∏' n : ℕ, ((σ + n) ^ 2 / ((σ + n) ^ 2 + y ^ 2))) ≤ 1 :=
    le_of_tendsto (multipliable_stripFactor σ y hσ).tendsto_prod_tprod_nat
      (Eventually.of_forall (stripProd_le_one σ y hσ))
  calc Real.Gamma σ ^ 2 * (∏' n : ℕ, ((σ + n) ^ 2 / ((σ + n) ^ 2 + y ^ 2)))
      ≤ Real.Gamma σ ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Real.Gamma σ))
    _ = Real.Gamma σ ^ 2 := mul_one _

/-- 复计算：中心线上伽马函数模平方等于 pi t 除以双曲正弦。
用反射公式在 z = it 处：左边化为 -z 乘以模平方，右边用正弦的纯虚化。 -/
private theorem normSq_Gamma_one_add_I_mul (t : ℝ) (ht : 0 < t) :
    ‖Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
      = Real.pi * t / Real.sinh (Real.pi * t) := by
  set z : ℂ := (t : ℂ) * Complex.I with hz
  have hz0 : z ≠ 0 := by
    rw [hz]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero
  have hx0 : (0 : ℝ) < Real.pi * t := mul_pos Real.pi_pos ht
  have hsinh : 0 < Real.sinh (Real.pi * t) := Real.sinh_pos_iff.mpr hx0
  have hX : (0 : ℝ) ≤ ‖Complex.Gamma z‖ ^ 2 := sq_nonneg _
  have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hc : ‖z‖ = t := by
    rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht]
  have hconj : conj z = -z := by
    rw [hz, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hneg : Complex.Gamma (-z) = conj (Complex.Gamma z) := by
    rw [← hconj, Complex.Gamma_conj]
  have hflip : Complex.Gamma (1 - z) = -z * conj (Complex.Gamma z) := by
    have hs : (1 : ℂ) - z = -z + 1 := by ring
    rw [hs, Complex.Gamma_add_one (-z) (neg_ne_zero.mpr hz0), hneg]
  have harg : (Real.pi : ℂ) * z = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
    rw [hz]
    push_cast
    ring
  have hsin : Complex.sin ((Real.pi : ℂ) * z)
      = (((Real.sinh (Real.pi * t) : ℝ)) : ℂ) * Complex.I := by
    rw [harg, Complex.sin_mul_I, Complex.ofReal_sinh]
  have hmc : Complex.Gamma z * conj (Complex.Gamma z)
      = ((‖Complex.Gamma z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hbase : Complex.Gamma z * Complex.Gamma (1 - z)
      = (Real.pi : ℂ) / (((Real.sinh (Real.pi * t) : ℝ) : ℂ) * Complex.I) := by
    rw [← hsin]
    exact Complex.Gamma_mul_Gamma_one_sub z
  rw [hflip] at hbase
  have hkey : -z * ((‖Complex.Gamma z‖ ^ 2 : ℝ) : ℂ)
      = (Real.pi : ℂ) / (((Real.sinh (Real.pi * t) : ℝ) : ℂ) * Complex.I) := by
    calc -z * ((‖Complex.Gamma z‖ ^ 2 : ℝ) : ℂ)
        = -z * (Complex.Gamma z * conj (Complex.Gamma z)) := by rw [hmc]
      _ = Complex.Gamma z * (-z * conj (Complex.Gamma z)) := by ring
      _ = (Real.pi : ℂ) / (((Real.sinh (Real.pi * t) : ℝ) : ℂ) * Complex.I) := hbase
  have hnorm := congrArg (fun w : ℂ => ‖w‖) hkey
  have hleft : ‖-z * ((‖Complex.Gamma z‖ ^ 2 : ℝ) : ℂ)‖ = t * ‖Complex.Gamma z‖ ^ 2 := by
    rw [norm_mul, norm_neg, hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hX]
  have hright : ‖(Real.pi : ℂ) / (((Real.sinh (Real.pi * t) : ℝ) : ℂ) * Complex.I)‖
      = Real.pi / Real.sinh (Real.pi * t) := by
    rw [norm_div, hpi, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsinh,
      Complex.norm_I, mul_one]
  rw [hleft, hright] at hnorm
  have hshift : Complex.Gamma ((1 : ℂ) + z) = z * Complex.Gamma z := by
    have hs : (1 : ℂ) + z = z + 1 := by ring
    rw [hs]
    exact Complex.Gamma_add_one z hz0
  have hnshift : ‖Complex.Gamma ((1 : ℂ) + z)‖ = t * ‖Complex.Gamma z‖ := by
    rw [hshift, norm_mul, hc]
  calc ‖Complex.Gamma ((1 : ℂ) + z)‖ ^ 2
      = (t * ‖Complex.Gamma z‖) ^ 2 := by rw [hnshift]
    _ = t ^ 2 * ‖Complex.Gamma z‖ ^ 2 := by ring
    _ = t * (t * ‖Complex.Gamma z‖ ^ 2) := by ring
    _ = t * (Real.pi / Real.sinh (Real.pi * t)) := by rw [hnorm]
    _ = Real.pi * t / Real.sinh (Real.pi * t) := by ring

/-- 第 4 步：乘积在 sigma = 1 处的闭式，pi 乘以 |y| 除以双曲正弦。 -/
theorem tprod_stripFactor_one (y : ℝ) (hy : y ≠ 0) :
    (∏' n : ℕ, (((1 : ℝ) + n) ^ 2 / (((1 : ℝ) + n) ^ 2 + y ^ 2)))
      = Real.pi * |y| / Real.sinh (Real.pi * |y|) := by
  have h0 : ‖Complex.Gamma ((1 : ℂ) + ((|y| : ℝ) : ℂ) * Complex.I)‖ ^ 2
      = (∏' n : ℕ, (((1 : ℝ) + n) ^ 2 / (((1 : ℝ) + n) ^ 2 + |y| ^ 2))) := by
    have h := normSq_Gamma_strip_eq 1 |y| zero_lt_one
    rw [Real.Gamma_one] at h
    simpa using h
  have h1 : (∏' n : ℕ, (((1 : ℝ) + n) ^ 2 / (((1 : ℝ) + n) ^ 2 + y ^ 2)))
      = (∏' n : ℕ, (((1 : ℝ) + n) ^ 2 / (((1 : ℝ) + n) ^ 2 + |y| ^ 2))) := by
    rw [← sq_abs y]
  have h2 := normSq_Gamma_one_add_I_mul |y| (abs_pos.mpr hy)
  calc (∏' n : ℕ, (((1 : ℝ) + n) ^ 2 / (((1 : ℝ) + n) ^ 2 + y ^ 2)))
      = (∏' n : ℕ, (((1 : ℝ) + n) ^ 2 / (((1 : ℝ) + n) ^ 2 + |y| ^ 2))) := h1
    _ = ‖Complex.Gamma ((1 : ℂ) + ((|y| : ℝ) : ℂ) * Complex.I)‖ ^ 2 := h0.symm
    _ = Real.pi * |y| / Real.sinh (Real.pi * |y|) := h2

/-- 第 2 步：竖条中心值的平方不超过 pi。用伽马在 (0,1] 上的严格递减性，
把 sigma 处的值压到 1/2 处的值根号 pi。 -/
theorem sq_Gamma_le_pi (σ : ℝ) (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 1) :
    Real.Gamma σ ^ 2 ≤ Real.pi := by
  have hσ : 0 < σ := lt_of_lt_of_le (by norm_num) h1
  have hpos : (0 : ℝ) ≤ Real.Gamma σ := (Real.Gamma_pos_of_pos hσ).le
  have hmemσ : σ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hσ, h2⟩
  have hmemh : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hanti : Real.Gamma σ ≤ Real.Gamma (1 / 2) :=
    Real.Gamma_strictAntiOn_Ioc.antitoneOn hmemh hmemσ h1
  rw [Real.Gamma_one_half_eq] at hanti
  have hsq : Real.Gamma σ * Real.Gamma σ ≤ Real.sqrt Real.pi * Real.sqrt Real.pi :=
    mul_le_mul hanti hanti hpos (Real.sqrt_nonneg Real.pi)
  calc Real.Gamma σ ^ 2 = Real.Gamma σ * Real.Gamma σ := by ring
    _ ≤ Real.sqrt Real.pi * Real.sqrt Real.pi := hsq
    _ = Real.pi := Real.mul_self_sqrt Real.pi_pos.le

/-- 单个乘积因子的比较：sigma ≤ 1 时因子不超过 sigma = 1 处的对应因子。
函数 u ↦ u/(u+y²) 在 u ≥ 0 上单调，而 (sigma+n)² ≤ (1+n)²。 -/
private theorem stripFactor_le_one (σ y : ℝ) (n : ℕ) (hσ : 0 < σ) (h2 : σ ≤ 1) :
    (σ + (n : ℝ)) ^ 2 / ((σ + (n : ℝ)) ^ 2 + y ^ 2)
      ≤ (1 + (n : ℝ)) ^ 2 / ((1 + (n : ℝ)) ^ 2 + y ^ 2) := by
  have hσn : (0 : ℝ) ≤ σ + (n : ℝ) := by positivity
  have h1n : (0 : ℝ) ≤ 1 + (n : ℝ) := by positivity
  have hle : (σ + (n : ℝ)) ^ 2 ≤ (1 + (n : ℝ)) ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_self_le_mul_self hσn (by linarith)
  have hda : (0 : ℝ) < (σ + (n : ℝ)) ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg y, sq_nonneg (σ + (n : ℝ))]
  have hdb : (0 : ℝ) < (1 + (n : ℝ)) ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg y, sq_nonneg (1 + (n : ℝ))]
  rw [div_le_div_iff₀ hda hdb]
  nlinarith [mul_le_mul_of_nonneg_right hle (sq_nonneg y)]

/-- 第 3 步的部分积版本：逐项比较后对项数归纳。
不能用乘积单调的一般引理，实数上乘法不保序，只能走归纳加乘法单调。 -/
private theorem stripProd_mono (σ y : ℝ) (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 1) (N : ℕ) :
    (∏ j ∈ Finset.range N, ((σ + (j : ℝ)) ^ 2 / ((σ + (j : ℝ)) ^ 2 + y ^ 2)))
      ≤ (∏ j ∈ Finset.range N, ((1 + (j : ℝ)) ^ 2 / ((1 + (j : ℝ)) ^ 2 + y ^ 2))) := by
  have hσ : 0 < σ := lt_of_lt_of_le (by norm_num) h1
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hk := stripFactor_le_one σ y k hσ h2
    have ha : (0 : ℝ) ≤ (σ + (k : ℝ)) ^ 2 / ((σ + (k : ℝ)) ^ 2 + y ^ 2) :=
      (stripFactor_mem σ y hσ k).1
    have hb : (0 : ℝ)
        ≤ (∏ j ∈ Finset.range k, ((1 + (j : ℝ)) ^ 2 / ((1 + (j : ℝ)) ^ 2 + y ^ 2))) :=
      Finset.prod_nonneg (fun j _ => (stripFactor_mem 1 y zero_lt_one j).1)
    exact mul_le_mul ih hk ha hb

/-- 第 3 步：无穷乘积随 sigma 单调，sigma ≤ 1 时不超过 sigma = 1 处的值。
取极限用两条部分积序列夹住。 -/
theorem tprod_stripFactor_mono (σ y : ℝ) (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 1) :
    (∏' n : ℕ, ((σ + n) ^ 2 / ((σ + n) ^ 2 + y ^ 2)))
      ≤ (∏' n : ℕ, ((1 + n) ^ 2 / ((1 + n) ^ 2 + y ^ 2))) := by
  have hσ : 0 < σ := lt_of_lt_of_le (by norm_num) h1
  exact le_of_tendsto_of_tendsto' (multipliable_stripFactor σ y hσ).tendsto_prod_tprod_nat
    (multipliable_stripFactor 1 y zero_lt_one).tendsto_prod_tprod_nat
    (fun N => stripProd_mono σ y h1 h2 N)

/-- 第 5 步的核心估计：x 除以双曲正弦不超过 (1+2x) e 的负 x 次。
把双曲正弦写成 (e^{2x}-1)/(2 e^x)，整个不等式等价于 1+2x ≤ e^{2x}。 -/
private theorem div_sinh_le (x : ℝ) (hx : 0 < x) :
    x / Real.sinh x ≤ (1 + 2 * x) * Real.exp (-x) := by
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have hexp2 : Real.exp (2 * x) = Real.exp x ^ 2 := by
    rw [show (2 : ℝ) * x = x + x by ring, Real.exp_add]
    ring
  have hkey : 1 + 2 * x ≤ Real.exp x ^ 2 := by
    have h := Real.add_one_le_exp (2 * x)
    rw [hexp2] at h
    linarith
  have hden : 0 < Real.exp x ^ 2 - 1 := by linarith
  have hsinh : Real.sinh x = (Real.exp x ^ 2 - 1) / (2 * Real.exp x) := by
    rw [Real.sinh_eq, Real.exp_neg]
    field_simp
  have hquot : x / Real.sinh x = 2 * x * Real.exp x / (Real.exp x ^ 2 - 1) := by
    rw [hsinh]
    field_simp
  have hshift : (1 + 2 * x) * Real.exp (-x) = (1 + 2 * x) / Real.exp x := by
    rw [Real.exp_neg, div_eq_mul_inv]
  rw [hquot, hshift, div_le_div_iff₀ hden hexp]
  nlinarith [hkey]

/-- 收尾：竖条上模平方的指数衰减上界。
y = 0 时退化为第 2 步；y 不等于 0 时按五步链条合成。 -/
theorem normSq_Gamma_strip_le (σ y : ℝ) (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 1) :
    ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2
      ≤ Real.pi * (1 + 2 * Real.pi * |y|) * Real.exp (-(Real.pi * |y|)) := by
  have hσ : 0 < σ := lt_of_lt_of_le (by norm_num) h1
  rcases eq_or_ne y 0 with hy0 | hy
  · subst hy0
    have hR : Real.pi * (1 + 2 * Real.pi * |(0 : ℝ)|) * Real.exp (-(Real.pi * |(0 : ℝ)|))
        = Real.pi := by simp
    rw [hR]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.Gamma_pos_of_pos hσ)]
    exact sq_Gamma_le_pi σ h1 h2
  · have ht : 0 < |y| := abs_pos.mpr hy
    have hP : (0 : ℝ) ≤ Real.pi * |y| / Real.sinh (Real.pi * |y|) :=
      div_nonneg (by positivity) (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)).le
    have hstep2 : (∏' n : ℕ, ((σ + n) ^ 2 / ((σ + n) ^ 2 + y ^ 2)))
        ≤ Real.pi * |y| / Real.sinh (Real.pi * |y|) := by
      calc (∏' n : ℕ, ((σ + n) ^ 2 / ((σ + n) ^ 2 + y ^ 2)))
          ≤ (∏' n : ℕ, ((1 + n) ^ 2 / ((1 + n) ^ 2 + y ^ 2))) :=
            tprod_stripFactor_mono σ y h1 h2
        _ = Real.pi * |y| / Real.sinh (Real.pi * |y|) := tprod_stripFactor_one y hy
    have hb := div_sinh_le (Real.pi * |y|) (mul_pos Real.pi_pos ht)
    calc ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2
        = Real.Gamma σ ^ 2
            * (∏' n : ℕ, ((σ + n) ^ 2 / ((σ + n) ^ 2 + y ^ 2))) :=
          normSq_Gamma_strip_eq σ y hσ
      _ ≤ Real.Gamma σ ^ 2 * (Real.pi * |y| / Real.sinh (Real.pi * |y|)) :=
          mul_le_mul_of_nonneg_left hstep2 (sq_nonneg (Real.Gamma σ))
      _ ≤ Real.pi * (Real.pi * |y| / Real.sinh (Real.pi * |y|)) :=
          mul_le_mul_of_nonneg_right (sq_Gamma_le_pi σ h1 h2) hP
      _ ≤ Real.pi * ((1 + 2 * (Real.pi * |y|)) * Real.exp (-(Real.pi * |y|))) :=
          mul_le_mul_of_nonneg_left hb Real.pi_pos.le
      _ = Real.pi * (1 + 2 * Real.pi * |y|) * Real.exp (-(Real.pi * |y|)) := by ring

end GoldbachCircleToolkit
