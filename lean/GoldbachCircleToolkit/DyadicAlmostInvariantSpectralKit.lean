/-
Copyright (c) 2026 zhaojianqing93. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Almost-Invariant Spectral Clearing Kit

Pure-Mathlib infrastructure for 2-adic almost-invariant frequency sets
`S_eta` and `S_tilde_eta`, doubling-orbit lower bounds, and `R`-step
`D_L`-walk `L^2`-mixing / equidistribution.

## Main results

- `card_bitFlipCount_le`: exact combinatorial entropy bound for `M`-bit integers
  with at most `K` adjacent bit flips (`<= 2 * sum_{k <= K} choose (M - 1) k`).
- `re_dyadicExpAvg_eq_one_sub_two_sinSqAvg`: exact identity linking the real part
  of the dyadic exponential average to the `sin^2` defect.
- `doubling_fixed_point_reduction`: `S_eta ⊆ S_tilde_eta ⊆ S_{4 * eta + 2 / M}`
  via the unit-circle doubling identity `‖z^2 - z‖ = ‖z - 1‖`.
- `odd_mod_doubling_hit_middle` & `odd_mod_dyadicSinSqAvg_lower`: for every odd
  `q >= 3` and `1 <= a < q`, the doubling orbit hits `[q/4, 3q/4]` within
  `Nat.log 2 q + 1` steps, yielding an explicit average `sin^2` lower bound.
- `iterated_walk_l2_mixing_bound` & `spectral_clearing_to_equidistribution`:
  `L^2`-mixing and quantitative equidistribution for `R`-step walks from spectral
  clearing on `S_tilde_eta`.
- `major_arc_tail_split_bound`: zero-loss split of major-arc sums into a small
  offset band (retaining sparse numerators `A(q)`) and a large offset tail.
-/

open scoped BigOperators
open Finset

namespace GoldbachCircleToolkit.DyadicAlmostInvariantSpectral

/-! ### Part 1: Binary flip counting and combinatorial entropy bound -/

/-- Number of adjacent bit flips in the low `M` bits of `r`. -/
def bitFlipCount (M r : ℕ) : ℕ :=
  ((Finset.range (M - 1)).filter (fun i => Nat.testBit r i ≠ Nat.testBit r (i + 1))).card

/-- The set of adjacent bit-flip positions in the low `M` bits of `r`. -/
def bitFlipSet (M r : ℕ) : Finset ℕ :=
  (Finset.range (M - 1)).filter (fun i => Nat.testBit r i ≠ Nat.testBit r (i + 1))

lemma bitFlipCount_eq_card (M r : ℕ) : bitFlipCount M r = (bitFlipSet M r).card := rfl

lemma bitFlipSet_subset (M r : ℕ) : bitFlipSet M r ⊆ Finset.range (M - 1) :=
  Finset.filter_subset _ _

/-- Two integers below `2^M` with the same least-significant bit and the same
adjacent bit-flip positions are equal. -/
lemma eq_of_bit0_and_bitFlipSet_eq {M r₁ r₂ : ℕ}
    (hr₁ : r₁ < 2 ^ M) (hr₂ : r₂ < 2 ^ M)
    (h0 : Nat.testBit r₁ 0 = Nat.testBit r₂ 0)
    (hflip : bitFlipSet M r₁ = bitFlipSet M r₂) :
    r₁ = r₂ := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < M
  · induction i with
    | zero => exact h0
    | succ k ih =>
      have hk : k < M - 1 := by omega
      have hprev : Nat.testBit r₁ k = Nat.testBit r₂ k := ih (by omega)
      have hmem : k ∈ bitFlipSet M r₁ ↔ k ∈ bitFlipSet M r₂ := by rw [hflip]
      simp only [bitFlipSet, Finset.mem_filter, Finset.mem_range, hk, true_and] at hmem
      cases h1 : Nat.testBit r₁ (k + 1) <;> cases h2 : Nat.testBit r₂ (k + 1)
      · rfl
      · exfalso
        have : Nat.testBit r₁ k = true := by
          cases hk1 : Nat.testBit r₁ k
          · have : Nat.testBit r₁ k ≠ Nat.testBit r₁ (k + 1) := by
              have hne : Nat.testBit r₂ k ≠ Nat.testBit r₂ (k + 1) := by
                rw [← hprev, hk1, h2]; decide
              exact hmem.mpr hne
            rw [hk1, h1] at this; exact (this rfl).elim
          · rfl
        have hne1 : Nat.testBit r₁ k ≠ Nat.testBit r₁ (k + 1) := by rw [this, h1]; decide
        have hne2 := hmem.mp hne1
        rw [← hprev, this, h2] at hne2
        exact hne2 rfl
      · exfalso
        have : Nat.testBit r₁ k = false := by
          cases hk1 : Nat.testBit r₁ k
          · rfl
          · have hne2 : Nat.testBit r₂ k ≠ Nat.testBit r₂ (k + 1) := by
              rw [← hprev, hk1, h2]; decide
            have hne1 := hmem.mpr hne2
            rw [hk1, h1] at hne1
            exact (hne1 rfl).elim
        have hne1 : Nat.testBit r₁ k ≠ Nat.testBit r₁ (k + 1) := by rw [this, h1]; decide
        have hne2 := hmem.mp hne1
        rw [← hprev, this, h2] at hne2
        exact hne2 rfl
      · rfl
  · have hge : M ≤ i := Nat.le_of_not_lt hi
    have h1 : r₁ < 2 ^ i := lt_of_lt_of_le hr₁ (Nat.pow_le_pow_right (by decide) hge)
    have h2 : r₂ < 2 ^ i := lt_of_lt_of_le hr₂ (Nat.pow_le_pow_right (by decide) hge)
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- Exact combinatorial entropy bound: the number of `r < 2^M` with at most `K`
adjacent bit flips is at most `2 * ∑_{k ≤ K} choose (M - 1) k`. -/
theorem card_bitFlipCount_le (M K : ℕ) :
    ((Finset.range (2 ^ M)).filter (fun r => bitFlipCount M r ≤ K)).card ≤
      2 * ∑ k ∈ Finset.range (K + 1), Nat.choose (M - 1) k := by
  let S := (Finset.range (2 ^ M)).filter (fun r => bitFlipCount M r ≤ K)
  let T : Finset (Bool × Finset ℕ) :=
    (Finset.univ : Finset Bool) ×ˢ
      ((Finset.range (M - 1)).powerset.filter (fun s => s.card ≤ K))
  have hmaps : ∀ r ∈ S, (Nat.testBit r 0, bitFlipSet M r) ∈ T := by
    intro r hr
    simp only [S, Finset.mem_filter, Finset.mem_range] at hr
    simp only [T, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_powerset]
    exact ⟨bitFlipSet_subset M r, hr.2⟩
  have hinj : Set.InjOn (fun r => (Nat.testBit r 0, bitFlipSet M r)) (S : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    have h0 : Nat.testBit r₁ 0 = Nat.testBit r₂ 0 := congrArg Prod.fst heq
    have hfl : bitFlipSet M r₁ = bitFlipSet M r₂ := congrArg Prod.snd heq
    exact eq_of_bit0_and_bitFlipSet_eq hr₁.1 hr₂.1 h0 hfl
  have hle : S.card ≤ T.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hT : T.card = 2 * ((Finset.range (M - 1)).powerset.filter (fun s => s.card ≤ K)).card := by
    simp [T, Finset.card_product]
  have hpow :
      ((Finset.range (M - 1)).powerset.filter (fun s => s.card ≤ K)).card =
        ∑ k ∈ Finset.range (K + 1), Nat.choose (M - 1) k := by
    have hbi :
        ((Finset.range (M - 1)).powerset.filter (fun s => s.card ≤ K)) =
          (Finset.range (K + 1)).biUnion (fun k => (Finset.range (M - 1)).powersetCard k) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsub, hcard⟩
        exact ⟨s.card, Nat.lt_succ_of_le hcard, hsub, rfl⟩
      · rintro ⟨k, hk, hsub, rfl⟩
        exact ⟨hsub, Nat.lt_succ_iff.mp hk⟩
    rw [hbi, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro k _
      rw [Finset.card_powersetCard, Finset.card_range]
    · intro k₁ _ k₂ _ hne
      change Disjoint ((Finset.range (M - 1)).powersetCard k₁)
        ((Finset.range (M - 1)).powersetCard k₂)
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      rw [Finset.mem_powersetCard] at hs₁ hs₂
      exact hne (hs₁.2.symm.trans hs₂.2)
  exact le_trans hle (by rw [hT, hpow])

/-! ### Part 2: Dyadic exponential average and doubling fixed-point reduction -/

/-- The `sin^2` dyadic defect average `(1/M) ∑_{t < M} sin^2(π · 2^t · θ)`. -/
noncomputable def dyadicSinSqAvg (M : ℕ) (θ : ℝ) : ℝ :=
  ((M : ℝ)⁻¹) * ∑ t ∈ Finset.range M, (Real.sin (Real.pi * (2 : ℝ) ^ t * θ)) ^ 2

/-- The dyadic exponential average `(1/M) ∑_{t < M} exp(2π i · 2^t · θ)`. -/
noncomputable def dyadicExpAvg (M : ℕ) (θ : ℝ) : ℂ :=
  ((M : ℂ)⁻¹) * ∑ t ∈ Finset.range M,
    Complex.exp (((2 * Real.pi * ((2 : ℝ) ^ t * θ) : ℝ) : ℂ) * Complex.I)

/-- Exact identity: `1 - Re(dyadicExpAvg M θ) = 2 * dyadicSinSqAvg M θ` for `M ≥ 1`. -/
theorem re_dyadicExpAvg_eq_one_sub_two_sinSqAvg {M : ℕ} (hM : 0 < M) (θ : ℝ) :
    1 - (dyadicExpAvg M θ).re = 2 * dyadicSinSqAvg M θ := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hre : (dyadicExpAvg M θ).re =
      (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, Real.cos (2 * Real.pi * ((2 : ℝ) ^ t * θ)) := by
    unfold dyadicExpAvg
    rw [show ((M : ℂ)⁻¹) = (((M : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    rw [Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    exact Complex.exp_ofReal_mul_I_re _
  rw [hre]
  unfold dyadicSinSqAvg
  have hcos : ∀ t : ℕ, 1 - Real.cos (2 * Real.pi * ((2 : ℝ) ^ t * θ)) =
      2 * (Real.sin (Real.pi * (2 : ℝ) ^ t * θ)) ^ 2 := by
    intro t
    have h2 : 2 * Real.pi * ((2 : ℝ) ^ t * θ) = 2 * (Real.pi * (2 : ℝ) ^ t * θ) := by ring
    rw [h2, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * (2 : ℝ) ^ t * θ)]
  have hsum : (M : ℝ) - ∑ t ∈ Finset.range M, Real.cos (2 * Real.pi * ((2 : ℝ) ^ t * θ)) =
      2 * ∑ t ∈ Finset.range M, (Real.sin (Real.pi * (2 : ℝ) ^ t * θ)) ^ 2 := by
    have h1 : (M : ℝ) = ∑ _t ∈ Finset.range M, (1 : ℝ) := by simp
    rw [h1, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    exact hcos t
  have hscaled : 1 - (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, Real.cos (2 * Real.pi * ((2 : ℝ) ^ t * θ)) =
      (M : ℝ)⁻¹ * ((M : ℝ) - ∑ t ∈ Finset.range M, Real.cos (2 * Real.pi * ((2 : ℝ) ^ t * θ))) := by
    rw [mul_sub, inv_mul_cancel₀ hMne]
  rw [hscaled, hsum]
  ring

/-- Unit-circle identity: `‖e(2x) - e(x)‖ = ‖e(x) - 1‖`. -/
private lemma norm_exp_double_sub (x : ℝ) :
    ‖Complex.exp (((2 * Real.pi * (2 * x) : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)‖ =
    ‖Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) - 1‖ := by
  have hsq : Complex.exp (((2 * Real.pi * (2 * x) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hsq, show Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) - 1) by ring]
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Distance squared to `1` on the unit circle equals `4 sin^2(π x)`. -/
private lemma norm_exp_sub_one_sq (x : ℝ) :
    ‖Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 =
      4 * (Real.sin (Real.pi * x)) ^ 2 := by
  rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
  have hsc1 := Real.sin_sq_add_cos_sq (Real.pi * x)
  have h2 : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
  have hc : Real.cos (2 * Real.pi * x) = Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2 := by
    rw [h2, Real.cos_two_mul]
    linarith [hsc1]
  nlinarith

/-- Doubling fixed-point reduction (Round 511 Lemma 1.1):
`S_eta ⊆ S_tilde_eta ⊆ S_{4 * eta + 2 / M}`. -/
theorem doubling_fixed_point_reduction {M : ℕ} (hM : 0 < M) (θ η : ℝ) :
    (2 * dyadicSinSqAvg M θ ≤ η → 1 - η ≤ ‖dyadicExpAvg M θ‖) ∧
    (1 - η ≤ ‖dyadicExpAvg M θ‖ → 2 * dyadicSinSqAvg M θ ≤ 4 * η + 2 / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  constructor
  · intro h
    have hre : 1 - η ≤ (dyadicExpAvg M θ).re := by
      have := re_dyadicExpAvg_eq_one_sub_two_sinSqAvg hM θ
      linarith
    exact le_trans hre (Complex.re_le_norm _)
  · intro hnorm
    let z : ℕ → ℂ := fun t => Complex.exp (((2 * Real.pi * ((2 : ℝ) ^ t * θ) : ℝ) : ℂ) * Complex.I)
    have hz_unit : ∀ t, ‖z t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I _
    let u : ℂ := if h0 : dyadicExpAvg M θ = 0 then 1 else dyadicExpAvg M θ / ‖dyadicExpAvg M θ‖
    have hu_unit : ‖u‖ = 1 := by
      dsimp [u]
      split_ifs with h0
      · simp
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr h0),
          div_self (ne_of_gt (norm_pos_iff.mpr h0))]
    have hdot : (dyadicExpAvg M θ * starRingEnd ℂ u).re = ‖dyadicExpAvg M θ‖ := by
      dsimp [u]
      split_ifs with h0
      · simp [h0]
      · have hnp : 0 < ‖dyadicExpAvg M θ‖ := norm_pos_iff.mpr h0
        rw [map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.mul_conj]
        have : (↑(Complex.normSq (dyadicExpAvg M θ)) / (‖dyadicExpAvg M θ‖ : ℂ)) =
            ((‖dyadicExpAvg M θ‖ : ℝ) : ℂ) := by
          rw [Complex.normSq_eq_norm_sq]
          push_cast
          field_simp [ne_of_gt hnp]
        rw [this, Complex.ofReal_re]
    have hdist_u : ((M : ℝ)⁻¹) * ∑ t ∈ Finset.range M, ‖z t - u‖ ^ 2 ≤ 2 * η := by
      have hterm : ∀ t, ‖z t - u‖ ^ 2 = 2 - 2 * (z t * starRingEnd ℂ u).re := by
        intro t
        rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm,
          hz_unit t, hu_unit]
        ring
      have hsum_eq : ∑ t ∈ Finset.range M, ‖z t - u‖ ^ 2 =
          2 * (M : ℝ) - 2 * ((∑ t ∈ Finset.range M, z t) * starRingEnd ℂ u).re := by
        have h1 : ∑ t ∈ Finset.range M, ‖z t - u‖ ^ 2 =
            ∑ t ∈ Finset.range M, (2 - 2 * (z t * starRingEnd ℂ u).re) :=
          Finset.sum_congr rfl (fun t _ => hterm t)
        rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum, ← Complex.re_sum, Finset.sum_mul]
        ring
      have havg : ((M : ℝ)⁻¹) * ((∑ t ∈ Finset.range M, z t) * starRingEnd ℂ u).re =
          ‖dyadicExpAvg M θ‖ := by
        rw [← hdot]
        unfold dyadicExpAvg
        rw [mul_assoc, show ((M : ℂ)⁻¹) = (((M : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul]
      rw [hsum_eq]
      have hcalc : (M : ℝ)⁻¹ * (2 * (M : ℝ) - 2 * ((∑ t ∈ Finset.range M, z t) * starRingEnd ℂ u).re) =
          2 - 2 * ((M : ℝ)⁻¹ * ((∑ t ∈ Finset.range M, z t) * starRingEnd ℂ u).re) := by
        field_simp [hMne]
      linarith
    have hstep : ∀ t, ‖z t - 1‖ ^ 2 ≤ 2 * (‖z (t + 1) - u‖ ^ 2 + ‖z t - u‖ ^ 2) := by
      intro t
      have hdoub : ‖z (t + 1) - z t‖ = ‖z t - 1‖ := by
        dsimp [z]
        have hpow : (2 : ℝ) ^ (t + 1) * θ = 2 * ((2 : ℝ) ^ t * θ) := by
          rw [pow_succ]; ring
        rw [hpow]
        exact norm_exp_double_sub ((2 : ℝ) ^ t * θ)
      rw [← hdoub]
      have htri : ‖z (t + 1) - z t‖ ≤ ‖z (t + 1) - u‖ + ‖z t - u‖ := by
        have : z (t + 1) - z t = (z (t + 1) - u) - (z t - u) := by ring
        rw [this]
        exact norm_sub_le _ _
      have hsq : (‖z (t + 1) - z t‖) ^ 2 ≤ (‖z (t + 1) - u‖ + ‖z t - u‖) ^ 2 := by
        gcongr
      nlinarith [sq_nonneg (‖z (t + 1) - u‖ - ‖z t - u‖)]
    have hlast : ‖z (M - 1) - 1‖ ^ 2 ≤ 4 := by
      have h1 : ‖z (M - 1) - 1‖ ≤ ‖z (M - 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      rw [hz_unit (M - 1), norm_one] at h1
      nlinarith [norm_nonneg (z (M - 1) - 1)]
    have hsplit : ∑ t ∈ Finset.range M, ‖z t - 1‖ ^ 2 =
        (∑ t ∈ Finset.range (M - 1), ‖z t - 1‖ ^ 2) + ‖z (M - 1) - 1‖ ^ 2 := by
      have hM1 : M = (M - 1) + 1 := (Nat.sub_add_cancel hM).symm
      conv_lhs => rw [hM1, Finset.sum_range_succ]
    have hsum_le : ∑ t ∈ Finset.range M, ‖z t - 1‖ ^ 2 ≤
        4 * (∑ t ∈ Finset.range M, ‖z t - u‖ ^ 2) + 4 := by
      rw [hsplit]
      have h1 : ∑ t ∈ Finset.range (M - 1), ‖z t - 1‖ ^ 2 ≤
          ∑ t ∈ Finset.range (M - 1), 2 * (‖z (t + 1) - u‖ ^ 2 + ‖z t - u‖ ^ 2) :=
        Finset.sum_le_sum (fun t _ => hstep t)
      have h2 : ∑ t ∈ Finset.range (M - 1), ‖z (t + 1) - u‖ ^ 2 ≤
          ∑ t ∈ Finset.range M, ‖z t - u‖ ^ 2 := by
        have hM1 : M = (M - 1) + 1 := (Nat.sub_add_cancel hM).symm
        conv_rhs => rw [hM1, Finset.sum_range_succ']
        linarith [sq_nonneg ‖z 0 - u‖]
      have h3 : ∑ t ∈ Finset.range (M - 1), ‖z t - u‖ ^ 2 ≤
          ∑ t ∈ Finset.range M, ‖z t - u‖ ^ 2 := by
        have hM1 : M = (M - 1) + 1 := (Nat.sub_add_cancel hM).symm
        conv_rhs => rw [hM1, Finset.sum_range_succ]
        linarith [sq_nonneg ‖z (M - 1) - u‖]
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at h1
      linarith
    have hsin_eq : ∑ t ∈ Finset.range M, ‖z t - 1‖ ^ 2 =
        4 * ∑ t ∈ Finset.range M, (Real.sin (Real.pi * (2 : ℝ) ^ t * θ)) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      dsimp [z]
      have := norm_exp_sub_one_sq ((2 : ℝ) ^ t * θ)
      simpa [mul_assoc] using this
    unfold dyadicSinSqAvg
    rw [hsin_eq] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hMpos))
    have hlhs : (M : ℝ)⁻¹ * (4 * ∑ t ∈ Finset.range M, (Real.sin (Real.pi * (2 : ℝ) ^ t * θ)) ^ 2) =
        4 * ((M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, (Real.sin (Real.pi * (2 : ℝ) ^ t * θ)) ^ 2) := by ring
    have hrhs : (M : ℝ)⁻¹ * (4 * ∑ t ∈ Finset.range M, ‖z t - u‖ ^ 2 + 4) =
        4 * ((M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, ‖z t - u‖ ^ 2) + 2 * (2 / (M : ℝ)) := by ring
    linarith

/-! ### Part 3: Odd-denominator 2-adic orbit lower bound -/

/-- If `x ∈ [q/4, 3q/4]` then `sin^2(π x / q) ≥ 1/2`. -/
lemma sin_sq_ge_half_of_middle {q x : ℕ} (hq : 0 < q)
    (hlo : q ≤ 4 * x) (hhi : 4 * x ≤ 3 * q) :
    (1 / 2 : ℝ) ≤ (Real.sin (Real.pi * (x : ℝ) / (q : ℝ))) ^ 2 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h1 : Real.pi / 4 ≤ Real.pi * (x : ℝ) / (q : ℝ) := by
    have : (q : ℝ) ≤ 4 * (x : ℝ) := by exact_mod_cast hlo
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hqpos]
    nlinarith [Real.pi_pos]
  have h2 : Real.pi * (x : ℝ) / (q : ℝ) ≤ 3 * Real.pi / 4 := by
    have : 4 * (x : ℝ) ≤ 3 * (q : ℝ) := by exact_mod_cast hhi
    rw [div_le_div_iff₀ hqpos (by norm_num : (0 : ℝ) < 4)]
    nlinarith [Real.pi_pos]
  have hsin : Real.sqrt 2 / 2 ≤ Real.sin (Real.pi * (x : ℝ) / (q : ℝ)) := by
    by_cases hmid : Real.pi * (x : ℝ) / (q : ℝ) ≤ Real.pi / 2
    · have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid h1
      rwa [Real.sin_pi_div_four] at this
    · have hgt : Real.pi / 2 ≤ Real.pi * (x : ℝ) / (q : ℝ) := le_of_not_ge hmid
      have hrefl : Real.pi / 4 ≤ Real.pi - Real.pi * (x : ℝ) / (q : ℝ) := by linarith
      have hrefl2 : Real.pi - Real.pi * (x : ℝ) / (q : ℝ) ≤ Real.pi / 2 := by linarith
      have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hrefl2 hrefl
      rwa [Real.sin_pi_div_four, Real.sin_pi_sub] at this
  have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ (Real.sin (Real.pi * (x : ℝ) / (q : ℝ))) ^ 2 := by
    gcongr
  have hval : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  linarith

/-- For any `q ≥ 3` and `1 ≤ a < q`, the doubling orbit `2^t a mod q` hits
`[q/4, 3q/4]` in at most `Nat.log 2 q` steps. -/
theorem odd_mod_doubling_hit_middle {q a : ℕ} (hq : 3 ≤ q) (ha0 : 1 ≤ a) (haq : a < q) :
    ∃ t ≤ Nat.log 2 q,
      q ≤ 4 * HMod.hMod (2 ^ t * a) q ∧ 4 * HMod.hMod (2 ^ t * a) q ≤ 3 * q := by
  have hhelper : ∀ x : ℕ, 1 ≤ x → x < q → 4 * x < q →
      ∃ t ≤ Nat.log 2 q, q ≤ 4 * (2 ^ t * x) ∧ 4 * (2 ^ t * x) ≤ 2 * q := by
    intro x hx0 hxq hx4
    let S := (Finset.range (Nat.log 2 q + 1)).filter (fun t => q ≤ 4 * (2 ^ t * x))
    have hnonempty : S.Nonempty := by
      refine ⟨Nat.log 2 q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩⟩
      have hpow : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by decide) q
      have hpow2 : q < 2 * 2 ^ Nat.log 2 q := by simpa [pow_succ, mul_comm] using hpow
      nlinarith
    let t := S.min' hnonempty
    have ht_mem : t ∈ S := Finset.min'_mem S hnonempty
    have ht_le : t ≤ Nat.log 2 q := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1)
    have ht_ge : q ≤ 4 * (2 ^ t * x) := (Finset.mem_filter.mp ht_mem).2
    have ht_pos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := Nat.eq_zero_of_not_pos h0
      rw [ht0] at ht_ge
      omega
    have hprev : 4 * (2 ^ (t - 1) * x) < q := by
      by_contra hge
      have hmem_prev : t - 1 ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.le_of_not_lt hge⟩
      have := Finset.min'_le S (t - 1) hmem_prev
      omega
    refine ⟨t, ht_le, ht_ge, ?_⟩
    have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
      have : t = (t - 1) + 1 := (Nat.sub_add_cancel ht_pos).symm
      conv_lhs => rw [this, pow_succ, mul_comm]
    rw [hpow]
    nlinarith
  by_cases hlo : q ≤ 4 * a
  · by_cases hhi : 4 * a ≤ 3 * q
    · exact ⟨0, Nat.zero_le _, by simpa [Nat.mod_eq_of_lt haq] using hlo,
        by simpa [Nat.mod_eq_of_lt haq] using hhi⟩
    · have hcomp_lt : 4 * (q - a) < q := by omega
      obtain ⟨t, ht, hge, hle⟩ := hhelper (q - a) (by omega) (by omega) hcomp_lt
      have hlt_q : 2 ^ t * (q - a) < q := by omega
      have hmod : HMod.hMod (2 ^ t * a) q = q - 2 ^ t * (q - a) := by
        have hsum : 2 ^ t * a + 2 ^ t * (q - a) = 2 ^ t * q := by
          rw [← mul_add, Nat.add_sub_of_le (le_of_lt haq)]
        have hsub : 2 ^ t * a = (2 ^ t - 1) * q + (q - 2 ^ t * (q - a)) := by
          have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
          have h2 : (2 ^ t - 1) * q + q = 2 ^ t * q := by
            calc (2 ^ t - 1) * q + q = (2 ^ t - 1) * q + 1 * q := by ring
              _ = (2 ^ t - 1 + 1) * q := by rw [← add_mul]
              _ = 2 ^ t * q := by rw [Nat.sub_add_cancel h1]
          omega
        rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨t, ht, ?_, ?_⟩ <;> omega
  · obtain ⟨t, ht, hge, hle⟩ := hhelper a ha0 haq (Nat.lt_of_not_ge hlo)
    have hlt_q : 2 ^ t * a < q := by omega
    refine ⟨t, ht, ?_, ?_⟩
    · rw [Nat.mod_eq_of_lt hlt_q]; exact hge
    · rw [Nat.mod_eq_of_lt hlt_q]; omega

/-- Orbit-average `sin^2` lower bound for any odd `q ≥ 3` and `1 ≤ a < q`:
every block of `K = Nat.log 2 q + 1` consecutive powers contributes at least `1/2`. -/
theorem odd_mod_dyadicSinSqAvg_lower {q a M₁ : ℕ}
    (hq_odd : Odd q) (hq : 3 ≤ q) (ha0 : 1 ≤ a) (haq : a < q) (hM₁ : 0 < M₁) :
    ((M₁ / (Nat.log 2 q + 1) : ℕ) : ℝ) / (2 * (M₁ : ℝ)) ≤
      dyadicSinSqAvg M₁ ((a : ℝ) / (q : ℝ)) := by
  let K := Nat.log 2 q + 1
  have hK : 0 < K := Nat.succ_pos _
  let B := M₁ / K
  have hM₁pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  have hqpos : 0 < q := by omega
  have hcop : Nat.Coprime 2 q := by
    rcases hq_odd with ⟨k, rfl⟩
    exact Nat.Coprime.symm (by rw [Nat.coprime_two_right]; exact ⟨k, rfl⟩)
  have hblock : ∀ b < B, (1 / 2 : ℝ) ≤
      ∑ j ∈ Finset.range K, (Real.sin (Real.pi * (2 : ℝ) ^ (b * K + j) * ((a : ℝ) / (q : ℝ)))) ^ 2 := by
    intro b _
    let a' := HMod.hMod (2 ^ (b * K) * a) q
    have ha'_lt : a' < q := Nat.mod_lt _ hqpos
    have ha'_pos : 1 ≤ a' := by
      by_contra h0
      have hz : a' = 0 := Nat.eq_zero_of_not_pos h0
      have hdvd : q ∣ 2 ^ (b * K) * a := Nat.dvd_of_mod_eq_zero hz
      have hcop_pow : Nat.Coprime q (2 ^ (b * K)) := (hcop.pow_left (b * K)).symm
      have hdvd_a : q ∣ a := hcop_pow.dvd_of_dvd_mul_left hdvd
      have := Nat.le_of_dvd ha0 hdvd_a
      omega
    obtain ⟨t, ht_le, hlo, hhi⟩ := odd_mod_doubling_hit_middle hq ha'_pos ha'_lt
    have ht_lt : t < K := Nat.lt_succ_of_le ht_le
    have hsingle : (1 / 2 : ℝ) ≤
        (Real.sin (Real.pi * (2 : ℝ) ^ (b * K + t) * ((a : ℝ) / (q : ℝ)))) ^ 2 := by
      have hmod_eq : HMod.hMod (2 ^ (b * K + t) * a) q = HMod.hMod (2 ^ t * a') q := by
        have hrew : 2 ^ (b * K + t) * a = 2 ^ t * (2 ^ (b * K) * a) := by
          rw [pow_add]; ring
        rw [hrew]
        dsimp [a']
        rw [Nat.mul_mod, Nat.mul_mod (2 ^ t), Nat.mod_mod]
      have hdiv : (2 ^ (b * K + t) * a : ℕ) =
          q * ((2 ^ (b * K + t) * a) / q) + HMod.hMod (2 ^ (b * K + t) * a) q :=
        (Nat.div_add_mod _ q).symm
      have hsin_eq : (Real.sin (Real.pi * (2 : ℝ) ^ (b * K + t) * ((a : ℝ) / (q : ℝ)))) ^ 2 =
          (Real.sin (Real.pi * (HMod.hMod (2 ^ t * a') q : ℝ) / (q : ℝ))) ^ 2 := by
        have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hqpos)
        have harg : Real.pi * (2 : ℝ) ^ (b * K + t) * ((a : ℝ) / (q : ℝ)) =
            Real.pi * (HMod.hMod (2 ^ t * a') q : ℝ) / (q : ℝ) +
              (((2 ^ (b * K + t) * a) / q : ℕ) : ℝ) * Real.pi := by
          rw [← hmod_eq]
          have hdivR : ((2 : ℝ) ^ (b * K + t) * (a : ℝ)) =
              (q : ℝ) * (((2 ^ (b * K + t) * a) / q : ℕ) : ℝ) +
                (HMod.hMod (2 ^ (b * K + t) * a) q : ℝ) := by
            exact_mod_cast hdiv
          field_simp [hqne]
          nlinarith
        rw [harg, Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
        norm_num
      rw [hsin_eq]
      exact sin_sq_ge_half_of_middle hqpos hlo hhi
    exact le_trans hsingle
      (Finset.single_le_sum
        (f := fun j => (Real.sin (Real.pi * (2 : ℝ) ^ (b * K + j) * ((a : ℝ) / (q : ℝ)))) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_range.mpr ht_lt))
  have hsum_blocks : (B : ℝ) * (1 / 2) ≤
      ∑ b ∈ Finset.range B, ∑ j ∈ Finset.range K,
        (Real.sin (Real.pi * (2 : ℝ) ^ (b * K + j) * ((a : ℝ) / (q : ℝ)))) ^ 2 := by
    have h1 : (B : ℝ) * (1 / 2) = ∑ _b ∈ Finset.range B, (1 / 2 : ℝ) := by simp
    rw [h1]
    exact Finset.sum_le_sum (fun b hb => hblock b (Finset.mem_range.mp hb))
  have hreindex :
      (∑ b ∈ Finset.range B, ∑ j ∈ Finset.range K,
        (Real.sin (Real.pi * (2 : ℝ) ^ (b * K + j) * ((a : ℝ) / (q : ℝ)))) ^ 2) ≤
      ∑ t ∈ Finset.range M₁, (Real.sin (Real.pi * (2 : ℝ) ^ t * ((a : ℝ) / (q : ℝ)))) ^ 2 := by
    rw [← Finset.sum_product']
    have hmaps : ∀ p ∈ Finset.range B ×ˢ Finset.range K, p.1 * K + p.2 ∈ Finset.range M₁ := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
      have hBK : B * K ≤ M₁ := Nat.div_mul_le_self M₁ K
      nlinarith
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * K + p.2)
        ((Finset.range B ×ˢ Finset.range K : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      dsimp only at heq
      have h1 : (p₁.1 * K + p₁.2) / K = p₁.1 := by
        rw [mul_comm p₁.1 K, Nat.mul_add_div hK, Nat.div_eq_of_lt hp₁.2, add_zero]
      have h2 : (p₂.1 * K + p₂.2) / K = p₂.1 := by
        rw [mul_comm p₂.1 K, Nat.mul_add_div hK, Nat.div_eq_of_lt hp₂.2, add_zero]
      have hfst : p₁.1 = p₂.1 := by rw [← h1, heq, h2]
      have hsnd : p₁.2 = p₂.2 := by rw [hfst] at heq; omega
      exact Prod.ext hfst hsnd
    have himg := Finset.sum_image
      (f := fun t => (Real.sin (Real.pi * (2 : ℝ) ^ t * ((a : ℝ) / (q : ℝ)))) ^ 2)
      (g := fun p : ℕ × ℕ => p.1 * K + p.2) hinj
    rw [← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr hmaps)
      (fun _ _ _ => sq_nonneg _)
  unfold dyadicSinSqAvg
  have hfinal := le_trans hsum_blocks hreindex
  have hscaled : ((M₁ / (Nat.log 2 q + 1) : ℕ) : ℝ) / (2 * (M₁ : ℝ)) =
      (M₁ : ℝ)⁻¹ * ((B : ℝ) * (1 / 2)) := by
    dsimp [B]; ring
  rw [hscaled]
  exact mul_le_mul_of_nonneg_left hfinal (inv_nonneg.mpr (le_of_lt hM₁pos))

/-! ### Part 4: R-step D_L-walk L^2-mixing and spectral clearing bridge -/

/-- `R`-step `L^2`-mixing bound from spectral clearing on a resonant subset `S ⊆ I₀`:
if `‖κ(ξ)‖ ≤ 1` everywhere and `‖κ(ξ)‖ ≤ 1 - η` outside `S`, then
`∑_{ξ ∈ I₀} ‖μ(ξ)‖^2 ‖κ(ξ)‖^{2R} ≤ ∑_{ξ ∈ S} ‖μ(ξ)‖^2 + (1 - η)^{2R} ∑_{ξ ∈ I₀} ‖μ(ξ)‖^2`. -/
theorem iterated_walk_l2_mixing_bound {ι : Type*} [DecidableEq ι]
    (I₀ S : Finset ι) (hS : S ⊆ I₀)
    (μ κ : ι → ℂ) (η : ℝ) (R : ℕ)
    (hη : η ≤ 1)
    (hκ_le_one : ∀ ξ ∈ I₀, ‖κ ξ‖ ≤ 1)
    (hκ_off : ∀ ξ ∈ I₀ \ S, ‖κ ξ‖ ≤ 1 - η) :
    ∑ ξ ∈ I₀, ‖μ ξ‖ ^ 2 * ‖κ ξ‖ ^ (2 * R) ≤
      (∑ ξ ∈ S, ‖μ ξ‖ ^ 2) + (1 - η) ^ (2 * R) * ∑ ξ ∈ I₀, ‖μ ξ‖ ^ 2 := by
  have hsplit : ∑ ξ ∈ I₀, ‖μ ξ‖ ^ 2 * ‖κ ξ‖ ^ (2 * R) =
      (∑ ξ ∈ S, ‖μ ξ‖ ^ 2 * ‖κ ξ‖ ^ (2 * R)) +
        ∑ ξ ∈ I₀ \ S, ‖μ ξ‖ ^ 2 * ‖κ ξ‖ ^ (2 * R) := by
    rw [← Finset.sum_sdiff hS, add_comm]
  rw [hsplit]
  have h1 : ∑ ξ ∈ S, ‖μ ξ‖ ^ 2 * ‖κ ξ‖ ^ (2 * R) ≤ ∑ ξ ∈ S, ‖μ ξ‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro ξ hξ
    have hpow : ‖κ ξ‖ ^ (2 * R) ≤ 1 := pow_le_one₀ (norm_nonneg _) (hκ_le_one ξ (hS hξ))
    nlinarith [sq_nonneg ‖μ ξ‖]
  have h2 : ∑ ξ ∈ I₀ \ S, ‖μ ξ‖ ^ 2 * ‖κ ξ‖ ^ (2 * R) ≤
      (1 - η) ^ (2 * R) * ∑ ξ ∈ I₀, ‖μ ξ‖ ^ 2 := by
    have h2a : ∑ ξ ∈ I₀ \ S, ‖μ ξ‖ ^ 2 * ‖κ ξ‖ ^ (2 * R) ≤
        (1 - η) ^ (2 * R) * ∑ ξ ∈ I₀ \ S, ‖μ ξ‖ ^ 2 := by
      calc ∑ ξ ∈ I₀ \ S, ‖μ ξ‖ ^ 2 * ‖κ ξ‖ ^ (2 * R)
          ≤ ∑ ξ ∈ I₀ \ S, ‖μ ξ‖ ^ 2 * (1 - η) ^ (2 * R) := by
              apply Finset.sum_le_sum
              intro ξ hξ
              have hpow : ‖κ ξ‖ ^ (2 * R) ≤ (1 - η) ^ (2 * R) :=
                pow_le_pow_left₀ (norm_nonneg _) (hκ_off ξ hξ) (2 * R)
              exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
        _ = (∑ ξ ∈ I₀ \ S, ‖μ ξ‖ ^ 2) * (1 - η) ^ (2 * R) := by rw [Finset.sum_mul]
        _ = (1 - η) ^ (2 * R) * ∑ ξ ∈ I₀ \ S, ‖μ ξ‖ ^ 2 := mul_comm _ _
    have h2b : ∑ ξ ∈ I₀ \ S, ‖μ ξ‖ ^ 2 ≤ ∑ ξ ∈ I₀, ‖μ ξ‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => sq_nonneg _)
    have hnn : 0 ≤ (1 - η) ^ (2 * R) := pow_nonneg (by linarith) _
    exact le_trans h2a (mul_le_mul_of_nonneg_left h2b hnn)
  linarith

/-- Spectral clearing + `R`-step `L^2`-mixing implies quantitative equidistribution
against any test function `f` via Cauchy–Schwarz. -/
theorem spectral_clearing_to_equidistribution {ι : Type*} [DecidableEq ι]
    (I₀ S : Finset ι) (hS : S ⊆ I₀)
    (μ κ f : ι → ℂ) (η δ₁ : ℝ) (R : ℕ)
    (hη : η ≤ 1)
    (hκ_le_one : ∀ ξ ∈ I₀, ‖κ ξ‖ ≤ 1)
    (hκ_off : ∀ ξ ∈ I₀ \ S, ‖κ ξ‖ ≤ 1 - η)
    (hclear : ∑ ξ ∈ S, ‖μ ξ‖ ^ 2 ≤ δ₁ ^ 2) :
    ‖∑ ξ ∈ I₀, μ ξ * (κ ξ) ^ R * starRingEnd ℂ (f ξ)‖ ≤
      Real.sqrt (δ₁ ^ 2 + (1 - η) ^ (2 * R) * ∑ ξ ∈ I₀, ‖μ ξ‖ ^ 2) *
        Real.sqrt (∑ ξ ∈ I₀, ‖f ξ‖ ^ 2) := by
  have htri : ‖∑ ξ ∈ I₀, μ ξ * (κ ξ) ^ R * starRingEnd ℂ (f ξ)‖ ≤
      ∑ ξ ∈ I₀, (‖μ ξ‖ * ‖κ ξ‖ ^ R) * ‖f ξ‖ := by
    calc ‖∑ ξ ∈ I₀, μ ξ * (κ ξ) ^ R * starRingEnd ℂ (f ξ)‖
        ≤ ∑ ξ ∈ I₀, ‖μ ξ * (κ ξ) ^ R * starRingEnd ℂ (f ξ)‖ := norm_sum_le _ _
      _ = ∑ ξ ∈ I₀, (‖μ ξ‖ * ‖κ ξ‖ ^ R) * ‖f ξ‖ := by
          apply Finset.sum_congr rfl
          intro ξ _
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj]
  have hcs : (∑ ξ ∈ I₀, (‖μ ξ‖ * ‖κ ξ‖ ^ R) * ‖f ξ‖) ^ 2 ≤
      (∑ ξ ∈ I₀, (‖μ ξ‖ * ‖κ ξ‖ ^ R) ^ 2) * (∑ ξ ∈ I₀, ‖f ξ‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq I₀ (fun ξ => ‖μ ξ‖ * ‖κ ξ‖ ^ R) (fun ξ => ‖f ξ‖)
  have hmix : ∑ ξ ∈ I₀, (‖μ ξ‖ * ‖κ ξ‖ ^ R) ^ 2 ≤
      δ₁ ^ 2 + (1 - η) ^ (2 * R) * ∑ ξ ∈ I₀, ‖μ ξ‖ ^ 2 := by
    have heq : ∑ ξ ∈ I₀, (‖μ ξ‖ * ‖κ ξ‖ ^ R) ^ 2 =
        ∑ ξ ∈ I₀, ‖μ ξ‖ ^ 2 * ‖κ ξ‖ ^ (2 * R) := by
      apply Finset.sum_congr rfl
      intro ξ _
      rw [mul_pow, ← pow_mul, mul_comm R 2]
    rw [heq]
    have := iterated_walk_l2_mixing_bound I₀ S hS μ κ η R hη hκ_le_one hκ_off
    linarith
  have hprod : (∑ ξ ∈ I₀, (‖μ ξ‖ * ‖κ ξ‖ ^ R) * ‖f ξ‖) ^ 2 ≤
      (δ₁ ^ 2 + (1 - η) ^ (2 * R) * ∑ ξ ∈ I₀, ‖μ ξ‖ ^ 2) * (∑ ξ ∈ I₀, ‖f ξ‖ ^ 2) :=
    le_trans hcs (mul_le_mul_of_nonneg_right hmix (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hsqrt : ∑ ξ ∈ I₀, (‖μ ξ‖ * ‖κ ξ‖ ^ R) * ‖f ξ‖ ≤
      Real.sqrt ((δ₁ ^ 2 + (1 - η) ^ (2 * R) * ∑ ξ ∈ I₀, ‖μ ξ‖ ^ 2) * (∑ ξ ∈ I₀, ‖f ξ‖ ^ 2)) := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg (fun _ _ => by positivity))]
    exact Real.sqrt_le_sqrt hprod
  have hnn1 : 0 ≤ δ₁ ^ 2 + (1 - η) ^ (2 * R) * ∑ ξ ∈ I₀, ‖μ ξ‖ ^ 2 := by
    have h1 : 0 ≤ (1 - η) ^ (2 * R) := pow_nonneg (by linarith) _
    have h2 : 0 ≤ ∑ ξ ∈ I₀, ‖μ ξ‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    positivity
  rw [Real.sqrt_mul hnn1] at hsqrt
  exact le_trans htri hsqrt

/-- Zero-loss major-arc offset split (Round 535): splits a triple sum over
`(q, a, r)` into the small-offset band `|r| ≤ R₀` (preserving the sparse
numerator set `A q`) and the large-offset tail `|r| > R₀` (relaxing `A q` to a
superset `Full q`). -/
theorem major_arc_tail_split_bound {α : Type*} [DecidableEq α]
    (Q : Finset ℕ) (A Full : ℕ → Finset α) (Rset : ℕ → Finset ℤ)
    (R₀ : ℤ) (w : ℕ → α → ℤ → ℝ)
    (hsub : ∀ q ∈ Q, A q ⊆ Full q)
    (hnn : ∀ q ∈ Q, ∀ a ∈ Full q, ∀ r ∈ Rset q, 0 ≤ w q a r) :
    (∑ q ∈ Q, ∑ a ∈ A q, ∑ r ∈ Rset q, w q a r) ≤
      (∑ q ∈ Q, ∑ a ∈ A q, ∑ r ∈ (Rset q).filter (fun r => |r| ≤ R₀), w q a r) +
      (∑ q ∈ Q, ∑ a ∈ Full q, ∑ r ∈ (Rset q).filter (fun r => ¬ (|r| ≤ R₀)), w q a r) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  have h1 : ∑ a ∈ A q, ∑ r ∈ Rset q, w q a r =
      (∑ a ∈ A q, ∑ r ∈ (Rset q).filter (fun r => |r| ≤ R₀), w q a r) +
      (∑ a ∈ A q, ∑ r ∈ (Rset q).filter (fun r => ¬ (|r| ≤ R₀)), w q a r) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    exact (Finset.sum_filter_add_sum_filter_not (Rset q) (fun r => |r| ≤ R₀) (w q a)).symm
  rw [h1]
  have h2 : ∑ a ∈ A q, ∑ r ∈ (Rset q).filter (fun r => ¬ (|r| ≤ R₀)), w q a r ≤
      ∑ a ∈ Full q, ∑ r ∈ (Rset q).filter (fun r => ¬ (|r| ≤ R₀)), w q a r := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (hsub q hq)
    intro a ha _
    exact Finset.sum_nonneg (fun r hr => hnn q hq a ha r (Finset.mem_filter.mp hr).1)
  linarith

end GoldbachCircleToolkit.DyadicAlmostInvariantSpectral
