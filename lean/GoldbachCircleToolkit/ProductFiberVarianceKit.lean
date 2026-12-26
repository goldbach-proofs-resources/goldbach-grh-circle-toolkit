/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The product identity splits total complex variance along ordered multiplication fibers in a finite group. The discrepancy bound controls deviations of weighted subsets. -/
namespace GoldbachCircleToolkit.ProductFiberVariance

/-! Projection off the constants on a finite set of allowed classes. -/
namespace Center
open Finset
variable {I J : Type*} (A : Finset I) (u : I → ℂ)

/-- Remove the constant component from a nonempty complex sample. -/
theorem variance (hA : A.Nonempty) :
    (∑ a ∈ A, ‖u a - (A.card : ℝ)⁻¹ • (∑ b ∈ A, u b)‖ ^ 2) =
      (∑ a ∈ A, ‖u a‖ ^ 2) - ‖∑ a ∈ A, u a‖ ^ 2 / (A.card : ℝ) := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  simp only [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← sum_inner, sum_const, nsmul_eq_mul, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

/-- Convert centered energy to a sum of squared pair differences. -/
theorem pairwise_energy (hA : A.Nonempty) :
    2 * (A.card : ℝ) * (∑ a ∈ A, ‖u a - (A.card : ℝ)⁻¹ • (∑ b ∈ A, u b)‖ ^ 2) =
      ∑ a ∈ A, ∑ b ∈ A, ‖u a - u b‖ ^ 2 := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  rw [variance A u hA]
  simp only [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, sum_const,
    nsmul_eq_mul, ← mul_sum, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  field_simp
  ring

theorem center_sum (S : Finset J) (v : J → I → ℂ) (a : I) :
    (∑ i ∈ S, v i a) - (A.card : ℝ)⁻¹ • (∑ b ∈ A, ∑ i ∈ S, v i b) =
      ∑ i ∈ S, (v i a - (A.card : ℝ)⁻¹ • (∑ b ∈ A, v i b)) := by
  rw [sum_sub_distrib, ← smul_sum, sum_comm (s := A)]

end Center

/-! Orthogonal decomposition of a complex table along the fibers of multiplication. -/
section Main
open Finset
variable {G : Type*} [Fintype G]

/-- Separate within-row fluctuations from row-total fluctuations. -/
theorem rows [Nonempty G] (U : G → G → ℂ) :
    let n := (Fintype.card G : ℝ)
    let C := fun y => ∑ a, U y a
    let m := ∑ y, C y
    n ^ 2 * (∑ y, ∑ a, ‖U y a - (n ^ 2)⁻¹ • m‖ ^ 2) =
      n ^ 2 * (∑ y, ∑ a, ‖U y a - n⁻¹ • C y‖ ^ 2) +
      n * (∑ y, ‖C y - n⁻¹ • m‖ ^ 2) := by
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have flat := Center.variance univ
    (fun p : G × G => U p.1 p.2) univ_nonempty
  simp only [card_univ, Fintype.card_prod, Nat.cast_pow, ← sq, Fintype.sum_prod_type] at flat
  have row := fun y => Center.variance univ (U y) univ_nonempty
  have outer := Center.variance univ (fun y => ∑ a, U y a) univ_nonempty
  simp only [card_univ] at row outer
  dsimp only
  rw [flat, outer]
  simp only [row, sum_sub_distrib, ← sum_div]
  field_simp
  ring

variable [Group G]

theorem reindex (f : G → G → ℝ) :
    (∑ a, ∑ b, f a b) = ∑ y, ∑ a, f a (a⁻¹ * y) := by
  rw [sum_comm (f := fun y a => f a (a⁻¹ * y))]
  exact sum_congr rfl fun a _ => (Equiv.sum_comp (Equiv.mulLeft a⁻¹) (f a)).symm

/-- Decompose the variance along fibers of the ordered product, allowing noncommutative groups. -/
theorem product (T : G → G → ℂ) :
    let n := (Fintype.card G : ℝ)
    let C := fun y => ∑ a, T a (a⁻¹ * y)
    let m := ∑ y, C y
    n ^ 2 * (∑ a, ∑ b, ‖T a b - (n ^ 2)⁻¹ • m‖ ^ 2) =
      n ^ 2 * (∑ a, ∑ b, ‖T a b - n⁻¹ • C (a * b)‖ ^ 2) +
      n * (∑ y, ‖C y - n⁻¹ • m‖ ^ 2) := by
  intro n C m
  rw [reindex (fun a b => ‖T a b - (n ^ 2)⁻¹ • m‖ ^ 2),
      reindex (fun a b => ‖T a b - n⁻¹ • C (a * b)‖ ^ 2)]
  simp only [mul_inv_cancel_left]
  exact rows (fun y a => T a (a⁻¹ * y))

end Main

/-! Row centering with a complex coefficient chosen separately on each row. -/
namespace Fit
open Finset
variable {I J : Type*} (Y : Finset I) (A : Finset J)

noncomputable def centered (T : I → J → ℂ) (y : I) (a : J) : ℂ :=
  T y a - (A.card : ℝ)⁻¹ • (∑ b ∈ A, T y b)

variable (T U : I → J → ℂ) (μ : I → ℂ)

theorem center_residual (y : I) (a : J) :
    centered A (fun z b => T z b - μ z * U z b) y a =
      centered A T y a - μ y * centered A U y a := by
  simp only [centered, sum_sub_distrib, ← mul_sum, smul_sub, mul_sub, mul_smul_comm]
  abel

theorem sq_bound (t u m : ℂ) (hm : ‖m‖ ≤ 1) :
    ‖t - m * u‖ ^ 2 ≤ 2 * (‖t‖ ^ 2 + ‖u‖ ^ 2) := by
  have h : ‖m * u‖ ≤ ‖u‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hm
  have ht := (norm_sub_le t (m * u)).trans (add_le_add le_rfl h)
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
  nlinarith only [sq_nonneg (‖t‖ - ‖u‖)]

theorem energy (hμ : ∀ y ∈ Y, ‖μ y‖ ≤ 1) :
    (∑ y ∈ Y, ∑ a ∈ A, ‖centered A (fun z b => T z b - μ z * U z b) y a‖ ^ 2) ≤
      2 * ((∑ y ∈ Y, ∑ a ∈ A, ‖centered A T y a‖ ^ 2) +
        ∑ y ∈ Y, ∑ a ∈ A, ‖centered A U y a‖ ^ 2) := by
  simp only [center_residual, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun y hy => sum_le_sum fun a _ =>
    sq_bound (centered A T y a) (centered A U y a) (μ y) (hμ y hy)

theorem empirical_row (y : I) (a : J)
    (h : (∑ b ∈ A, T y b) = μ y * ∑ b ∈ A, U y b) :
    centered A (fun z b => T z b - μ z * U z b) y a = T y a - μ y * U y a := by
  simp only [centered, sum_sub_distrib, ← mul_sum, h, sub_self, smul_zero, sub_zero]

/-- A contractive row fit matching the totals leaves only centered energy. -/
theorem empirical_energy (hμ : ∀ y ∈ Y, ‖μ y‖ ≤ 1)
    (h : ∀ y ∈ Y, (∑ b ∈ A, T y b) = μ y * ∑ b ∈ A, U y b) :
    (∑ y ∈ Y, ∑ a ∈ A, ‖T y a - μ y * U y a‖ ^ 2) ≤
      2 * ((∑ y ∈ Y, ∑ a ∈ A, ‖centered A T y a‖ ^ 2) +
        ∑ y ∈ Y, ∑ a ∈ A, ‖centered A U y a‖ ^ 2) := by
  refine le_trans (le_of_eq ?_) (energy Y A T U μ hμ)
  refine sum_congr rfl fun y hy => sum_congr rfl fun a _ => ?_
  rw [empirical_row A T U μ y a (h y hy)]

end Fit

/-! Deterministic held-out squared-loss improvements, including clipped forecasts. -/
namespace Prediction
open Finset

variable {ι : Type*} {s : Finset ι} {w c g b : ι → ℝ} {t τ B δ : ℝ}

theorem identity (s : Finset ι) (w c g b : ι → ℝ) (t : ℝ) :
    (∑ i ∈ s, w i * (c i - b i) ^ 2) - (∑ i ∈ s, w i * (c i - t * g i) ^ 2) =
      2 * t * (∑ i ∈ s, w i * c i * g i) - t ^ 2 * (∑ i ∈ s, w i * g i ^ 2) -
        ∑ i ∈ s, w i * (2 * c i * b i - b i ^ 2) := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- For the unclipped forecast, even signed weights suffice. -/
theorem gain (ht : 0 ≤ t) (hcorr : τ ≤ ∑ i ∈ s, w i * c i * g i)
    (hcost : (∑ i ∈ s, w i * g i ^ 2) ≤ B)
    (hbase : (∑ i ∈ s, w i * (2 * c i * b i - b i ^ 2)) ≤ δ) :
    2 * t * τ - t ^ 2 * B - δ ≤
      (∑ i ∈ s, w i * (c i - b i) ^ 2) - ∑ i ∈ s, w i * (c i - t * g i) ^ 2 := by
  rw [identity]
  exact sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_left hcorr (mul_nonneg zero_le_two ht))
    (mul_le_mul_of_nonneg_left hcost (sq_nonneg t))) hbase

noncomputable def clip (y : ℝ) : ℝ := max (-1) (min 1 y)

theorem clip_bound (y : ℝ) : |clip y| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self zero_le_one) (min_le_left _ _)⟩

theorem clip_loss {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) :
    (x - clip y) ^ 2 ≤ (x - y) ^ 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  unfold clip
  rcases le_total 1 y with h | h
  · rw [min_eq_left h, max_eq_right (hl.trans hu), ← neg_sq (x - 1), ← neg_sq (x - y),
      neg_sub, neg_sub]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hu) (by linarith only [h]) 2
  rw [min_eq_right h]
  rcases le_total (-1) y with h' | h'
  · rw [max_eq_right h']
  rw [max_eq_left h']
  exact pow_le_pow_left₀ (sub_nonneg.mpr hl) (by linarith only [h']) 2

/-- Retain the certified squared-loss improvement after clipping to the unit interval around zero. -/
theorem gain_clipped (hw : ∀ i ∈ s, 0 ≤ w i) (hc : ∀ i ∈ s, |c i| ≤ 1)
    (ht : 0 ≤ t) (hcorr : τ ≤ ∑ i ∈ s, w i * c i * g i)
    (hcost : (∑ i ∈ s, w i * g i ^ 2) ≤ B)
    (hbase : (∑ i ∈ s, w i * (2 * c i * b i - b i ^ 2)) ≤ δ) :
    2 * t * τ - t ^ 2 * B - δ ≤
      (∑ i ∈ s, w i * (c i - b i) ^ 2) - ∑ i ∈ s, w i * (c i - clip (t * g i)) ^ 2 := by
  refine (gain ht hcorr hcost hbase).trans (sub_le_sub le_rfl ?_)
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (clip_loss (hc i hi) _) (hw i hi)

end Prediction

/-! Weighted row means, allowing zero total mass on any subset of rows. -/
namespace Weighted
open Finset
variable {P V : Type*} [Fintype V] (w F : P → V → ℝ)

noncomputable def mass (p : P) := ∑ v, w p v

noncomputable def avg (p : P) := (∑ v, w p v * F p v) / mass w p

theorem mass_avg (hw : ∀ p v, 0 ≤ w p v) (p : P) :
    mass w p * avg w F p = ∑ v, w p v * F p v := by
  unfold avg
  by_cases hz : mass w p = 0
  · have h := (sum_eq_zero_iff_of_nonneg (s := univ) (fun v _ => hw p v)).mp hz
    rw [hz, zero_mul]
    exact (sum_eq_zero fun v hv => by rw [h v hv, zero_mul]).symm
  · exact mul_div_cancel₀ _ hz

variable [Fintype P]

/-- Test weighted row averages against a given profile. -/
theorem threshold (hw : ∀ p v, 0 ≤ w p v) (b : P → ℝ) {τ : ℝ} (ht : 0 ≤ τ)
    (h : τ ≤ ∑ p, b p * ∑ v, w p v * F p v) :
    τ ^ 2 ≤ (∑ p, mass w p * b p ^ 2) * ∑ p, mass w p * avg w F p ^ 2 := by
  have hm (p : P) : 0 ≤ mass w p := sum_nonneg fun v _ => hw p v
  refine (pow_le_pow_left₀ ht h 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun p _ => mul_nonneg (hm p) (sq_nonneg _))
    (fun p _ => mul_nonneg (hm p) (sq_nonneg _)) ?_
  intro p _
  rw [← mass_avg w F hw p]
  exact le_of_eq (by ring)

/-- Split the second moment without imposing positive mass on individual rows. -/
theorem variance (hw : ∀ p v, 0 ≤ w p v) :
    (∑ p, ∑ v, w p v * F p v ^ 2) =
      (∑ p, mass w p * avg w F p ^ 2) +
      ∑ p, ∑ v, w p v * (F p v - avg w F p) ^ 2 := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have expand (v : V) : w p v * (F p v - avg w F p) ^ 2 =
      w p v * F p v ^ 2 - w p v * F p v * (2 * avg w F p) +
        w p v * avg w F p ^ 2 := by ring
  simp only [expand, sum_add_distrib, sum_sub_distrib, ← sum_mul]
  rw [← mass_avg w F hw p]
  unfold mass
  ring

end Weighted

/-! Weighted cell means from a total variation bound on signed cell sums. -/
namespace Cells
open Finset

variable {I : Type*} {s : Finset I} {w : I → ℝ} {m z : I → ℂ} {C B : ℝ}

/-- Use bounded means to turn a total variation bound into an energy bound. -/
theorem mean_energy (hw : ∀ i ∈ s, 0 ≤ w i)
    (hz : ∀ i ∈ s, z i = w i • m i) (hC : 0 ≤ C)
    (hm : ∀ i ∈ s, ‖m i‖ ≤ C) (hB : ∑ i ∈ s, ‖z i‖ ≤ B) :
    ∑ i ∈ s, w i * ‖m i‖ ^ 2 ≤ C * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hB hC)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [hz i hi, norm_smul, Real.norm_of_nonneg (hw i hi), sq, ← mul_assoc, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hm i hi) (mul_nonneg (hw i hi) (norm_nonneg _))

/-- Empty cells contribute zero under the totalized real division convention. -/
theorem quotient_energy (hw : ∀ i ∈ s, 0 ≤ w i) (hC : 0 ≤ C)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ C * w i) (hB : ∑ i ∈ s, ‖z i‖ ≤ B) :
    ∑ i ∈ s, ‖z i‖ ^ 2 / w i ≤ C * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hB hC)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rcases (hw i hi).eq_or_lt with he | hp
  · rw [← he, div_zero]
    exact mul_nonneg hC (norm_nonneg _)
  rw [div_le_iff₀ hp, sq, mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (hz i hi) (norm_nonneg _)

end Cells

/-! Sharp subset variance bound via the centered indicator, including masses zero and one. -/
section Main
open Finset

variable {I : Type*} {s S : Finset I} {w : I → ℝ} {z a : I → ℂ} {T : ℂ} {p d : ℝ}

/-- A subset of mass p has squared discrepancy at most p times its complement mass times variance. -/
theorem discrepancy (hS : S ⊆ s) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hone : ∑ i ∈ s, w i = 1) (hp : ∑ i ∈ S, w i = p)
    (ha : ∀ i ∈ s, a i = w i • z i) (ht : ∑ i ∈ s, a i = T) :
    ‖p • T - ∑ i ∈ S, a i‖ ^ 2 ≤ p * (1 - p) * ∑ i ∈ s, w i * ‖z i - T‖ ^ 2 := by
  classical
  let c := fun i => p - if i ∈ S then (1 : ℝ) else 0
  let b := fun i => w i • (z i - T)
  have hb (r : Finset I) (hr : r ⊆ s) :
      ∑ i ∈ r, b i = (∑ i ∈ r, a i) - (∑ i ∈ r, w i) • T := by
    rw [sum_smul, ← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by rw [ha i (hr hi), ← smul_sub]
  have hc : ∑ i ∈ s, c i • b i = p • T - ∑ i ∈ S, a i := by
    simp only [c, sub_smul, ite_smul, one_smul, zero_smul, sum_sub_distrib,
      ← smul_sum, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hS]
    rw [hb s (Subset.refl _), hb S hS, hp, hone, ht, one_smul, sub_self, smul_zero,
      zero_sub, neg_sub]
  let x := fun i => Real.sqrt (w i) * |c i|
  let y := fun i => Real.sqrt (w i) * ‖z i - T‖
  have hx : ∑ i ∈ s, x i ^ 2 = p * (1 - p) := by
    calc
      _ = ∑ i ∈ s, (w i * p ^ 2 + (if i ∈ S then w i else 0) * (1 - 2 * p)) := by
        refine sum_congr rfl fun i hi => ?_
        simp only [x, mul_pow, Real.sq_sqrt (hw i hi), sq_abs, c]
        split <;> ring
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_filter, filter_mem_eq_inter,
          inter_eq_right.mpr hS, hp, hone]
        ring
  have hy : ∑ i ∈ s, y i ^ 2 = ∑ i ∈ s, w i * ‖z i - T‖ ^ 2 :=
    sum_congr rfl fun i hi => by simp only [y, mul_pow, Real.sq_sqrt (hw i hi)]
  rw [← hc, ← hx, ← hy]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sum_mul_sq_le_sq_mul_sq s x y)
  refine le_trans (norm_sum_le _ _) (le_of_eq (sum_congr rfl fun i hi => ?_))
  simp only [b, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i hi), x, y]
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw i hi)]
  ring

/-- Specialize the complex discrepancy estimate to a one-sided real deficit. -/
theorem deficit (hS : S ⊆ s) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hone : ∑ i ∈ s, w i = 1) (hp : ∑ i ∈ S, w i = p)
    (ha : ∀ i ∈ s, a i = w i • z i) (ht : ∑ i ∈ s, a i = T)
    (hd : 0 ≤ d) (hdef : (∑ i ∈ S, a i).re ≤ p * T.re - d) :
    d ^ 2 ≤ p * (1 - p) * ∑ i ∈ s, w i * ‖z i - T‖ ^ 2 := by
  refine le_trans (pow_le_pow_left₀ hd ?_ 2) (discrepancy hS hw hone hp ha ht)
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.sub_re, Complex.smul_re, smul_eq_mul]
  linarith only [hdef]

end Main

end GoldbachCircleToolkit.ProductFiberVariance
