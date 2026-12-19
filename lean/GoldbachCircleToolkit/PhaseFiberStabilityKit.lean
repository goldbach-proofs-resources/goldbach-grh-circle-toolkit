/-
PhaseFiberStabilityKit.lean
Independent implementation by ZanyDReam. Apache-2.0.

Given finite complex rows on a measure space, read each row in a common
unit phase. Group ordered products by antisymmetric integer labels.
Theorem many_stable_positive extracts a single set of positive labels with
positive integrated correlation for every allowed perturbation. The metric
in corr_stability compares squared phases, permitting arbitrary sign flips.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GoldbachCircleToolkit.PhaseFiberStabilityKit

open Finset MeasureTheory
open scoped ComplexConjugate

/-- Real projection after multiplying by a phase. -/
def readout (e z : ℂ) : ℝ := (e * z).re

/-- The conjugate term is independent of the phase. -/
theorem two_phase (e z w : ℂ) (he : ‖e‖ = 1) :
    readout e z * readout e w =
      (z * conj w + e ^ 2 * z * w).re / 2 := by
  have h : e * conj e = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, he]
    simp
  have h₁ : e * z * conj (e * w) = z * conj w := by
    rw [map_mul, show e * z * (conj e * conj w) = (e * conj e) * (z * conj w) by ring, h, one_mul]
  rw [← h₁, show e ^ 2 * z * w = (e * z) * (e * w) by ring, show ∀ x y : ℂ,
      (x * conj y + x * y).re / 2 = x.re * y.re by
    intro x y
    rw [Complex.add_re, Complex.mul_re x (conj y), Complex.mul_re x y, Complex.conj_re, Complex.conj_im]
    ring]
  rfl

/-- A common phase can change both signs without changing a product. -/
theorem product_stability (e f z w : ℂ) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) (h : ‖e ^ 2 - f ^ 2‖ ≤ 2 * r) :
    |readout e z * readout e w - readout f z * readout f w| ≤ r * (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
  rw [two_phase e z w he, two_phase f z w hf, ← sub_div, ← Complex.sub_re,
    add_sub_add_left_eq_sub, ← sub_mul, ← sub_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul]
  have aux := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg z))
    (norm_nonneg w)
  linarith [mul_nonneg hr (sq_nonneg (‖z‖ - ‖w‖))]

variable {ι : Type*} (S : Finset ι) (u : ι → ℝ) (d : ι → ι → ℤ)

/-- Signed sum of products over ordered pairs carrying the label h. -/
def fiber (h : ℤ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, if d i j = h then u i * u j else 0

/-- Opposite labels give the same sum by transposition. -/
theorem symmetric (ha : ∀ i ∈ S, ∀ j ∈ S, d j i = -d i j) (h : ℤ) :
    fiber S u d (-h) = fiber S u d h := by
  unfold fiber
  rw [sum_comm]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  simp [ha i hi j hj, mul_comm]

/-- Split off the full zero fiber, which may contain off-diagonal pairs. -/
theorem positive_split (D : Finset ℤ) (hp : ∀ h ∈ D, 0 < h)
    (ha : ∀ i ∈ S, ∀ j ∈ S, d j i = -d i j)
    (hd : ∀ i ∈ S, ∀ j ∈ S, d i j = 0 ∨ d i j ∈ D ∨ -d i j ∈ D) :
    (∑ i ∈ S, u i) ^ 2 = fiber S u d 0 + 2 * ∑ h ∈ D, fiber S u d h := by
  have aux (h : ℤ) (hh : h ∈ D) : -h ∉ D := fun hn =>
    (not_lt_of_ge (neg_nonpos.mpr (hp h hh).le)) (hp _ hn)
  have hz : (0 : ℤ) ∉ D := fun h => lt_irrefl _ (hp 0 h)
  rw [two_mul, show (∑ h ∈ D, fiber S u d h) + ∑ h ∈ D, fiber S u d h =
    (∑ h ∈ D, fiber S u d h) + ∑ h ∈ D, fiber S u d (-h) by
      simp only [symmetric S u d ha]]
  unfold fiber
  rw [pow_two, sum_mul, sum_comm (s := D), sum_comm (s := D),
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum, sum_comm (s := D), sum_comm (s := D),
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  simp only [← neg_eq_iff_eq_neg, sum_ite_eq]
  rcases hd i hi j hj with h|h|h
  · simp [h, hz]
  · simp [h, aux _ h, (hp _ h).ne']
  · have hn := aux _ h
    rw [neg_neg] at hn
    have hne : d i j ≠ 0 := by intro he; rw [he, neg_zero] at h; exact hz h
    simp [h, hn, hne]

/-- A signed correlation can be very negative. Only upper bounds are needed. -/
theorem threshold (D : Finset ℤ) (C : ℤ → ℝ) {L Z B t : ℝ}
    (hl : L ≤ C 0 + 2 * ∑ h ∈ D, C h) (hz : C 0 ≤ Z)
    (hb : ∀ h ∈ D, C h ≤ B) :
    L - Z - 2 * D.card * t ≤
      2 * ((D.filter (fun h => t < C h)).card : ℝ) * (B - t) := by
  have hsum : (∑ h ∈ D, C h) ≤
      ∑ h ∈ D, (t + if t < C h then B - t else 0) := by
    refine sum_le_sum fun h hh => ?_
    split
    · linarith [hb h hh]
    · linarith
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  linarith

/-- Count strict exceedances when the common upper bound exceeds the threshold. -/
theorem threshold_count (D : Finset ℤ) (C : ℤ → ℝ) {L Z B t : ℝ}
    (hl : L ≤ C 0 + 2 * ∑ h ∈ D, C h) (hz : C 0 ≤ Z)
    (hb : ∀ h ∈ D, C h ≤ B) (ht : t < B) :
    (L - Z - 2 * D.card * t) / (2 * (B - t)) ≤
      ((D.filter (fun h => t < C h)).card : ℝ) := by
  apply (div_le_iff₀ (mul_pos (by norm_num) (sub_pos.mpr ht))).mpr
  linarith [threshold D C hl hz hb (t := t)]

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- The active index set, signed labels, and real readings may all vary with y. -/
theorem integrated_split (D : Finset ℤ) (hp : ∀ h ∈ D, 0 < h)
    (s : Y → Finset ι) (v : Y → ι → ℝ) (δ : Y → ι → ι → ℤ)
    (ha : ∀ᵐ y ∂μ, ∀ i ∈ s y, ∀ j ∈ s y, δ y j i = -δ y i j)
    (hd : ∀ᵐ y ∂μ, ∀ i ∈ s y, ∀ j ∈ s y,
      δ y i j = 0 ∨ δ y i j ∈ D ∨ -δ y i j ∈ D)
    (hi : ∀ h ∈ insert 0 D, Integrable (fun y => fiber (s y) (v y) (δ y) h) μ) :
    (∫ y, (∑ i ∈ s y, v y i) ^ 2 ∂μ) =
      (∫ y, fiber (s y) (v y) (δ y) 0 ∂μ) +
        2 * ∑ h ∈ D, ∫ y, fiber (s y) (v y) (δ y) h ∂μ := by
  let F := fun h y => fiber (s y) (v y) (δ y) h
  have hF : ∀ h ∈ D, Integrable (F h) μ := fun h hh => hi h (mem_insert_of_mem hh)
  have hh : (fun y => (∑ i ∈ s y, v y i) ^ 2) =ᵐ[μ]
      (fun y => F 0 y + 2 * ∑ h ∈ D, F h y) := by
    filter_upwards [ha, hd] with y hay hdy
    exact positive_split (s y) (v y) (δ y) D hp hay hdy
  rw [integral_congr_ae hh, integral_add (hi 0 (mem_insert_self ..))
    ((integrable_finsetSum D hF).const_mul 2), integral_const_mul, integral_finsetSum D hF]

/-- The row degree at the opposite label bounds the column degree. -/
theorem column_degree (ha : ∀ i ∈ S, ∀ j ∈ S, d j i = -d i j)
    (K : ℕ) (hk : ∀ h : ℤ, ∀ i ∈ S, (S.filter (fun j => d i j = h)).card ≤ K)
    (h : ℤ) (j : ι) (hj : j ∈ S) :
    (S.filter (fun i => d i j = h)).card ≤ K := by
  refine le_trans (le_of_eq (congrArg Finset.card ?_)) (hk (-h) j hj)
  exact filter_congr fun i hi => by rw [ha j hj i hi, neg_eq_iff_eq_neg]

/-- Bound the difference of two fibers using only a one-sided product estimate. -/
theorem fiber_comparison (v : ι → ℝ) (z : ι → ℂ) (h : ℤ) (K : ℕ)
    {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ i j, u i * u j - v i * v j ≤ r * (‖z i‖ ^ 2 + ‖z j‖ ^ 2) / 2)
    (hrow : ∀ i ∈ S, (S.filter (fun j => d i j = h)).card ≤ K)
    (hc : ∀ j ∈ S, (S.filter (fun i => d i j = h)).card ≤ K) :
    fiber S u d h - fiber S v d h ≤ r * (K * ∑ i ∈ S, ‖z i‖ ^ 2) := by
  have rows (a : ι → ι → ℤ) (hk : ∀ i ∈ S, (S.filter (fun j => a i j = h)).card ≤ K) :
      (∑ i ∈ S, ∑ j ∈ S, if a i j = h then ‖z i‖ ^ 2 else 0) ≤
      K * ∑ i ∈ S, ‖z i‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk i hi)) (sq_nonneg _)
  have cols := rows (fun j i => d i j) hc
  rw [sum_comm] at cols
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  rw [mul_left_comm, two_mul ((K : ℝ) * _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (rows d hrow) cols) hr)
  unfold fiber
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun j _ => ?_
  split
  · linarith [hp i j]
  · simp

/-- A single-label upper bound with no cancellation hypothesis. -/
theorem fiber_cap (e : ℂ) (z : ι → ℂ) (he : ‖e‖ = 1) (h : ℤ) (K : ℕ)
    (hr : ∀ i ∈ S, (S.filter (fun j => d i j = h)).card ≤ K)
    (hc : ∀ j ∈ S, (S.filter (fun i => d i j = h)).card ≤ K) :
    fiber S (fun i => readout e (z i)) d h ≤ K * ∑ i ∈ S, ‖z i‖ ^ 2 := by
  have sq (x : ℂ) : readout e x ^ 2 ≤ ‖x‖ ^ 2 := by
    have hb : |readout e x| ≤ ‖x‖ := by
      simpa [readout, norm_mul, he] using Complex.abs_re_le_norm (e * x)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hp (i j : ι) : readout e (z i) * readout e (z j) - 0 * 0 ≤
      1 * (‖z i‖ ^ 2 + ‖z j‖ ^ 2) / 2 := by
    linarith [sq (z i), sq (z j), sq_nonneg (readout e (z i) - readout e (z j))]
  simpa [fiber] using fiber_comparison S (fun i => readout e (z i)) d
    (fun _ => 0) z h K zero_le_one hp hr hc

/-- Integrated correlations for the same phase across each row. -/
noncomputable def corr (ν : Measure Y) (s : Y → Finset ι) (e : Y → ℂ) (z : Y → ι → ℂ)
    (δ : Y → ι → ι → ℤ) (h : ℤ) : ℝ :=
  ∫ y, fiber (s y) (fun i => readout (e y) (z y i)) (δ y) h ∂ν

/-- A large integrated square forces many signed correlations above t. -/
theorem many_positive (D : Finset ℤ) (hp : ∀ h ∈ D, 0 < h)
    (s : Y → Finset ι) (e : Y → ℂ) (z : Y → ι → ℂ) (δ : Y → ι → ι → ℤ)
    (K : ℕ) {L E t : ℝ} (ht : t < K * E)
    (he : ∀ᵐ y ∂μ, ‖e y‖ = 1)
    (ha : ∀ᵐ y ∂μ, ∀ i ∈ s y, ∀ j ∈ s y, δ y j i = -δ y i j)
    (hd : ∀ᵐ y ∂μ, ∀ i ∈ s y, ∀ j ∈ s y,
      δ y i j = 0 ∨ δ y i j ∈ D ∨ -δ y i j ∈ D)
    (hk : ∀ᵐ y ∂μ, ∀ h : ℤ, ∀ i ∈ s y,
      ((s y).filter (fun j => δ y i j = h)).card ≤ K)
    (hi : ∀ h ∈ insert 0 D, Integrable (fun y =>
      fiber (s y) (fun i => readout (e y) (z y i)) (δ y) h) μ)
    (hI : Integrable (fun y => ∑ i ∈ s y, ‖z y i‖ ^ 2) μ)
    (hE : (∫ y, ∑ i ∈ s y, ‖z y i‖ ^ 2 ∂μ) ≤ E)
    (hl : L ≤ ∫ y, (∑ i ∈ s y, readout (e y) (z y i)) ^ 2 ∂μ) :
    (L - K * E - 2 * D.card * t) / (2 * (K * E - t)) ≤
      ((D.filter (fun h => t < corr μ s e z δ h)).card : ℝ) := by
  have cap : ∀ h ∈ insert 0 D, corr μ s e z δ h ≤ K * E := by
    intro h hh
    unfold corr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg K))
    rw [← integral_const_mul]
    apply integral_mono_ae (hi h hh) (hI.const_mul _)
    filter_upwards [he, ha, hk] with y hey hay hky
    refine fiber_cap (s y) (δ y) (e y) (z y) hey h K (hky h) ?_
    exact column_degree (s y) (δ y) hay K hky h
  rw [integrated_split D hp s _ δ ha hd hi] at hl
  exact threshold_count D (corr μ s e z δ) hl (cap 0 (mem_insert_self ..))
    (fun h hh => cap h (mem_insert_of_mem hh)) ht

/-- Integrated error for one label. The radius r controls the distance
between squared phases divided by two. -/
theorem corr_stability (s : Y → Finset ι) (e f : Y → ℂ) (z : Y → ι → ℂ)
    (δ : Y → ι → ι → ℤ) (h : ℤ) (K : ℕ) {E r : ℝ} (hr : 0 ≤ r)
    (he : ∀ᵐ y ∂μ, ‖e y‖ = 1) (hf : ∀ᵐ y ∂μ, ‖f y‖ = 1)
    (hdist : ∀ᵐ y ∂μ, ‖e y ^ 2 - f y ^ 2‖ ≤ 2 * r)
    (ha : ∀ᵐ y ∂μ, ∀ i ∈ s y, ∀ j ∈ s y, δ y j i = -δ y i j)
    (hk : ∀ᵐ y ∂μ, ∀ k : ℤ, ∀ i ∈ s y,
      ((s y).filter (fun j => δ y i j = k)).card ≤ K)
    (hi : Integrable (fun y => fiber (s y) (fun i => readout (e y) (z y i)) (δ y) h) μ)
    (hj : Integrable (fun y => fiber (s y) (fun i => readout (f y) (z y i)) (δ y) h) μ)
    (hI : Integrable (fun y => ∑ i ∈ s y, ‖z y i‖ ^ 2) μ)
    (hE : (∫ y, ∑ i ∈ s y, ‖z y i‖ ^ 2 ∂μ) ≤ E) :
    |corr μ s e z δ h - corr μ s f z δ h| ≤ r * (K * E) := by
  unfold corr
  rw [← integral_sub hi hj]
  refine le_trans (abs_integral_le_integral_abs) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg K)) hr)
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae (hi.sub hj).abs ((hI.const_mul _).const_mul _)
  filter_upwards [he, hf, hdist, ha, hk] with y hey hfy hdy hay hky
  have col := column_degree (s y) (δ y) hay K hky h
  have aux (i j : ι) := abs_le.mp (product_stability _ _ (z y i) (z y j) hey hfy hr hdy)
  rw [abs_le]
  constructor
  · rw [neg_le, Pi.sub_apply, neg_sub]
    refine fiber_comparison (s y) _ (δ y) _ (z y) h K hr ?_ (hky h) col
    intro i j
    linarith [(aux i j).1]
  · exact fiber_comparison (s y) _ (δ y) _ (z y) h K hr (fun i j => (aux i j).2) (hky h) col

/-- The witness set H is chosen before the perturbed phase f. Each label
in H retains a positive correlation simultaneously for every admissible f.
The cardinality estimate is informative when L exceeds K E + 2 |D| t. -/
theorem many_stable_positive (D : Finset ℤ) (hp : ∀ h ∈ D, 0 < h)
    (s : Y → Finset ι) (e : Y → ℂ) (z : Y → ι → ℂ) (δ : Y → ι → ι → ℤ)
    (K : ℕ) {L E t r : ℝ} (hr : 0 ≤ r) (hmargin : r * (K * E) ≤ t) (ht : t < K * E)
    (he : ∀ᵐ y ∂μ, ‖e y‖ = 1)
    (ha : ∀ᵐ y ∂μ, ∀ i ∈ s y, ∀ j ∈ s y, δ y j i = -δ y i j)
    (hd : ∀ᵐ y ∂μ, ∀ i ∈ s y, ∀ j ∈ s y,
      δ y i j = 0 ∨ δ y i j ∈ D ∨ -δ y i j ∈ D)
    (hk : ∀ᵐ y ∂μ, ∀ h : ℤ, ∀ i ∈ s y,
      ((s y).filter (fun j => δ y i j = h)).card ≤ K)
    (hi : ∀ h ∈ insert 0 D, Integrable (fun y =>
      fiber (s y) (fun i => readout (e y) (z y i)) (δ y) h) μ)
    (hI : Integrable (fun y => ∑ i ∈ s y, ‖z y i‖ ^ 2) μ)
    (hE : (∫ y, ∑ i ∈ s y, ‖z y i‖ ^ 2 ∂μ) ≤ E)
    (hl : L ≤ ∫ y, (∑ i ∈ s y, readout (e y) (z y i)) ^ 2 ∂μ) :
    ∃ H ⊆ D, (L - K * E - 2 * D.card * t) / (2 * (K * E - t)) ≤ (H.card : ℝ) ∧
      ∀ f : Y → ℂ, (∀ᵐ y ∂μ, ‖f y‖ = 1) → (∀ᵐ y ∂μ, ‖e y ^ 2 - f y ^ 2‖ ≤ 2 * r) →
        ∀ h ∈ H, Integrable (fun y => fiber (s y) (fun i => readout (f y) (z y i)) (δ y) h) μ →
          0 < corr μ s f z δ h := by
  refine ⟨D.filter (fun h => t < corr μ s e z δ h), filter_subset _ _,
    many_positive D hp s e z δ K ht he ha hd hk hi hI hE hl, ?_⟩
  intro f hf hdist h hh hj
  obtain ⟨hhD, hgt⟩ := mem_filter.mp hh
  have bound := corr_stability s e f z δ h K hr he hf hdist ha hk
    (hi h (mem_insert_of_mem hhD)) hj hI hE
  linarith [(abs_le.mp bound).2]

end GoldbachCircleToolkit.PhaseFiberStabilityKit
