/-
Copyright (c) 2027 StudyingFather

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adapted from StudyingFather's proof in CGandGameEngineLearner/goldbach-proofs,
commit 00d1970d8de640777f5cd187ef17976426b25d5e, merged in PR #17396.
The source file has no separate copyright notice.
-/
import Mathlib

/-!
# Directional jump identities for finite-valued fields on the plane

Let a measurable field on the complex plane take finitely many values. Suppose
its real and imaginary parts have weak directional derivatives given by the same
finite measure, an integrable weight, and differences of two one-sided traces.
`Context.chain_rule` gives the corresponding identity after any real transform.

An even mollifier takes the mean of the two traces at almost every jump.
This yields a product rule. Interpolation on the finite image then handles
arbitrary transforms, including indicators of individual phases.
-/

noncomputable section
namespace GoldbachCircleToolkit.FiniteJump
open MeasureTheory Measure Filter Set Metric ContinuousLinearMap
open scoped Topology Convolution

def rad (i : ℕ) : ℝ := 1 / ((i:ℝ) + 1)
lemma rad_pos (i : ℕ) : 0 < rad i := by unfold rad; positivity
lemma rad_tendsto : Tendsto rad atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
lemma rad_tendsto' : Tendsto rad atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨rad_tendsto, Eventually.of_forall rad_pos⟩

def bump (i : ℕ) : ContDiffBump (0:ℂ) :=
  ⟨rad i / 2, rad i, half_pos (rad_pos i), half_lt_self (rad_pos i)⟩
def kernel (i : ℕ) := (bump i).normed volume
lemma kernel_neg (i : ℕ) (x : ℂ) : kernel i (-x) = kernel i x := (bump i).normed_neg x
lemma kernel_smooth (i : ℕ) : ContDiff ℝ (WithTop.some (⊤:WithTop ℕ)) (kernel i) :=
  (bump i).contDiff_normed
lemma kernel_cpt (i : ℕ) : HasCompactSupport (kernel i) := (bump i).hasCompactSupport_normed
lemma kernel_int (i : ℕ) (z : ℂ) : Integrable (fun w => kernel i (z-w)) :=
  ((bump i).integrable_normed (μ:=volume)).comp_sub_left z
lemma kernel_mass (i : ℕ) (z : ℂ) : (∫ w, kernel i (z-w)) = 1 := by
  rw [integral_sub_left_eq_self]
  exact (bump i).integral_normed
lemma kernel_supp (i : ℕ) (z w : ℂ) (h : w ∉ ball z (rad i)) : kernel i (z-w) = 0 := by
  by_contra hn
  have hmem : z-w ∈ Function.support ((bump i).normed volume) := hn
  rw [(bump i).support_normed_eq, mem_ball, dist_zero_right] at hmem
  exact h (by rw [mem_ball, dist_eq_norm_sub']; exact hmem)
lemma kernel_bound (i : ℕ) (x : ℂ) : kernel i x ≤ (4 / Real.pi) / (rad i)^2 := by
  have h := (bump i).normed_le_div_measure_closedBall_rOut volume 2
    (by change rad i ≤ 2 * (rad i / 2); linarith) x
  rw [Complex.finrank_real_complex, Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (bump i).rOut_pos.le] at h
  change kernel i x ≤ 2 ^ 2 / ((rad i)^2 * Real.pi) at h
  convert h using 1
  ring

def halfSpace (z n : ℂ) := {w : ℂ | (star n * (w-z)).re > 0}
lemma half_meas (z n : ℂ) : MeasurableSet (halfSpace z n) :=
  (isOpen_lt continuous_const (by fun_prop)).measurableSet

lemma cut_ae (z n : ℂ) (hn : ‖n‖ = 1) : ∀ᵐ w : ℂ, (star n * (w-z)).re ≠ 0 := by
  let L : ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun w => (star n * w).re
      map_add' := by intro x y; simp [mul_add]
      map_smul' := by intro c x; simp; ring }
  have hk : LinearMap.ker L ≠ ⊤ := by
    intro ht
    have hm : n ∈ LinearMap.ker L := by rw [ht]; trivial
    have hz : (star n * n).re = 0 := hm
    change (starRingEnd ℂ n * n).re = 0 at hz
    simp [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hn] at hz
  have hm := measure_preimage_add_right (μ:=volume) (-z) (LinearMap.ker L : Set ℂ)
  rw [Measure.addHaar_submodule volume _ hk] at hm
  rw [ae_iff]
  simpa only [not_ne_iff, sub_eq_add_neg] using! hm

lemma split_half {g : ℂ → ℝ} (hg : Integrable g) (z n : ℂ) (hn : ‖n‖ = 1) :
    (∫ w in halfSpace z n, g w) + (∫ w in halfSpace z (-n), g w) = ∫ w, g w := by
  rw [← integral_indicator (half_meas z n), ← integral_indicator (half_meas z (-n)),
      ← integral_add (hg.indicator (half_meas z n)) (hg.indicator (half_meas z (-n)))]
  apply integral_congr_ae
  filter_upwards [cut_ae z n hn] with w hw
  rcases hw.lt_or_gt with h | h <;>
    simp only [Set.indicator, halfSpace, mem_ofPred_eq, star_neg, neg_mul, Complex.neg_re, neg_pos, h, not_lt.mpr h.le, ite_true, ite_false, add_zero, zero_add]

lemma kernel_half (i : ℕ) (z n : ℂ) (hn : ‖n‖ = 1) :
    (∫ w in halfSpace z n, kernel i (z-w)) = 1/2 := by
  have hs := split_half (kernel_int i z) z n hn
  rw [kernel_mass] at hs
  have he : (∫ w in halfSpace z n, kernel i (z-w)) =
      ∫ w in halfSpace z (-n), kernel i (z-w) := by
    rw [← integral_indicator (half_meas z n), ← integral_indicator (half_meas z (-n)),
        ← integral_sub_left_eq_self _ volume (z+z)]
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by
      simp only [Set.indicator, halfSpace, mem_ofPred_eq, star_neg, neg_mul,
        show z+z-w-z = -(w-z) by ring, show z-(z+z-w) = -(z-w) by ring, mul_neg, kernel_neg]
  linarith

end GoldbachCircleToolkit.FiniteJump
end

noncomputable section
namespace GoldbachCircleToolkit.FiniteJump
open MeasureTheory Measure Filter Set Metric ContinuousLinearMap
open scoped Topology Convolution

structure Bdd (p : ℂ → ℝ) : Prop where
  meas : Measurable p
  bound : ∃ C : ℝ, ∀ z, ‖p z‖ ≤ C

variable {p q : ℂ → ℝ}

lemma Bdd.cpt (hc : Continuous p) (hf : HasCompactSupport p) : Bdd p :=
  ⟨hc.measurable, hf.exists_bound_of_continuous hc⟩

lemma Bdd.mul (hp : Bdd p) (hq : Bdd q) : Bdd (fun x => p x * q x) := by
  obtain ⟨C,hC⟩ := hp.bound
  obtain ⟨D,hD⟩ := hq.bound
  exact ⟨hp.meas.mul hq.meas, C*D, fun z => by
    rw [norm_mul]
    exact mul_le_mul (hC z) (hD z) (norm_nonneg _) ((norm_nonneg _).trans (hC z))⟩

lemma Bdd.loc (hp : Bdd p) : LocallyIntegrable p := by
  obtain ⟨C,hC⟩ := hp.bound
  apply locallyIntegrable_iff.mpr
  intro k hk
  exact (integrableOn_const (C:=C) hk.measure_lt_top.ne).mono' hp.meas.aestronglyMeasurable
    (Eventually.of_forall hC)

lemma Bdd.times {μ : Measure ℂ} (hp : Bdd p) (hq : Integrable q μ) :
    Integrable (fun z => p z * q z) μ := by
  obtain ⟨C,hC⟩ := hp.bound
  exact hq.bdd_mul hp.meas.aestronglyMeasurable (Eventually.of_forall hC)

lemma Bdd.times' {μ : Measure ℂ} (hp : Bdd p) (hq : Integrable q μ) :
    Integrable (fun z => q z * p z) μ := by
  obtain ⟨C,hC⟩ := hp.bound
  exact hq.mul_bdd hp.meas.aestronglyMeasurable (Eventually.of_forall hC)

def moll (i : ℕ) (p : ℂ → ℝ) : ℂ → ℝ := kernel i ⋆[lsmul ℝ ℝ] p

lemma moll_apply (i : ℕ) (p : ℂ → ℝ) (z : ℂ) :
    moll i p z = ∫ w, kernel i (z-w) * p w := by
  rw [moll, convolution_eq_swap]
  rfl

lemma Bdd.smooth (hp : Bdd p) (i : ℕ) :
    ContDiff ℝ (WithTop.some (⊤:WithTop ℕ)) (moll i p) :=
  (kernel_cpt i).contDiff_convolution_left (lsmul ℝ ℝ) (kernel_smooth i) hp.loc

lemma Bdd.moll_le (hp : Bdd p) {C : ℝ} (hC : ∀ z, ‖p z‖ ≤ C) (i : ℕ) (z : ℂ) :
    ‖moll i p z‖ ≤ C := by
  rw [moll_apply]
  calc
    _ ≤ ∫ w, ‖kernel i (z-w) * p w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w, kernel i (z-w) * C := by
      apply integral_mono (hp.times' (kernel_int i z)).norm ((kernel_int i z).mul_const C)
      intro w
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ kernel i (z-w) from (bump i).nonneg_normed _)]
      exact mul_le_mul_of_nonneg_left (hC w) (show 0 ≤ kernel i (z-w) from (bump i).nonneg_normed _)
    _ = C := by rw [integral_mul_const, kernel_mass, one_mul]

lemma Bdd.moll_ae (hp : Bdd p) : ∀ᵐ z, Tendsto (fun i => moll i p z) atTop (𝓝 (p z)) :=
  ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ:=bump) (K:=2) rad_tendsto
    (Eventually.of_forall fun i => by change rad i ≤ 2 * (rad i / 2); linarith) hp.loc

lemma Bdd.moll_integral {μ : Measure ℂ} {g : ℂ → ℝ} (hp : Bdd p) (hq : Integrable q μ)
    (h : ∀ᵐ z ∂μ, Tendsto (fun i => moll i p z) atTop (𝓝 (g z))) :
    Tendsto (fun i => ∫ z, q z * moll i p z ∂μ) atTop (𝓝 (∫ z, q z * g z ∂μ)) := by
  obtain ⟨C,hC⟩ := hp.bound
  refine tendsto_integral_of_dominated_convergence (fun z => ‖q z‖ * C)
    (fun i => hq.aestronglyMeasurable.mul (hp.smooth i).continuous.aestronglyMeasurable)
    (hq.norm.mul_const C) (fun i => Eventually.of_forall fun z => ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hp.moll_le hC i z) (norm_nonneg _)
  · filter_upwards [h] with z hz using tendsto_const_nhds.mul hz

lemma Bdd.der_moll (hp : Bdd p) (i : ℕ) (z v : ℂ) :
    fderiv ℝ (moll i p) z v = ∫ w, p w * fderiv ℝ (kernel i) (z-w) v := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  have hk : ContDiff ℝ 1 (kernel i) := (bump i).contDiff_normed
  have hd := (kernel_cpt i).hasFDerivAt_convolution_left L hk hp.loc z
  have hint := ((kernel_cpt i).fderiv ℝ).convolutionExists_left (L.precompL ℂ)
    (hk.continuous_fderiv one_ne_zero) hp.loc z
  rw [moll, hd.fderiv, convolution_eq_swap, ContinuousLinearMap.integral_apply]
  · simp only [precompL_apply, L, lsmul_apply, smul_eq_mul, mul_comm]
  · have hint2 := convolutionExistsAt_flip.mpr hint
    exact hint2

lemma swap_moll {μ : Measure ℂ} [SFinite μ] (hp : Integrable p) (hq : Integrable q μ)
    (i : ℕ) :
    (∫ z, p z * (∫ w, q w * kernel i (z-w) ∂μ)) = ∫ w, q w * moll i p w ∂μ := by
  obtain ⟨C,hC⟩ := (kernel_cpt i).exists_bound_of_continuous (show Continuous (kernel i) from (bump i).continuous_normed)
  have hi : Integrable (Function.uncurry (fun z w => p z * (q w * kernel i (z-w))))
      (volume.prod μ) := by
    simp only [← mul_assoc]
    exact (hp.mul_prod hq).mul_bdd
      ((show Continuous (kernel i) from (bump i).continuous_normed).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun x => hC (x.1-x.2))
  simp_rw [← integral_const_mul, integral_integral_swap hi, moll_apply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => integral_congr_ae (Eventually.of_forall fun z => ?_))
  dsimp only
  rw [← kernel_neg i (w-z), neg_sub]
  ring

end GoldbachCircleToolkit.FiniteJump
end

noncomputable section
namespace GoldbachCircleToolkit.FiniteJump
open MeasureTheory Measure Filter Set Metric ContinuousLinearMap
open scoped Topology Convolution

/-- A measurable field with finite range. Its values may have arbitrary norms. -/
structure Simple (u : ℂ → ℂ) : Prop where
  meas : Measurable u
  finite : (range u).Finite

/-- The normalized mean deviation from a trace value tends to zero on a half-ball. -/
def Trace (u : ℂ → ℂ) (a z n : ℂ) : Prop :=
  Tendsto (fun r : ℝ => (∫ w in ball z r ∩ halfSpace z n, ‖u w-a‖) / r^2)
    (𝓝[>] 0) (𝓝 0)

variable {u : ℂ → ℂ} {a b z n : ℂ}

lemma Simple.bdd (hu : Simple u) (p : ℂ → ℝ) : Bdd (fun x => p (u x)) := by
  constructor
  · intro s _
    have hm : MeasurableSet (range u ∩ p ⁻¹' s) := (hu.finite.inter_of_left _).measurableSet
    convert hu.meas hm using 1
    ext x
    simp
  · obtain ⟨C,hC⟩ := (hu.finite.image (fun y => ‖p y‖)).exists_le
    exact ⟨C, fun z => hC _ ⟨u z, mem_range_self _, rfl⟩⟩

lemma Simple.lip (hu : Simple u) (p : ℂ → ℝ) (a : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖p (u w) - p a‖ ≤ C * ‖u w - a‖ := by
  obtain ⟨C,hC⟩ := (hu.finite.image (fun y => ‖p y - p a‖ / ‖y - a‖)).exists_le
  refine ⟨max C 0, le_max_right _ _, fun w => ?_⟩
  by_cases h : u w = a
  · simp [h]
  exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))).mp
    ((hC _ ⟨u w, mem_range_self _, rfl⟩).trans (le_max_left _ _))

lemma Simple.tendsto_half (hu : Simple u) (p : ℂ → ℝ) (hn : ‖n‖ = 1) (ha : Trace u a z n) :
    Tendsto (fun i => ∫ w in halfSpace z n, kernel i (z-w) * p (u w)) atTop (𝓝 (p a / 2)) := by
  obtain ⟨C,hC,hp⟩ := hu.lip p a
  have ht : Tendsto (fun i => 4 / Real.pi * C *
        ((∫ w in ball z (rad i) ∩ halfSpace z n, ‖u w-a‖) / (rad i)^2))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using ((ha.comp rad_tendsto').const_mul (4 / Real.pi * C))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) ht
  let f := fun w => kernel i (z-w) * (p (u w) - p a)
  have hi := ((hu.bdd (fun y => p y - p a)).times' (kernel_int i z))
  have e : (∫ w in halfSpace z n, kernel i (z-w) * p (u w)) - p a/2 =
      ∫ w in ball z (rad i) ∩ halfSpace z n, f w := by
    rw [← Measure.restrict_restrict measurableSet_ball,
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun w hw => show f w = 0 by simp [f, kernel_supp i z w hw])]
    simp only [f, mul_sub]
    rw [integral_sub (((hu.bdd p).times' (kernel_int i z)).integrableOn)
      (((kernel_int i z).mul_const (p a)).integrableOn), integral_mul_const, kernel_half i z n hn]
    ring
  rw [e]
  let T := ball z (rad i) ∩ halfSpace z n
  have hh : IntegrableOn (fun w => ‖u w-a‖) T :=
    ((hu.bdd (fun y => ‖y-a‖)).loc.integrableOn_isCompact
      (isCompact_closedBall z (rad i))).mono_set (inter_subset_left.trans ball_subset_closedBall)
  calc
    _ ≤ ∫ w in T, ‖f w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w in T, ((4 / Real.pi) / (rad i)^2 * C) * ‖u w-a‖ := by
      apply integral_mono hi.norm.integrableOn (hh.const_mul _)
      intro w
      dsimp only [f]
      rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ kernel i (z-w) from (bump i).nonneg_normed _), mul_assoc]
      exact mul_le_mul (kernel_bound i _) (hp w) (norm_nonneg _) (by positivity)
    _ = _ := by rw [integral_const_mul]; dsimp [T]; ring

/-- An even mollifier converges to the mean of the transformed one-sided traces. -/
lemma Simple.tendsto_avg (hu : Simple u) (p : ℂ → ℝ) (hn : ‖n‖ = 1)
    (ha : Trace u a z n) (hb : Trace u b z (-n)) :
    Tendsto (fun i => moll i (fun x => p (u x)) z) atTop (𝓝 ((p a+p b)/2)) := by
  rw [add_div]
  refine ((hu.tendsto_half p hn ha).add
    (hu.tendsto_half p (by simpa using hn) hb)).congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [moll_apply]
  exact split_half ((hu.bdd p).times' (kernel_int i z)) z n hn

lemma Simple.trace_range (hu : Simple u) (hn : ‖n‖ = 1) (ha : Trace u a z n) : a ∈ range u := by
  classical
  by_contra h
  let p := fun x : ℂ => if x = a then (1:ℝ) else 0
  have hzero : ∀ x, p (u x) = 0 := fun x => ite_eq_right (fun hx => h ⟨x,hx⟩)
  have hh := hu.tendsto_half p hn ha
  simp only [hzero, mul_zero, integral_zero] at hh
  have he := tendsto_nhds_unique hh tendsto_const_nhds
  norm_num [p] at he

end GoldbachCircleToolkit.FiniteJump
end

noncomputable section
namespace GoldbachCircleToolkit.FiniteJump
open MeasureTheory Measure Filter Set Metric ContinuousLinearMap
open scoped Topology Convolution

lemma Bdd.tendsto_mul {p f : ℂ → ℝ} {z : ℂ} {x : ℝ} (hp : Bdd p)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (h : Tendsto (fun i => moll i p z) atTop (𝓝 x)) :
    Tendsto (fun i => moll i (fun w => p w * f w) z) atTop (𝓝 (x * f z)) := by
  let g := fun w => p w * (f w - f z)
  obtain ⟨C,hC⟩ := hp.bound
  have ht : Tendsto g (𝓝 z) (𝓝 0) := by
    apply squeeze_zero_norm (a := fun w => C * ‖f w - f z‖)
    · intro w
      rw [show g w = _ from rfl, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC w) (norm_nonneg _)
    · simpa only [sub_self, norm_zero, mul_zero] using
        (((hf.tendsto z).sub_const (f z)).norm.const_mul C)
  have hm : Measurable g := hp.meas.mul (hf.measurable.sub_const _)
  have h0 : Tendsto (fun i => moll i g z) atTop (𝓝 0) :=
    ContDiffBump.convolution_tendsto_right (φ:=bump) (g:=fun _ => g) rad_tendsto
      (Eventually.of_forall fun _ => hm.aestronglyMeasurable) (ht.comp tendsto_snd)
      tendsto_const_nhds
  have h1 := h0.add (h.mul_const (f z))
  rw [zero_add] at h1
  refine h1.congr' (Eventually.of_forall fun i => ?_)
  simp only [moll_apply, g, mul_sub, ← mul_assoc]
  rw [integral_sub ((hp.mul (Bdd.cpt hf hfc)).times' (kernel_int i z) |>.congr
    (Eventually.of_forall fun w => (mul_assoc (kernel i (z-w)) (p w) (f w)).symm))
    ((hp.times' (kernel_int i z)).mul_const (f z)), integral_mul_const _ (fun w => kernel i (z-w)*p w),
    sub_add_cancel]

abbrev Smooth (f : ℂ → ℝ) := ContDiff ℝ (WithTop.some (⊤:WithTop ℕ)) f

/-- Smooth test functions with compact support contained in the open set. -/
def Test (O : Set ℂ) (f : ℂ → ℝ) : Prop :=
  Smooth f ∧ HasCompactSupport f ∧ tsupport f ⊆ O

lemma nz : (WithTop.some (⊤:WithTop ℕ) : WithTop (WithTop ℕ)) ≠ 0 := by
  change WithTop.some (⊤:WithTop ℕ) ≠ WithTop.some (0:WithTop ℕ)
  simpa only [ne_eq, WithTop.coe_inj] using (show (⊤:WithTop ℕ) ≠ 0 by simp)

variable {O : Set ℂ} {f g : ℂ → ℝ}

lemma Test.der_int (hf : Test O f) (v : ℂ) : Integrable (fun z => fderiv ℝ f z v) := by
  exact ((hf.1.continuous_fderiv nz).clm_apply continuous_const).integrable_of_hasCompactSupport
    ((hf.2.1.fderiv ℝ).comp_left (g:=fun T : ℂ →L[ℝ] ℝ => T v) rfl)

lemma Test.prod (hf : Test O f) (hg : Smooth g) : Test O (fun x => f x * g x) :=
  ⟨hf.1.mul hg, hf.2.1.mul_right, tsupport_mul_subset_left.trans hf.2.2⟩

lemma shifted (i : ℕ) (z v w : ℂ) : fderiv ℝ (fun y => kernel i (z-y)) w v =
    -fderiv ℝ (kernel i) (z-w) v := by
  have hd := ((kernel_smooth i).differentiable nz (z-w)).hasFDerivAt.comp w
    ((hasFDerivAt_const (𝕜:=ℝ) z w).sub (hasFDerivAt_id w))
  rw [show (fun y => kernel i (z-y)) = kernel i ∘ (fun y => z-y) from rfl, hd.fderiv]
  simp

lemma Test.window (hO : IsOpen O) (hf : Test O f) :
    ∀ᶠ i in atTop, ∀ z, f z ≠ 0 → Test O (fun y => kernel i (z-y)) := by
  obtain ⟨δ,hδ,hsub⟩ := hf.2.1.isCompact.exists_cthickening_subset_open hO hf.2.2
  filter_upwards [rad_tendsto.eventually (gt_mem_nhds hδ)] with i hi z hz
  have hs : tsupport (fun y => kernel i (z-y)) ⊆ closedBall z δ := by
    apply closure_minimal _ isClosed_closedBall
    exact fun w hw => ball_subset_closedBall (ball_subset_ball hi.le
      (by_contra fun hn => hw (kernel_supp i z w hn)))
  exact ⟨(kernel_smooth i).comp (contDiff_const.sub contDiff_id), (isCompact_closedBall z δ).of_isClosed_subset
    (isClosed_tsupport _) hs, hs.trans ((closedBall_subset_cthickening
      (subset_tsupport f hz) δ).trans hsub)⟩

lemma test_zero {O : Set ℂ} {f : ℂ → ℝ} (hf : Test O f) (v : ℂ) :
    (∫ z, fderiv ℝ f z v) = 0 := by
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
    (f:=fun _ : ℂ => (1:ℝ)) (g:=f) (v:=v) (by simp)
    (by simpa using hf.der_int v)
    (by simpa using hf.1.continuous.integrable_of_hasCompactSupport (μ:=volume) hf.2.1)
    (fun _ _ => differentiableAt_const _) (fun z _ => hf.1.differentiable nz z)
  simpa using hh

/-- Data for a directional jump measure. The factor `d` multiplies the trace difference.
The measure is finite and the two one-sided traces exist almost everywhere for it. -/
structure Context where
  O : Set ℂ
  op : IsOpen O
  μ : Measure ℂ
  fin : IsFiniteMeasure μ
  u : ℂ → ℂ
  hu : Simple u
  a : ℂ → ℂ
  b : ℂ → ℂ
  ha : Simple a
  hb : Simple b
  d : ℂ → ℝ
  hd : Integrable d μ
  v : ℂ
  trace : ∀ᵐ z ∂μ, ∃ n, ‖n‖ = 1 ∧ Trace u (a z) z n ∧ Trace u (b z) z (-n)

namespace Context
variable (D : Context)

def jump (p : ℂ → ℝ) (z : ℂ) := D.d z * (p (D.a z) - p (D.b z))
def avg (p : ℂ → ℝ) (z : ℂ) := (p (D.a z) + p (D.b z))/2
/-- The weak derivative in direction `v` has density `jump p` with respect to `μ`. -/
def Rule (p : ℂ → ℝ) := ∀ f, Test D.O f →
  (∫ z, p (D.u z) * fderiv ℝ f z D.v) = -(∫ z, D.jump p z * f z ∂D.μ)

lemma jump_int (p : ℂ → ℝ) : Integrable (D.jump p) D.μ := by
  unfold jump
  simp only [mul_sub]
  exact ((D.ha.bdd p).times' D.hd).sub ((D.hb.bdd p).times' D.hd)

lemma avg_bdd (p : ℂ → ℝ) : Bdd (D.avg p) := by
  obtain ⟨C,hC⟩ := (D.ha.bdd p).bound
  obtain ⟨E,hE⟩ := (D.hb.bdd p).bound
  refine ⟨((D.ha.bdd p).meas.add (D.hb.bdd p).meas).div_const _, (C+E)/2, fun z => ?_⟩
  rw [avg, norm_div, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (hC z) (hE z))) (by norm_num)

lemma tendsto_avg (p : ℂ → ℝ) :
    ∀ᵐ z ∂D.μ, Tendsto (fun i => moll i (fun w => p (D.u w)) z) atTop (𝓝 (D.avg p z)) := by
  filter_upwards [D.trace] with z hz
  obtain ⟨n,hn,ha,hb⟩ := hz
  exact D.hu.tendsto_avg p hn ha hb

end Context
end GoldbachCircleToolkit.FiniteJump
end

noncomputable section
namespace GoldbachCircleToolkit.FiniteJump
open MeasureTheory Measure Filter Set Metric ContinuousLinearMap
open scoped Topology Convolution
namespace Context
variable {D : Context} {p q f : ℂ → ℝ}

lemma Rule.moll_der (hq : D.Rule q) (i : ℕ) (z : ℂ)
    (hz : Test D.O (fun y => kernel i (z-y))) :
    fderiv ℝ (moll i (fun x => q (D.u x))) z D.v =
      ∫ w, D.jump q w * kernel i (z-w) ∂D.μ := by
  have hh := hq _ hz
  simp only [shifted, mul_neg, integral_neg, neg_inj] at hh
  rw [(D.hu.bdd q).der_moll]
  exact hh

lemma Rule.test_moll (hp : D.Rule p) (hq : D.Rule q) (hf : Test D.O f) :
    ∀ᶠ i in atTop,
      (∫ z, p (D.u z) * fderiv ℝ f z D.v * moll i (fun x => q (D.u x)) z) +
      (∫ z, D.jump q z * moll i (fun x => p (D.u x) * f x) z ∂D.μ) =
      -(∫ z, D.jump p z * f z * moll i (fun x => q (D.u x)) z ∂D.μ) := by
  let := D.fin
  filter_upwards [hf.window D.op] with i hi
  let G := moll i (fun x => q (D.u x))
  have hG : Smooth G := (D.hu.bdd q).smooth i
  have hF := hp _ (hf.prod hG)
  have he : (fun z => p (D.u z) * fderiv ℝ (fun x => f x * G x) z D.v) =
      fun z => p (D.u z) * fderiv ℝ f z D.v * G z +
        p (D.u z) * f z * fderiv ℝ G z D.v := by
    funext z
    change p (D.u z) * fderiv ℝ (f * G) z D.v = _
    rw [fderiv_mul (hf.1.differentiable nz z) (hG.differentiable nz z)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hGi : Bdd G := by
    obtain ⟨C,hC⟩ := (D.hu.bdd q).bound
    exact ⟨hG.continuous.measurable,C,(D.hu.bdd q).moll_le hC i⟩
  have hfi : Integrable f := hf.1.continuous.integrable_of_hasCompactSupport hf.2.1
  have hder : Integrable (fun z => p (D.u z) * f z * fderiv ℝ G z D.v) := by
    have hcc : Continuous (fun z => f z * fderiv ℝ G z D.v) :=
      hf.1.continuous.mul ((hG.continuous_fderiv nz).clm_apply continuous_const)
    simp only [mul_assoc]
    exact (D.hu.bdd p).times (hcc.integrable_of_hasCompactSupport hf.2.1.mul_right)
  have hm : (∫ z, p (D.u z) * f z * fderiv ℝ G z D.v) =
      ∫ w, D.jump q w * moll i (fun z => p (D.u z) * f z) w ∂D.μ := by
    rw [← swap_moll ((D.hu.bdd p).times hfi) (D.jump_int q)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [G]
    by_cases h : f z = 0
    · simp [h]
    rw [hq.moll_der i z (hi z h)]
  rw [he, integral_add (hGi.times' ((D.hu.bdd p).times (hf.der_int D.v))) hder, hm] at hF
  simpa only [mul_assoc] using! hF

/-- Apply the two weak identities to smooth cutoffs and pass to the symmetric trace limit. -/
lemma Rule.prod (hp : D.Rule p) (hq : D.Rule q) : D.Rule (fun x => p x * q x) := by
  intro f hf
  have hb := Bdd.cpt hf.1.continuous hf.2.1
  have h1 := (D.hu.bdd q).moll_integral ((D.hu.bdd p).times (hf.der_int D.v)) (D.hu.bdd q).moll_ae
  have h2 := ((D.hu.bdd p).mul hb).moll_integral (g:=fun z => D.avg p z * f z)
    (D.jump_int q) (by
      filter_upwards [D.tendsto_avg p] with z hz
      exact (D.hu.bdd p).tendsto_mul hf.1.continuous hf.2.1 hz)
  have h3 := (D.hu.bdd q).moll_integral (hb.times' (D.jump_int p)) (D.tendsto_avg q)
  have ht := tendsto_nhds_unique ((h1.add h2).congr' (hp.test_moll hq hf)) h3.neg
  have hL : (∫ z, p (D.u z) * q (D.u z) * fderiv ℝ f z D.v) =
      ∫ z, p (D.u z) * fderiv ℝ f z D.v * q (D.u z) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by ring
  have hR : (∫ z, D.jump (fun x => p x * q x) z * f z ∂D.μ) =
      (∫ z, D.jump p z * f z * D.avg q z ∂D.μ) +
      (∫ z, D.jump q z * (D.avg p z * f z) ∂D.μ) := by
    rw [← integral_add ((D.avg_bdd q).times' (hb.times' (D.jump_int p)))
      (((D.avg_bdd p).mul hb).times' (D.jump_int q))]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by simp only [jump, avg]; ring
  rw [hL,hR]
  linarith only [ht]

end Context
end GoldbachCircleToolkit.FiniteJump
end

noncomputable section
namespace GoldbachCircleToolkit.FiniteJump
open MeasureTheory Measure Filter Set Metric
open scoped Topology
namespace Context
variable {D : Context} {p q : ℂ → ℝ}

lemma Rule.add (hp : D.Rule p) (hq : D.Rule q) : D.Rule (fun x => p x + q x) := by
  intro f hf
  have hb := Bdd.cpt hf.1.continuous hf.2.1
  have h : D.jump (fun x => p x + q x) = fun z => D.jump p z + D.jump q z := by
    funext z
    unfold jump
    ring
  simp only [h, add_mul]
  rw [integral_add ((D.hu.bdd p).times (hf.der_int D.v)) ((D.hu.bdd q).times (hf.der_int D.v)),
      integral_add (hb.times' (D.jump_int p)) (hb.times' (D.jump_int q)), hp f hf, hq f hf]
  ring

lemma Rule.scale (hp : D.Rule p) (c : ℝ) : D.Rule (fun x => c * p x) := by
  intro f hf
  have h : D.jump (fun x => c * p x) = fun z => c * D.jump p z := by
    funext z
    unfold jump
    ring
  simp only [h, mul_assoc, integral_const_mul]
  have : (∫ z, p (D.u z) * fderiv ℝ f z D.v) = -(∫ z, D.jump p z * f z ∂D.μ) := hp f hf
  rw [this]
  ring

lemma Rule.congr (hp : D.Rule p) (h : EqOn p q (range D.u)) : D.Rule q := by
  intro f hf
  have e : ∀ z, q (D.u z) = p (D.u z) := fun z => (h (mem_range_self _)).symm
  simp only [e]
  rw [hp f hf]
  congr 1
  apply integral_congr_ae
  filter_upwards [D.trace] with z hz
  obtain ⟨n,hn,ha,hb⟩ := hz
  simp only [jump, h (D.hu.trace_range hn ha), h (D.hu.trace_range (by simpa using hn) hb)]

lemma const_rule (D : Context) (c : ℝ) : D.Rule (fun _ => c) := by
  intro f hf
  rw [integral_const_mul, test_zero hf]
  simp [jump]

lemma separate (hr : D.Rule Complex.re) (hi : D.Rule Complex.im) (x y : ℂ) (h : x ≠ y) :
    ∃ r : ℂ → ℝ, D.Rule r ∧ r x = 1 ∧ r y = 0 := by
  obtain ⟨p,hp,hne⟩ : ∃ p : ℂ → ℝ, D.Rule p ∧ p x ≠ p y := by
    by_cases e : x.re = y.re
    · exact ⟨_,hi,fun he => h (Complex.ext e he)⟩
    exact ⟨_,hr,e⟩
  refine ⟨_, (hp.add (const_rule D (-p y))).scale ((p x - p y)⁻¹), ?_, ?_⟩
  · rw [← sub_eq_add_neg, inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
  · simp

lemma delta (hr : D.Rule Complex.re) (hi : D.Rule Complex.im) (x : ℂ) (s : Set ℂ)
    (hs : s.Finite) (hx : x ∉ s) :
    ∃ r : ℂ → ℝ, D.Rule r ∧ r x = 1 ∧ ∀ y ∈ s, r y = 0 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨_,const_rule D 1,rfl,by simp⟩
  | @insert y s _ _ ih =>
    obtain ⟨r,hr',h1,h0⟩ := ih (fun h => hx (mem_insert_of_mem y h))
    obtain ⟨q,hq,q1,q0⟩ := separate hr hi x y (fun e => hx (e.symm ▸ mem_insert y s))
    refine ⟨_,hr'.prod hq, by simp [h1,q1], ?_⟩
    rintro w (rfl | hw)
    · simp [q0]
    · simp [h0 w hw]

lemma interpolate (hr : D.Rule Complex.re) (hi : D.Rule Complex.im) (s : Set ℂ)
    (hs : s.Finite) (p : ℂ → ℝ) : ∃ q, D.Rule q ∧ EqOn q p s := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨_,const_rule D 0, by simp⟩
  | @insert x s hx hs ih =>
    obtain ⟨q,hq,e⟩ := ih
    obtain ⟨r,hr',h1,h0⟩ := delta hr hi x s hs hx
    refine ⟨_,hq.add (hr'.scale (p x - q x)), ?_⟩
    rintro w (rfl | hw)
    · simp [h1]
    · simp [h0 w hw, e hw]

/-- The two coordinate identities imply the weak jump formula for any real transform
of the field. Finite interpolation removes all regularity assumptions on the transform. -/
theorem chain_rule (hr : D.Rule Complex.re) (hi : D.Rule Complex.im) (p : ℂ → ℝ) :
    D.Rule p := by
  obtain ⟨q,hq,e⟩ := interpolate hr hi _ D.hu.finite p
  exact hq.congr e

end Context
end GoldbachCircleToolkit.FiniteJump
end
