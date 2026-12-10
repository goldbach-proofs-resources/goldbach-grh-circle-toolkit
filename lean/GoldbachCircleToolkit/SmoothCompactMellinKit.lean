import Mathlib

/-!
# Smooth `C^3` Compactly Supported Bump Functions and Mellin Inversion

This module provides explicit piecewise-polynomial `C^3` step/bump/cutoff functions
together with general Mellin transform cubic vertical decay and Mellin inversion for
arbitrary compactly supported `C^3` real functions on `(a, b) ⊆ (0, ∞)`.

Main public declarations in `GoldbachCircleToolkit.SmoothCompactMellin`:
* `stepPoly`, `step3`, `contDiff_step3`: explicit degree-7 Hermite `C^3` unit step
* `bump3`, `contDiff_bump3`: explicit `C^3` bump strictly positive on `(a, b)`
* `psiDelta`, `contDiff_psiDelta`: `C^3` plateau cutoff equal to `1` on `[δ, 2]` and `0` outside `(δ/2, 3)`
* `mellin_eq_intervalIntegral`, `mellinConvergent_of_contDiff3`, `verticalIntegrable_mellin_of_contDiff3`
* `norm_mellin_le_of_contDiff3`: `O((1 + |τ|)^{-3})` vertical decay on every strip line `Re s = σ`
* `mellin_inversion_of_contDiff3`: Mellin inversion formula for compactly supported `C^3` weights

Contributed by `@xiyveyveyve` under Apache-2.0 (distilled from independent
formalization work in `goldbach-proofs`).
-/

namespace GoldbachCircleToolkit.SmoothCompactMellin

open scoped BigOperators Topology
open MeasureTheory Set Complex

noncomputable section

/-- Degree-7 Hermite smooth step polynomial: `0` at `0`, `1` at `1`, with
first three derivatives vanishing at both `0` and `1`. -/
def stepPoly (t : ℝ) : ℝ :=
  t ^ 4 * (35 - 84 * t + 70 * t ^ 2 - 20 * t ^ 3)

/-- `C^3` smooth step function on `ℝ`: `0` for `t ≤ 0`, `1` for `t ≥ 1`. -/
def step3 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else stepPoly t

lemma stepPoly_zero : stepPoly 0 = 0 := by unfold stepPoly; ring
lemma stepPoly_one : stepPoly 1 = 1 := by unfold stepPoly; ring

lemma hasDerivAt_stepPoly (t : ℝ) :
    HasDerivAt stepPoly (140 * t ^ 3 * (1 - t) ^ 3) t := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * t ^ 3) t := by
    simpa using hasDerivAt_pow 4 t
  have h2 : HasDerivAt (fun x : ℝ => (35 : ℝ) - 84 * x + 70 * x ^ 2 - 20 * x ^ 3)
      (0 - 84 * 1 + 70 * (2 * t ^ 1) - 20 * (3 * t ^ 2)) t := by
    have ha : HasDerivAt (fun _ : ℝ => (35 : ℝ)) 0 t := hasDerivAt_const t 35
    have hb : HasDerivAt (fun x : ℝ => 84 * x) (84 * 1) t := (hasDerivAt_id t).const_mul 84
    have hc : HasDerivAt (fun x : ℝ => 70 * x ^ 2) (70 * (2 * t ^ 1)) t :=
      (hasDerivAt_pow 2 t).const_mul 70
    have hd : HasDerivAt (fun x : ℝ => 20 * x ^ 3) (20 * (3 * t ^ 2)) t :=
      (hasDerivAt_pow 3 t).const_mul 20
    exact ((ha.sub hb).add hc).sub hd
  have hmul := h1.mul h2
  have heq : (4 * t ^ 3) * (35 - 84 * t + 70 * t ^ 2 - 20 * t ^ 3) +
      t ^ 4 * (0 - 84 * 1 + 70 * (2 * t ^ 1) - 20 * (3 * t ^ 2)) =
      140 * t ^ 3 * (1 - t) ^ 3 := by ring
  rw [heq] at hmul
  exact hmul

lemma stepPoly_mono : MonotoneOn stepPoly (Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun x _ => (hasDerivAt_stepPoly x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_stepPoly x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_stepPoly x).deriv]
  have h1 : 0 ≤ x := hx.1.le
  have h2 : 0 ≤ 1 - x := by linarith [hx.2]
  positivity

lemma step3_nonneg (t : ℝ) : 0 ≤ step3 t := by
  unfold step3
  split_ifs with h1 h2
  · exact le_rfl
  · exact zero_le_one
  · rw [← stepPoly_zero]
    exact stepPoly_mono ⟨le_rfl, zero_le_one⟩ ⟨by linarith, by linarith⟩ (by linarith)

lemma step3_le_one (t : ℝ) : step3 t ≤ 1 := by
  unfold step3
  split_ifs with h1 h2
  · exact zero_le_one
  · exact le_rfl
  · rw [← stepPoly_one]
    exact stepPoly_mono ⟨by linarith, by linarith⟩ ⟨zero_le_one, le_rfl⟩ (by linarith)

lemma step3_eq_zero {t : ℝ} (ht : t ≤ 0) : step3 t = 0 := by
  simp [step3, ht]

lemma step3_eq_one {t : ℝ} (ht : 1 ≤ t) : step3 t = 1 := by
  have h0 : ¬ t ≤ 0 := by linarith
  simp [step3, h0, ht]

/-- First derivative of `step3`. -/
def step3Deriv1 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 140 * t ^ 3 * (1 - t) ^ 3

/-- Second derivative of `step3`. -/
def step3Deriv2 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 420 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t)

/-- Third derivative of `step3`. -/
def step3Deriv3 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 840 * t * (1 - t) * (1 - 5 * t + 5 * t ^ 2)

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' a : ℝ}
    (hL : HasDerivWithinAt f f' (Iic a) a) (hR : HasDerivWithinAt f f' (Ici a) a) :
    HasDerivAt f f' a := by
  have hu := hL.union hR
  rw [Iic_union_Ici] at hu
  exact hu.hasDerivAt Filter.univ_mem

private lemma continuousAt_of_Iic_Ici {f : ℝ → ℝ} {a : ℝ}
    (hL : ContinuousWithinAt f (Iic a) a) (hR : ContinuousWithinAt f (Ici a) a) :
    ContinuousAt f a := by
  have hu := hL.union hR
  rw [Iic_union_Ici] at hu
  exact hu.continuousAt Filter.univ_mem

private lemma hasDerivAt_piecewise_zero_const {f g : ℝ → ℝ} {c0 c1 : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t)
    (hf0 : f 0 = c0) (hf1 : f 1 = c1) (hg0 : g 0 = 0) (hg1 : g 1 = 0) (t : ℝ) :
    HasDerivAt (fun x => if x ≤ 0 then c0 else if 1 ≤ x then c1 else f x)
      (if t ≤ 0 then 0 else if 1 ≤ t then 0 else g t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hev : (fun x => if x ≤ 0 then c0 else if 1 ≤ x then c1 else f x) =ᶠ[𝓝 t]
        (fun _ => c0) := by
      filter_upwards [Iio_mem_nhds ht0] with x hx
      have hx0 : x ≤ 0 := le_of_lt (Set.mem_Iio.mp hx)
      simp [hx0]
    rw [ite_eq_left ht0.le]
    exact (hasDerivAt_const t c0).congr_of_eventuallyEq hev
  · rw [ite_eq_left (le_refl (0 : ℝ))]
    have hL : HasDerivWithinAt (fun x => if x ≤ 0 then c0 else if 1 ≤ x then c1 else f x)
        0 (Iic 0) 0 := by
      refine (hasDerivAt_const (0 : ℝ) c0).hasDerivWithinAt.congr ?_ (by simp)
      intro x hx; simp [Set.mem_Iic.mp hx]
    have hR : HasDerivWithinAt (fun x => if x ≤ 0 then c0 else if 1 ≤ x then c1 else f x)
        0 (Ici 0) 0 := by
      have hsub : (fun x => if x ≤ 0 then c0 else if 1 ≤ x then c1 else f x) =ᶠ[𝓝[≥] 0] f := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
          self_mem_nhdsWithin] with x hx1 hx0
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hx0) with rfl | hxpos
        · simp [hf0]
        · have hn0 : ¬ x ≤ 0 := not_le.mpr hxpos
          have hn1 : ¬ 1 ≤ x := not_le.mpr (Set.mem_Iio.mp hx1)
          simp [hn0, hn1]
      have hf0' : HasDerivWithinAt f 0 (Ici 0) 0 := by
        simpa only [hg0] using (hf 0).hasDerivWithinAt (s := Ici 0)
      exact hf0'.congr_of_eventuallyEq hsub (by simp [hf0])
    exact hasDerivAt_of_Iic_Ici hL hR
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hev : (fun x => if x ≤ 0 then c0 else if 1 ≤ x then c1 else f x) =ᶠ[𝓝 t] f := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with x hx
        have h1 : ¬ x ≤ 0 := not_le.mpr (Set.mem_Ioo.mp hx).1
        have h2 : ¬ 1 ≤ x := not_le.mpr (Set.mem_Ioo.mp hx).2
        simp [h1, h2]
      rw [ite_eq_right (not_le.mpr ht0), ite_eq_right (not_le.mpr ht1)]
      exact (hf t).congr_of_eventuallyEq hev
    · rw [ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0), ite_eq_left (le_refl (1 : ℝ))]
      have hR : HasDerivWithinAt (fun x => if x ≤ 0 then c0 else if 1 ≤ x then c1 else f x)
          0 (Ici 1) 1 := by
        refine (hasDerivAt_const (1 : ℝ) c1).hasDerivWithinAt.congr ?_ (by simp)
        intro x hx
        have hx1 : 1 ≤ x := Set.mem_Ici.mp hx
        have hn0 : ¬ x ≤ 0 := by linarith
        simp [hn0, hx1]
      have hL : HasDerivWithinAt (fun x => if x ≤ 0 then c0 else if 1 ≤ x then c1 else f x)
          0 (Iic 1) 1 := by
        have hsub : (fun x => if x ≤ 0 then c0 else if 1 ≤ x then c1 else f x) =ᶠ[𝓝[≤] 1] f := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
            self_mem_nhdsWithin] with x hx0 hx1
          rcases eq_or_lt_of_le (Set.mem_Iic.mp hx1) with rfl | hxlt
          · simp [hf1]
          · have hn0 : ¬ x ≤ 0 := not_le.mpr (Set.mem_Ioi.mp hx0)
            have hn1 : ¬ 1 ≤ x := not_le.mpr hxlt
            simp [hn0, hn1]
        have hf1' : HasDerivWithinAt f 0 (Iic 1) 1 := by
          simpa only [hg1] using (hf 1).hasDerivWithinAt (s := Iic 1)
        exact hf1'.congr_of_eventuallyEq hsub (by simp [hf1])
      exact hasDerivAt_of_Iic_Ici hL hR
    · have hev : (fun x => if x ≤ 0 then c0 else if 1 ≤ x then c1 else f x) =ᶠ[𝓝 t]
          (fun _ => c1) := by
        filter_upwards [Ioi_mem_nhds ht1] with x hx
        have hx1 : 1 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
        have hn0 : ¬ x ≤ 0 := by linarith
        simp [hn0, hx1]
      rw [ite_eq_right (not_le.mpr ht0), ite_eq_left ht1.le]
      exact (hasDerivAt_const t c1).congr_of_eventuallyEq hev

private lemma continuous_piecewise_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    Continuous (fun x => if x ≤ 0 then (0 : ℝ) else if 1 ≤ x then 0 else f x) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds ht0] with x hx
    simp [le_of_lt (Set.mem_Iio.mp hx)]
  · refine continuousAt_of_Iic_Ici ?_ ?_
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr ?_ (by simp)
      intro x hx; simp [Set.mem_Iic.mp hx]
    · refine (hf.continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ (by simp [hf0])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
        self_mem_nhdsWithin] with x hx1 hx0
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hx0) with rfl | hxpos
      · simp [hf0]
      · simp [not_le.mpr hxpos, not_le.mpr (Set.mem_Iio.mp hx1)]
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · refine hf.continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds ht0 ht1] with x hx
      simp [not_le.mpr (Set.mem_Ioo.mp hx).1, not_le.mpr (Set.mem_Ioo.mp hx).2]
    · refine continuousAt_of_Iic_Ici ?_ ?_
      · refine (hf.continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ (by simp [hf1])
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
          self_mem_nhdsWithin] with x hx0 hx1
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hx1) with rfl | hxlt
        · simp [hf1]
        · simp [not_le.mpr (Set.mem_Ioi.mp hx0), not_le.mpr hxlt]
      · refine (continuousWithinAt_const (b := (0 : ℝ))).congr ?_ (by simp)
        intro x hx
        have hx1 : 1 ≤ x := Set.mem_Ici.mp hx
        simp [show ¬ x ≤ 0 by linarith, hx1]
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Ioi_mem_nhds ht1] with x hx
      have hx1 : 1 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
      simp [show ¬ x ≤ 0 by linarith, hx1]

private lemma contDiff_three_of_derivs {f f1 f2 f3 : ℝ → ℝ}
    (h1 : ∀ t, HasDerivAt f (f1 t) t)
    (h2 : ∀ t, HasDerivAt f1 (f2 t) t)
    (h3 : ∀ t, HasDerivAt f2 (f3 t) t)
    (hc : Continuous f3) :
    ContDiff ℝ (3 : ℕ) f := by
  have hd1 : deriv f = f1 := funext fun t => (h1 t).deriv
  have hd2 : deriv f1 = f2 := funext fun t => (h2 t).deriv
  have hd3 : deriv f2 = f3 := funext fun t => (h3 t).deriv
  have hcd2 : ContDiff ℝ (1 : ℕ) f2 := by
    rw [show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (h3 t).differentiableAt, by simp, ?_⟩
    rw [hd3, show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
    exact hc
  have hcd1 : ContDiff ℝ (2 : ℕ) f1 := by
    rw [show ((2 : ℕ) : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (h2 t).differentiableAt, by simp, ?_⟩
    rw [hd2]
    exact hcd2
  rw [show ((3 : ℕ) : WithTop ℕ∞) = (2 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (h1 t).differentiableAt, by simp, ?_⟩
  rw [hd1]
  exact hcd1

lemma hasDerivAt_step3 (t : ℝ) : HasDerivAt step3 (step3Deriv1 t) t :=
  hasDerivAt_piecewise_zero_const hasDerivAt_stepPoly stepPoly_zero stepPoly_one
    (by norm_num) (by norm_num) t

lemma hasDerivAt_step3Deriv1 (t : ℝ) : HasDerivAt step3Deriv1 (step3Deriv2 t) t := by
  have hf : ∀ x : ℝ, HasDerivAt (fun u : ℝ => 140 * u ^ 3 * (1 - u) ^ 3)
      (420 * x ^ 2 * (1 - x) ^ 2 * (1 - 2 * x)) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => 140 * u ^ 3) (140 * (3 * x ^ 2)) x :=
      (hasDerivAt_pow 3 x).const_mul 140
    have h2 : HasDerivAt (fun u : ℝ => (1 - u) ^ 3) (3 * (1 - x) ^ 2 * (-1)) x := by
      have hs : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
        rw [zero_sub] at h; exact h
      convert hs.pow 3 using 1
    have hm := h1.mul h2
    convert hm using 1
    ring
  exact hasDerivAt_piecewise_zero_const hf (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) t

lemma hasDerivAt_step3Deriv2 (t : ℝ) : HasDerivAt step3Deriv2 (step3Deriv3 t) t := by
  have hf : ∀ x : ℝ, HasDerivAt (fun u : ℝ => 420 * u ^ 2 * (1 - u) ^ 2 * (1 - 2 * u))
      (840 * x * (1 - x) * (1 - 5 * x + 5 * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => 420 * u ^ 2) (420 * (2 * x ^ 1)) x :=
      (hasDerivAt_pow 2 x).const_mul 420
    have h2 : HasDerivAt (fun u : ℝ => (1 - u) ^ 2) (2 * (1 - x) ^ 1 * (-1)) x := by
      have hs : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
        rw [zero_sub] at h; exact h
      convert hs.pow 2 using 1
    have h3 : HasDerivAt (fun u : ℝ => 1 - 2 * u) (-2) x := by
      have hm : HasDerivAt (fun u : ℝ => 2 * u) (2 * 1) x := (hasDerivAt_id' x).const_mul 2
      have h := (hasDerivAt_const x (1 : ℝ)).sub hm
      have hz : (0 : ℝ) - 2 * 1 = -2 := by norm_num
      rwa [hz] at h
    have hm := (h1.mul h2).mul h3
    convert hm using 1
    simp only [Pi.mul_apply]
    ring
  exact hasDerivAt_piecewise_zero_const hf (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) t

theorem contDiff_step3 : ContDiff ℝ (3 : ℕ) step3 :=
  contDiff_three_of_derivs hasDerivAt_step3 hasDerivAt_step3Deriv1 hasDerivAt_step3Deriv2
    (continuous_piecewise_zero (by fun_prop) (by norm_num) (by norm_num))

/-- Explicit `C^3` compactly supported bump function on `(a, b)`. -/
def bump3 (a b t : ℝ) : ℝ :=
  if a < t ∧ t < b then ((t - a) * (b - t)) ^ 4 else 0

lemma bump3_nonneg (a b t : ℝ) : 0 ≤ bump3 a b t := by
  unfold bump3
  split_ifs with h
  · have h1 : 0 ≤ t - a := by linarith [h.1]
    have h2 : 0 ≤ b - t := by linarith [h.2]
    positivity
  · exact le_rfl

lemma bump3_pos_iff {a b t : ℝ} : 0 < bump3 a b t ↔ a < t ∧ t < b := by
  unfold bump3
  split_ifs with h
  · constructor
    · intro _; exact h
    · intro _; have h1 : 0 < t - a := by linarith [h.1]
      have h2 : 0 < b - t := by linarith [h.2]
      positivity
  · constructor
    · intro h0; exact False.elim (lt_irrefl _ h0)
    · intro hh; exact False.elim (h hh)

lemma bump3_eq_zero_of_not_mem {a b t : ℝ} (ht : ¬ (a < t ∧ t < b)) : bump3 a b t = 0 := by
  simp [bump3, ht]

/-- `bump3 a b` is `C^3` on `ℝ` whenever `a < b`. -/
theorem contDiff_bump3 {a b : ℝ} (hab : a < b) : ContDiff ℝ (3 : ℕ) (bump3 a b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h01 : ContDiff ℝ (3 : ℕ) (bump3 0 1) := by
    have heq : bump3 0 1 = fun t => if t ≤ 0 then 0 else if 1 ≤ t then 0 else (t * (1 - t)) ^ 4 := by
      funext t
      unfold bump3
      by_cases h1 : t ≤ 0
      · rw [ite_eq_left h1, ite_eq_right (by intro h; linarith [h.1])]
      · push Not at h1
        by_cases h2 : 1 ≤ t
        · rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2, ite_eq_right (by intro h; linarith [h.2])]
        · push Not at h2
          rw [ite_eq_right (not_le.mpr h1), ite_eq_right (not_le.mpr h2), ite_eq_left ⟨h1, h2⟩]
          ring
    rw [heq]
    let d1 : ℝ → ℝ := fun t => if t ≤ 0 then 0 else if 1 ≤ t then 0 else
      4 * t ^ 3 * (1 - t) ^ 3 * (1 - 2 * t)
    let d2 : ℝ → ℝ := fun t => if t ≤ 0 then 0 else if 1 ≤ t then 0 else
      4 * t ^ 2 * (1 - t) ^ 2 * (3 - 14 * t + 14 * t ^ 2)
    let d3 : ℝ → ℝ := fun t => if t ≤ 0 then 0 else if 1 ≤ t then 0 else
      24 * t * (1 - t) * (1 - 9 * t + 21 * t ^ 2 - 14 * t ^ 3)
    have hd0 : ∀ t, HasDerivAt (fun x => if x ≤ 0 then (0 : ℝ) else if 1 ≤ x then 0 else (x * (1 - x)) ^ 4)
        (d1 t) t := by
      intro t
      have hf : ∀ x : ℝ, HasDerivAt (fun u : ℝ => (u * (1 - u)) ^ 4)
          (4 * x ^ 3 * (1 - x) ^ 3 * (1 - 2 * x)) x := by
        intro x
        have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
          have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
          rw [zero_sub] at h; exact h
        have hm : HasDerivAt (fun u : ℝ => u * (1 - u)) (1 - 2 * x) x := by
          have h := (hasDerivAt_id' x).mul hsub
          have heq1 : 1 * (1 - x) + x * (-1) = 1 - 2 * x := by ring
          rwa [heq1] at h
        have hp := hm.pow 4
        convert hp using 1
        push_cast
        ring
      exact hasDerivAt_piecewise_zero_const hf (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) t
    have hd1 : ∀ t, HasDerivAt d1 (d2 t) t := by
      intro t
      have hf : ∀ x : ℝ, HasDerivAt (fun u : ℝ => 4 * u ^ 3 * (1 - u) ^ 3 * (1 - 2 * u))
          (4 * x ^ 2 * (1 - x) ^ 2 * (3 - 14 * x + 14 * x ^ 2)) x := by
        intro x
        have h1 : HasDerivAt (fun u : ℝ => 4 * u ^ 3) (4 * (3 * x ^ 2)) x :=
          (hasDerivAt_pow 3 x).const_mul 4
        have h2 : HasDerivAt (fun u : ℝ => (1 - u) ^ 3) (3 * (1 - x) ^ 2 * (-1)) x := by
          have hs : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
            have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
            rw [zero_sub] at h; exact h
          convert hs.pow 3 using 1
        have h3 : HasDerivAt (fun u : ℝ => 1 - 2 * u) (-2) x := by
          have hm : HasDerivAt (fun u : ℝ => 2 * u) (2 * 1) x := (hasDerivAt_id' x).const_mul 2
          have h := (hasDerivAt_const x (1 : ℝ)).sub hm
          have hz : (0 : ℝ) - 2 * 1 = -2 := by norm_num
          rwa [hz] at h
        have hm := (h1.mul h2).mul h3
        convert hm using 1
        simp only [Pi.mul_apply]
        ring
      exact hasDerivAt_piecewise_zero_const hf (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) t
    have hd2 : ∀ t, HasDerivAt d2 (d3 t) t := by
      intro t
      have hf : ∀ x : ℝ, HasDerivAt (fun u : ℝ => 4 * u ^ 2 * (1 - u) ^ 2 * (3 - 14 * u + 14 * u ^ 2))
          (24 * x * (1 - x) * (1 - 9 * x + 21 * x ^ 2 - 14 * x ^ 3)) x := by
        intro x
        have h1 : HasDerivAt (fun u : ℝ => 4 * u ^ 2) (4 * (2 * x ^ 1)) x :=
          (hasDerivAt_pow 2 x).const_mul 4
        have h2 : HasDerivAt (fun u : ℝ => (1 - u) ^ 2) (2 * (1 - x) ^ 1 * (-1)) x := by
          have hs : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
            have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
            rw [zero_sub] at h; exact h
          convert hs.pow 2 using 1
        have h3 : HasDerivAt (fun u : ℝ => 3 - 14 * u + 14 * u ^ 2) (0 - 14 * 1 + 14 * (2 * x ^ 1)) x := by
          have ha : HasDerivAt (fun _ : ℝ => (3 : ℝ)) 0 x := hasDerivAt_const x 3
          have hb : HasDerivAt (fun u : ℝ => 14 * u) (14 * 1) x := (hasDerivAt_id' x).const_mul 14
          have hc : HasDerivAt (fun u : ℝ => 14 * u ^ 2) (14 * (2 * x ^ 1)) x :=
            (hasDerivAt_pow 2 x).const_mul 14
          exact (ha.sub hb).add hc
        have hm := (h1.mul h2).mul h3
        convert hm using 1
        simp only [Pi.mul_apply]
        ring
      exact hasDerivAt_piecewise_zero_const hf (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) t
    exact contDiff_three_of_derivs hd0 hd1 hd2
      (continuous_piecewise_zero (by fun_prop) (by norm_num) (by norm_num))
  have hscale : bump3 a b = fun t => (b - a) ^ 8 * bump3 0 1 ((t - a) / (b - a)) := by
    funext t
    unfold bump3
    have hiff : (a < t ∧ t < b) ↔ (0 < (t - a) / (b - a) ∧ (t - a) / (b - a) < 1) := by
      rw [div_pos_iff_of_pos_right hba, div_lt_one hba]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases h : a < t ∧ t < b
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      have hne : b - a ≠ 0 := hba.ne'
      field_simp [hne]
      ring
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h')), mul_zero]
  rw [hscale]
  have haff : ContDiff ℝ (3 : ℕ) (fun t : ℝ => (t - a) / (b - a)) :=
    (contDiff_id.sub contDiff_const).div_const (b - a)
  exact contDiff_const.mul (h01.comp haff)

/-- Smooth `C^3` cutoff `psiDelta`: `1` on `[δ, 2]`, `0` outside `(δ/2, 3)`, values in `[0, 1]`. -/
def psiDelta (δ t : ℝ) : ℝ :=
  step3 ((t - δ / 2) / (δ / 2)) * step3 (3 - t)

lemma psiDelta_nonneg (δ t : ℝ) : 0 ≤ psiDelta δ t :=
  mul_nonneg (step3_nonneg _) (step3_nonneg _)

lemma psiDelta_le_one (δ t : ℝ) : psiDelta δ t ≤ 1 := by
  unfold psiDelta
  have h1 := step3_le_one ((t - δ / 2) / (δ / 2))
  have h2 := step3_le_one (3 - t)
  have h0 := step3_nonneg (3 - t)
  nlinarith

lemma psiDelta_eq_one {δ t : ℝ} (_hδ : 0 < δ) (ht1 : δ ≤ t) (ht2 : t ≤ 2) :
    psiDelta δ t = 1 := by
  unfold psiDelta
  have ha : 1 ≤ (t - δ / 2) / (δ / 2) := by
    rw [one_le_div (by linarith)]
    linarith
  have hb : 1 ≤ 3 - t := by linarith
  rw [step3_eq_one ha, step3_eq_one hb, mul_one]

lemma psiDelta_eq_zero_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ δ / 2) :
    psiDelta δ t = 0 := by
  unfold psiDelta
  have ha : (t - δ / 2) / (δ / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [step3_eq_zero ha, zero_mul]

lemma psiDelta_eq_zero_of_ge {δ t : ℝ} (ht : 3 ≤ t) :
    psiDelta δ t = 0 := by
  unfold psiDelta
  have hb : 3 - t ≤ 0 := by linarith
  rw [step3_eq_zero hb, mul_zero]

theorem contDiff_psiDelta {δ : ℝ} : ContDiff ℝ (3 : ℕ) (psiDelta δ) := by
  unfold psiDelta
  have h1 : ContDiff ℝ (3 : ℕ) (fun t : ℝ => (t - δ / 2) / (δ / 2)) :=
    (contDiff_id.sub contDiff_const).div_const (δ / 2)
  have h2 : ContDiff ℝ (3 : ℕ) (fun t : ℝ => 3 - t) :=
    contDiff_const.sub contDiff_id
  exact (contDiff_step3.comp h1).mul (contDiff_step3.comp h2)

/-- Helper: `mellin` of a function supported in `(a, b) ⊆ (0, ∞)` equals the interval integral on `a..b`. -/
lemma mellin_eq_intervalIntegral {W : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hsupp : ∀ t, ¬ (a < t ∧ t < b) → W t = 0) (s : ℂ) :
    mellin (fun t : ℝ => (W t : ℂ)) s = ∫ t in a..b, (t : ℂ) ^ (s - 1) * (W t : ℂ) := by
  unfold mellin
  rw [intervalIntegral.integral_of_le hab.le]
  have hsub : Ioc a b ⊆ Ioi 0 := fun t ht => lt_trans ha ht.1
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ Ioc a b
  · rw [Set.indicator_of_mem (hsub ht), Set.indicator_of_mem ht, smul_eq_mul]
  · rw [Set.indicator_of_notMem ht]
    by_cases ht0 : t ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem ht0]
      have hWz : W t = 0 := hsupp t fun ⟨h1, h2⟩ => ht ⟨h1, h2.le⟩
      simp [hWz]
    · rw [Set.indicator_of_notMem ht0]

/-- Complex power derivative along positive reals. -/
private lemma hasDerivAt_ofReal_cpow {x : ℝ} (hx : 0 < x) (w : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ w) (w * (x : ℂ) ^ (w - 1)) x := by
  have hne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hlog : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((x : ℂ)⁻¹) x := by
    have h1 := (Real.hasDerivAt_log hx.ne').ofReal_comp
    simpa [Complex.ofReal_inv] using h1
  have hexp := (hlog.mul_const w).cexp
  have hev : (fun t : ℝ => (t : ℂ) ^ w) =ᶠ[𝓝 x]
      fun t : ℝ => Complex.exp ((Real.log t : ℂ) * w) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    rw [Complex.cpow_def_of_ne_zero htne, Complex.ofReal_log ht0.le]
  refine (hexp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [Complex.ofReal_log hx.le, ← Complex.cpow_def_of_ne_zero hne,
    Complex.cpow_sub _ _ hne, Complex.cpow_one]
  ring

set_option maxHeartbeats 600000 in
/-- Cubic decay of the Mellin transform of a `C^3` compactly supported function on `(a, b) ⊆ (0, ∞)`. -/
theorem norm_mellin_le_of_contDiff3 {W : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hW : ContDiff ℝ (3 : ℕ) W) (hsupp : ∀ t, ¬ (a < t ∧ t < b) → W t = 0) (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ,
      ‖mellin (fun t : ℝ => (W t : ℂ)) (⟨σ, τ⟩ : ℂ)‖ ≤ C / (1 + |τ|) ^ 3 := by
  have hW0 : Continuous W := hW.continuous
  have hW1_cd : ContDiff ℝ (2 : ℕ) (deriv W) := by
    have h := (contDiff_succ_iff_deriv (n := (2 : ℕ))).mp hW
    exact h.2.2
  have hW2_cd : ContDiff ℝ (1 : ℕ) (deriv (deriv W)) := by
    have h := (contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hW1_cd
    exact h.2.2
  have hW3_cont : Continuous (deriv (deriv (deriv W))) := by
    have h := (contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hW2_cd
    exact contDiff_zero.mp h.2.2
  have hW1_cont : Continuous (deriv W) := hW1_cd.continuous
  have hW2_cont : Continuous (deriv (deriv W)) := hW2_cd.continuous
  have hvan_left : ∀ f : ℝ → ℝ, Continuous f → (∀ t, t < a → f t = 0) → f a = 0 := by
    intro f hf h0
    have h1 : Filter.Tendsto f (𝓝[<] a) (𝓝 (f a)) := hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto f (𝓝[<] a) (𝓝 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (h0 t ht).symm)
    exact tendsto_nhds_unique h1 h2
  have hvan_right : ∀ f : ℝ → ℝ, Continuous f → (∀ t, b < t → f t = 0) → f b = 0 := by
    intro f hf h0
    have h1 : Filter.Tendsto f (𝓝[>] b) (𝓝 (f b)) := hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto f (𝓝[>] b) (𝓝 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (h0 t ht).symm)
    exact tendsto_nhds_unique h1 h2
  have hW_lt : ∀ t, t < a → W t = 0 := fun t ht => hsupp t (fun h => by linarith [h.1])
  have hW_gt : ∀ t, b < t → W t = 0 := fun t ht => hsupp t (fun h => by linarith [h.2])
  have hW1_lt : ∀ t, t < a → deriv W t = 0 := fun t ht => by
    have hev : W =ᶠ[𝓝 t] 0 := by filter_upwards [Iio_mem_nhds ht] with x hx; exact hW_lt x hx
    simpa using hev.deriv_eq
  have hW1_gt : ∀ t, b < t → deriv W t = 0 := fun t ht => by
    have hev : W =ᶠ[𝓝 t] 0 := by filter_upwards [Ioi_mem_nhds ht] with x hx; exact hW_gt x hx
    simpa using hev.deriv_eq
  have hW2_lt : ∀ t, t < a → deriv (deriv W) t = 0 := fun t ht => by
    have hev : deriv W =ᶠ[𝓝 t] 0 := by filter_upwards [Iio_mem_nhds ht] with x hx; exact hW1_lt x hx
    simpa using hev.deriv_eq
  have hW2_gt : ∀ t, b < t → deriv (deriv W) t = 0 := fun t ht => by
    have hev : deriv W =ᶠ[𝓝 t] 0 := by filter_upwards [Ioi_mem_nhds ht] with x hx; exact hW1_gt x hx
    simpa using hev.deriv_eq
  have hWa : W a = 0 := hvan_left W hW0 hW_lt
  have hWb : W b = 0 := hvan_right W hW0 hW_gt
  have hW1a : deriv W a = 0 := hvan_left (deriv W) hW1_cont hW1_lt
  have hW1b : deriv W b = 0 := hvan_right (deriv W) hW1_cont hW1_gt
  have hW2a : deriv (deriv W) a = 0 := hvan_left (deriv (deriv W)) hW2_cont hW2_lt
  have hW2b : deriv (deriv W) b = 0 := hvan_right (deriv (deriv W)) hW2_cont hW2_gt
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hW0.continuousOn
  obtain ⟨M3, hM3⟩ := isCompact_Icc.exists_bound_of_continuousOn hW3_cont.continuousOn
  let B0 : ℝ := max 1 (max M0 M3)
  have hB0 : 1 ≤ B0 := le_max_left _ _
  have hM0_le : ∀ t ∈ Icc a b, ‖W t‖ ≤ B0 := fun t ht =>
    (hM0 t ht).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hM3_le : ∀ t ∈ Icc a b, ‖deriv (deriv (deriv W)) t‖ ≤ B0 := fun t ht =>
    (hM3 t ht).trans ((le_max_right _ _).trans (le_max_right _ _))
  let Pmax : ℝ := max (a ^ (σ - 1)) (b ^ (σ - 1)) + max (a ^ (σ + 2)) (b ^ (σ + 2)) + 1
  have hPmax_pos : 0 < Pmax := by positivity
  let C : ℝ := 16 * (b - a) * B0 * Pmax * (1 + |σ| + 3) ^ 3
  refine ⟨C, by positivity, fun τ => ?_⟩
  set s : ℂ := ⟨σ, τ⟩
  rw [mellin_eq_intervalIntegral ha hab hsupp s]
  have hrpow_le : ∀ (r : ℝ) (t : ℝ), t ∈ Icc a b → t ^ r ≤ max (a ^ r) (b ^ r) := by
    intro r t ht
    by_cases hr : 0 ≤ r
    · exact (Real.rpow_le_rpow (le_trans ha.le ht.1) ht.2 hr).trans (le_max_right _ _)
    · push Not at hr
      exact (Real.rpow_le_rpow_of_nonpos ha ht.1 hr.le).trans (le_max_left _ _)
  by_cases hτ1 : |τ| ≤ 1
  · have hbound : ∀ t ∈ uIoc a b, ‖(t : ℂ) ^ (s - 1) * (W t : ℂ)‖ ≤ Pmax * B0 := by
      intro t ht
      rw [uIoc_of_le hab.le] at ht
      have ht_pos : 0 < t := lt_trans ha ht.1
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.norm_real]
      have hre : (s - 1).re = σ - 1 := rfl
      rw [hre]
      have h1 : t ^ (σ - 1) ≤ Pmax :=
        (hrpow_le (σ - 1) t ⟨ht.1.le, ht.2⟩).trans (by
          dsimp [Pmax]
          linarith [le_max_left (a ^ (σ + 2)) (b ^ (σ + 2)), Real.rpow_nonneg ha.le (σ + 2)])
      exact mul_le_mul h1 (hM0_le t ⟨ht.1.le, ht.2⟩) (norm_nonneg _) hPmax_pos.le
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [abs_of_nonneg (sub_nonneg.mpr hab.le)] at hint
    have hden : (1 + |τ|) ^ 3 ≤ 8 := by
      calc (1 + |τ|) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ = 8 := by norm_num
    have h1σ : (1 : ℝ) ≤ (1 + |σ| + 3) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg σ])
    rw [le_div_iff₀ (by positivity)]
    calc ‖∫ t in a..b, (t : ℂ) ^ (s - 1) * (W t : ℂ)‖ * (1 + |τ|) ^ 3
        ≤ (Pmax * B0 * (b - a)) * 8 := mul_le_mul hint hden (by positivity) (by positivity)
      _ = 8 * (b - a) * B0 * Pmax * 1 := by ring
      _ ≤ 16 * (b - a) * B0 * Pmax * (1 + |σ| + 3) ^ 3 := by
          have hba0 : 0 ≤ (b - a) * B0 * Pmax := by positivity
          nlinarith
  · push Not at hτ1
    have hτpos : 0 < |τ| := lt_trans zero_lt_one hτ1
    have hτne : τ ≠ 0 := abs_pos.mp hτpos
    have hs0 : s ≠ 0 := fun h => hτne (by simpa [s] using congrArg Complex.im h)
    have hs1 : s + 1 ≠ 0 := fun h => hτne (by simpa [s] using congrArg Complex.im h)
    have hs2 : s + 2 ≠ 0 := fun h => hτne (by simpa [s] using congrArg Complex.im h)
    have hibp : ∀ (w : ℂ) (f f' : ℝ → ℝ), w ≠ 0 →
        (∀ t ∈ uIcc a b, HasDerivAt f (f' t) t) → ContinuousOn f' (uIcc a b) →
        f a = 0 → f b = 0 →
        (∫ t in a..b, (t : ℂ) ^ (w - 1) * (f t : ℂ)) =
          -(1 / w) * ∫ t in a..b, (t : ℂ) ^ w * (f' t : ℂ) := by
      intro w f f' hw hf hf' hfa hfb
      have hu : ∀ t ∈ uIcc a b, HasDerivAt (fun x : ℝ => (x : ℂ) ^ w / w) ((t : ℂ) ^ (w - 1)) t := by
        intro t ht
        rw [uIcc_of_le hab.le] at ht
        have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
        have hdiv := (hasDerivAt_ofReal_cpow ht0 w).div_const w
        convert hdiv using 1
        field_simp [hw]
      have hv : ∀ t ∈ uIcc a b, HasDerivAt (fun x : ℝ => (f x : ℂ)) (f' t : ℂ) t :=
        fun t ht => (hf t ht).ofReal_comp
      have hcont_u' : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (w - 1)) (uIcc a b) := by
        intro t ht
        rw [uIcc_of_le hab.le] at ht
        have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
        exact (hasDerivAt_ofReal_cpow ht0 (w - 1)).continuousAt.continuousWithinAt
      have hcont_v' : ContinuousOn (fun t : ℝ => (f' t : ℂ)) (uIcc a b) :=
        Complex.continuous_ofReal.comp_continuousOn hf'
      have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun x : ℝ => (x : ℂ) ^ w / w) (v := fun x : ℝ => (f x : ℂ))
        (u' := fun t : ℝ => (t : ℂ) ^ (w - 1)) (v' := fun t : ℝ => (f' t : ℂ))
        hu hv hcont_u'.intervalIntegrable hcont_v'.intervalIntegrable
      simp only [hfa, hfb, Complex.ofReal_zero, mul_zero, sub_zero, zero_sub] at hparts
      have h1 : (∫ t in a..b, (t : ℂ) ^ (w - 1) * (f t : ℂ)) =
          -(∫ t in a..b, ((t : ℂ) ^ w / w) * (f' t : ℂ)) := by
        rw [hparts, neg_neg]
      rw [h1]
      have h2 : (fun t : ℝ => ((t : ℂ) ^ w / w) * (f' t : ℂ)) =
          fun t : ℝ => (1 / w) * ((t : ℂ) ^ w * (f' t : ℂ)) := by
        funext t; ring
      rw [h2, intervalIntegral.integral_const_mul]
      ring
    have hstep1 := hibp s W (deriv W) hs0
      (fun t _ => (hW.differentiable (by norm_num) t).hasDerivAt) hW1_cont.continuousOn hWa hWb
    have hstep2 := hibp (s + 1) (deriv W) (deriv (deriv W)) hs1
      (fun t _ => (hW1_cd.differentiable (by norm_num) t).hasDerivAt) hW2_cont.continuousOn hW1a hW1b
    have hstep3 := hibp (s + 2) (deriv (deriv W)) (deriv (deriv (deriv W))) hs2
      (fun t _ => (hW2_cd.differentiable (by norm_num) t).hasDerivAt) hW3_cont.continuousOn hW2a hW2b
    rw [show s + 1 - 1 = s by ring] at hstep2
    rw [show s + 2 - 1 = s + 1 by ring] at hstep3
    have hcomb : (∫ t in a..b, (t : ℂ) ^ (s - 1) * (W t : ℂ)) =
        -(1 / s) * (-(1 / (s + 1)) * (-(1 / (s + 2)) *
          ∫ t in a..b, (t : ℂ) ^ (s + 2) * ((deriv (deriv (deriv W)) t : ℝ) : ℂ))) := by
      rw [hstep1, hstep2, hstep3]
    rw [hcomb]
    have hbound3 : ∀ t ∈ uIoc a b,
        ‖(t : ℂ) ^ (s + 2) * ((deriv (deriv (deriv W)) t : ℝ) : ℂ)‖ ≤ Pmax * B0 := by
      intro t ht
      rw [uIoc_of_le hab.le] at ht
      have ht_pos : 0 < t := lt_trans ha ht.1
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.norm_real]
      have hre : (s + 2).re = σ + 2 := by simp [s]
      rw [hre]
      have h1 : t ^ (σ + 2) ≤ Pmax :=
        (hrpow_le (σ + 2) t ⟨ht.1.le, ht.2⟩).trans (by
          dsimp [Pmax]
          linarith [le_max_left (a ^ (σ - 1)) (b ^ (σ - 1)), Real.rpow_nonneg ha.le (σ - 1)])
      exact mul_le_mul h1 (hM3_le t ⟨ht.1.le, ht.2⟩) (norm_nonneg _) hPmax_pos.le
    have hint3 := intervalIntegral.norm_integral_le_of_norm_le_const hbound3
    rw [abs_of_nonneg (sub_nonneg.mpr hab.le)] at hint3
    have hτ_le_s : |τ| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
    have hτ_le_s1 : |τ| ≤ ‖s + 1‖ := by simpa [s] using Complex.abs_im_le_norm (s + 1)
    have hτ_le_s2 : |τ| ≤ ‖s + 2‖ := by simpa [s] using Complex.abs_im_le_norm (s + 2)
    have hinv0 : ‖-(1 / s)‖ ≤ 2 / (1 + |τ|) := by
      rw [norm_neg, norm_div, norm_one]
      calc 1 / ‖s‖ ≤ 1 / |τ| := one_div_le_one_div_of_le hτpos hτ_le_s
        _ ≤ 2 / (1 + |τ|) := by rw [div_le_div_iff₀ hτpos (by positivity)]; linarith
    have hinv1 : ‖-(1 / (s + 1))‖ ≤ 2 / (1 + |τ|) := by
      rw [norm_neg, norm_div, norm_one]
      calc 1 / ‖s + 1‖ ≤ 1 / |τ| := one_div_le_one_div_of_le hτpos hτ_le_s1
        _ ≤ 2 / (1 + |τ|) := by rw [div_le_div_iff₀ hτpos (by positivity)]; linarith
    have hinv2 : ‖-(1 / (s + 2))‖ ≤ 2 / (1 + |τ|) := by
      rw [norm_neg, norm_div, norm_one]
      calc 1 / ‖s + 2‖ ≤ 1 / |τ| := one_div_le_one_div_of_le hτpos hτ_le_s2
        _ ≤ 2 / (1 + |τ|) := by rw [div_le_div_iff₀ hτpos (by positivity)]; linarith
    have h1σ : (1 : ℝ) ≤ (1 + |σ| + 3) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg σ])
    calc ‖-(1 / s) * (-(1 / (s + 1)) * (-(1 / (s + 2)) *
            ∫ t in a..b, (t : ℂ) ^ (s + 2) * ((deriv (deriv (deriv W)) t : ℝ) : ℂ)))‖
        = ‖-(1 / s)‖ * (‖-(1 / (s + 1))‖ * (‖-(1 / (s + 2))‖ *
            ‖∫ t in a..b, (t : ℂ) ^ (s + 2) * ((deriv (deriv (deriv W)) t : ℝ) : ℂ)‖)) := by
          simp only [norm_mul]
      _ ≤ (2 / (1 + |τ|)) * ((2 / (1 + |τ|)) * ((2 / (1 + |τ|)) * (Pmax * B0 * (b - a)))) := by
          have hm3 := mul_le_mul hinv2 hint3 (norm_nonneg _) (by positivity)
          have hm2 := mul_le_mul hinv1 hm3 (by positivity) (by positivity)
          exact mul_le_mul hinv0 hm2 (by positivity) (by positivity)
      _ = (8 * (b - a) * B0 * Pmax) / (1 + |τ|) ^ 3 := by
          have hpos : (1 + |τ|) ≠ 0 := by positivity
          field_simp [hpos]
          ring
      _ ≤ C / (1 + |τ|) ^ 3 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          dsimp [C]
          have hba0 : 0 ≤ (b - a) * B0 * Pmax := by positivity
          nlinarith

/-- Mellin transform convergence for compactly supported `C^3` weights on `(a, b) ⊆ (0, ∞)`. -/
lemma mellinConvergent_of_contDiff3 {W : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hW : ContDiff ℝ (3 : ℕ) W) (hsupp : ∀ t, ¬ (a < t ∧ t < b) → W t = 0) (σ : ℝ) :
    MellinConvergent (fun t : ℝ => (W t : ℂ)) (σ : ℂ) := by
  unfold MellinConvergent
  have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ ((σ : ℂ) - 1) • (W t : ℂ)) (Icc a b) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    exact ((hasDerivAt_ofReal_cpow ht0 ((σ : ℂ) - 1)).continuousAt.smul
      (Complex.continuous_ofReal.continuousAt.comp hW.continuous.continuousAt)).continuousWithinAt
  have hint_Ioc : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((σ : ℂ) - 1) • (W t : ℂ)) (Ioc a b) volume :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsub : Ioc a b ⊆ Ioi 0 := fun t ht => lt_trans ha ht.1
  rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioi]
  rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioc] at hint_Ioc
  refine hint_Ioc.congr (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ Ioc a b
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hsub ht)]
  · rw [Set.indicator_of_notMem ht]
    by_cases ht0 : t ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem ht0]
      have hWz : W t = 0 := hsupp t fun ⟨h1, h2⟩ => ht ⟨h1, h2.le⟩
      simp [hWz]
    · rw [Set.indicator_of_notMem ht0]

/-- Vertical line integrability of the Mellin transform of compactly supported `C^3` weights. -/
lemma verticalIntegrable_mellin_of_contDiff3 {W : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hW : ContDiff ℝ (3 : ℕ) W) (hsupp : ∀ t, ¬ (a < t ∧ t < b) → W t = 0) (σ : ℝ) :
    VerticalIntegrable (mellin (fun t : ℝ => (W t : ℂ))) σ := by
  obtain ⟨C, hC, hdec⟩ := norm_mellin_le_of_contDiff3 ha hab hW hsupp σ
  unfold VerticalIntegrable
  have hmeas : AEStronglyMeasurable (fun τ : ℝ => mellin (fun t : ℝ => (W t : ℂ)) (σ + τ * I)) volume := by
    have hdom : ∀ τ : ℝ, mellin (fun t : ℝ => (W t : ℂ)) (σ + τ * I) =
        ∫ t in Ioc a b, (t : ℂ) ^ (σ + τ * I - 1) * (W t : ℂ) := by
      intro τ
      rw [mellin_eq_intervalIntegral ha hab hsupp, intervalIntegral.integral_of_le hab.le]
    have hcont : Continuous (fun τ : ℝ => mellin (fun t : ℝ => (W t : ℂ)) (σ + τ * I)) := by
      simp_rw [hdom]
      obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hW.continuous.continuousOn
      let B0 : ℝ := max 1 M0 * max (a ^ (σ - 1)) (b ^ (σ - 1))
      refine MeasureTheory.continuous_of_dominated
        (bound := fun _ : ℝ => B0) ?_ ?_ (integrableOn_const (by simp)) ?_
      · intro τ
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        intro t ht
        have ht0 : 0 < t := lt_trans ha ht.1
        exact ((hasDerivAt_ofReal_cpow ht0 (σ + τ * I - 1)).continuousAt.mul
          (Complex.continuous_ofReal.continuousAt.comp hW.continuous.continuousAt)).continuousWithinAt
      · intro τ
        refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
        have ht0 : 0 < t := lt_trans ha ht.1
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real]
        have hre : (σ + τ * I - 1).re = σ - 1 := by simp
        rw [hre]
        have h1 : t ^ (σ - 1) ≤ max (a ^ (σ - 1)) (b ^ (σ - 1)) := by
          by_cases hr : 0 ≤ σ - 1
          · exact (Real.rpow_le_rpow ht0.le ht.2 hr).trans (le_max_right _ _)
          · push Not at hr
            exact (Real.rpow_le_rpow_of_nonpos ha ht.1.le hr.le).trans (le_max_left _ _)
        have h2 : ‖W t‖ ≤ max 1 M0 := (hM0 t ⟨ht.1.le, ht.2⟩).trans (le_max_right _ _)
        calc t ^ (σ - 1) * ‖W t‖ = ‖W t‖ * t ^ (σ - 1) := mul_comm _ _
          _ ≤ max 1 M0 * max (a ^ (σ - 1)) (b ^ (σ - 1)) :=
              mul_le_mul h2 h1 (Real.rpow_nonneg ht0.le _) (by positivity)
      · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
        have ht0 : 0 < t := lt_trans ha ht.1
        have hne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
        have hfn : (fun τ : ℝ => (t : ℂ) ^ (σ + τ * I - 1) * (W t : ℂ)) =
            fun τ : ℝ => Complex.exp (Complex.log (t : ℂ) * (σ + τ * I - 1)) * (W t : ℂ) := by
          funext τ; rw [Complex.cpow_def_of_ne_zero hne]
        rw [hfn]
        fun_prop
    exact hcont.aestronglyMeasurable
  have hdom_int : Integrable (fun τ : ℝ => C / (1 + |τ|) ^ 3) volume := by
    have hsq : Integrable (fun τ : ℝ => C * (1 + τ ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul C
    have hcm : Continuous (fun τ : ℝ => C / (1 + |τ|) ^ 3) :=
      continuous_const.div ((continuous_const.add continuous_abs).pow 3)
        (fun τ => ne_of_gt (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg τ)) 3))
    refine hsq.mono' hcm.aestronglyMeasurable (ae_of_all _ fun τ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply inv_anti₀ (by positivity)
    have h0 : 0 ≤ |τ| := abs_nonneg τ
    have h1 : 1 + τ ^ 2 ≤ (1 + |τ|) ^ 2 := by nlinarith [sq_abs τ]
    have h2 : (1 + |τ|) ^ 2 ≤ (1 + |τ|) ^ 3 := by nlinarith
    linarith
  refine hdom_int.mono' hmeas (ae_of_all _ fun τ => ?_)
  have heq : (σ : ℂ) + (τ : ℂ) * I = (⟨σ, τ⟩ : ℂ) := by apply Complex.ext <;> simp
  rw [heq]
  exact hdec τ

/-- Mellin inversion for a compactly supported `C^3` function `W` on `(a, b)` with `0 < a < b`. -/
theorem mellin_inversion_of_contDiff3 {W : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hW : ContDiff ℝ (3 : ℕ) W) (hsupp : ∀ t, ¬ (a < t ∧ t < b) → W t = 0)
    (σ : ℝ) {x : ℝ} (hx : 0 < x) :
    (1 / (2 * Real.pi) : ℂ) *
      ∫ τ : ℝ, mellin (fun t : ℝ => (W t : ℂ)) (⟨σ, τ⟩ : ℂ) * (x : ℂ) ^ (-(⟨σ, τ⟩ : ℂ)) =
      (W x : ℂ) := by
  have hconv := mellinConvergent_of_contDiff3 ha hW hsupp σ
  have hvi := verticalIntegrable_mellin_of_contDiff3 ha hab hW hsupp σ
  have hdiff : ContinuousAt (fun t : ℝ => (W t : ℂ)) x :=
    Complex.continuous_ofReal.continuousAt.comp hW.continuous.continuousAt
  have hinv := mellinInv_mellin_eq σ (f := fun t : ℝ => (W t : ℂ)) (x := x) hx hconv hvi hdiff
  rw [← hinv, mellinInv, Complex.real_smul]
  simp only [smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun τ => ?_)
  dsimp only
  have heq : (σ : ℂ) + (τ : ℂ) * I = (⟨σ, τ⟩ : ℂ) := by apply Complex.ext <;> simp
  rw [heq, mul_comm]

end

end GoldbachCircleToolkit.SmoothCompactMellin
