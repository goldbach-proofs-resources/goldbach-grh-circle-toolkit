/- Copyright (c) 2026 The Goldbach Circle Toolkit contributors. Apache-2.0 license. -/
import Mathlib
import GoldbachCircleToolkit.AnalyticDiskDivisorLogDerivKit
import GoldbachCircleToolkit.AnalyticLogOnBallKit

/-!
# Zero-free logarithmic-derivative bounds on an inner disk

Let `g` be analytic on `Metric.ball (0 : ℂ) R` and nowhere zero on the smaller closed disk
`Metric.closedBall (0 : ℂ) r`, with `0 < r < R`.  Then `g` has a holomorphic logarithm on the
interior disk `Metric.ball (0 : ℂ) r` that reproduces `g` on the closed disk
(`exists_log_on_closedBall`).

The proof is a compactness argument around the zero set of `g`.  The set
`Metric.ball (0 : ℂ) R ∩ g ⁻¹' {0}ᶜ` is open because `g` is continuous on the ball, and it
contains the compact disk `Metric.closedBall (0 : ℂ) r`.  Hence some thickening of that disk
stays inside the set (`IsCompact.exists_thickening_subset_open`).  A disk of radius

  `R₂ = min (r + δ / 2) ((r + R) / 2)`

is contained in that thickening: points of norm at most `r` are already in the closed disk,
and a point `z` with `r < ‖z‖` is within distance `‖z‖ - r < δ / 2` of its radial projection
`(r / ‖z‖) • z`.  On the disk of radius `R₂` the function `g` is analytic and nowhere zero, so
`exists_analyticLog_on_ball` supplies the logarithm, and `R₂ < R` keeps the analyticity
hypothesis available.

Feeding that logarithm to `logDeriv_exp_disk_bound` with the radii `83/100 < 22/25` gives the
quantitative statement `norm_logDeriv_le_of_zeroFree`: for `‖z‖ ≤ 83/100`,

  `‖logDeriv g z‖ ≤ 2736 * Real.log (M / ‖g 0‖)`

whenever `‖g‖ ≤ M` on the closed disk of radius `22/25` and `0 < M`.

The conclusion keeps the quotient `M / ‖g 0‖` rather than `M` alone.  That quotient is what the
disk bound naturally produces, and it is the quantity that the downstream zero-free assembly
controls: there `‖g 0‖` is the reciprocal of a product of zero moduli, so it is at least `1`, and
`norm_logDeriv_le_of_zeroFree_of_norm_ge_one` weakens the statement to `2736 * M`.  When the
growth of `M` is itself exponential, `norm_logDeriv_le_of_zeroFree_log_bound` turns a bound
`M / ‖g 0‖ ≤ B ^ 29` into the numerical form `79344 * Real.log B`.

## Main declarations

* `exists_log_on_closedBall`: a holomorphic logarithm on an inner disk, from non-vanishing on
  the closed disk.
* `norm_logDeriv_le_of_zeroFree`: the disk bound with the quotient `M / ‖g 0‖` and factor `2736`.
* `norm_logDeriv_le_of_zeroFree_of_norm_ge_one`: the same with `2736 * M` when `1 ≤ ‖g 0‖`.
* `norm_logDeriv_le_of_zeroFree_log_bound`: the numerical form `79344 * Real.log B`.

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib plus two repository modules.
-/

noncomputable section

namespace GoldbachCircleToolkit.ZeroFreeLogDerivBound

variable {g : ℂ → ℂ}

/-- **A Holomorphic Logarithm on an Inner Disk**: if `g` is analytic on the disk of radius `R`
and nowhere zero on the closed disk of radius `r < R`, then `g` has a logarithm `L` on the inner
disk: `L` is `DiffContOnCl` there and `Complex.exp (L z) = g z` on the closed disk of radius
`r`. -/
theorem exists_log_on_closedBall {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0:ℂ) R))
    (hne : ∀ z ∈ Metric.closedBall (0:ℂ) r, g z ≠ 0) :
    ∃ L : ℂ → ℂ, DiffContOnCl ℂ L (Metric.ball (0:ℂ) r) ∧
      ∀ z ∈ Metric.closedBall (0:ℂ) r, Complex.exp (L z) = g z := by
  have hKsub : Metric.closedBall (0:ℂ) r ⊆ Metric.ball (0:ℂ) R ∩ g ⁻¹' {0}ᶜ := by
    intro z hz
    exact ⟨Metric.closedBall_subset_ball hrR hz, by simpa using hne z hz⟩
  have hopen : IsOpen (Metric.ball (0:ℂ) R ∩ g ⁻¹' {0}ᶜ) :=
    hg.continuousOn.isOpen_inter_preimage Metric.isOpen_ball
      (isOpen_compl_singleton (x := (0:ℂ)))
  obtain ⟨δ, hδpos, hδsub⟩ :=
    (isCompact_closedBall (0:ℂ) r).exists_thickening_subset_open hopen hKsub
  set R₂ : ℝ := min (r + δ / 2) ((r + R) / 2) with hR₂def
  have hrR₂ : r < R₂ := lt_min (by linarith) (by linarith)
  have hR₂pos : 0 < R₂ := lt_trans hr hrR₂
  have hR₂lt : R₂ < R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hR₂le : R₂ ≤ r + δ / 2 := min_le_left _ _
  have hthicken : Metric.ball (0:ℂ) (r + δ / 2) ⊆
      Metric.thickening δ (Metric.closedBall (0:ℂ) r) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_thickening_iff]
    by_cases hzr : ‖z‖ ≤ r
    · exact ⟨z, Metric.mem_closedBall.mpr (by simpa using hzr), by simpa using hδpos⟩
    · push Not at hzr
      have hzpos : 0 < ‖z‖ := lt_trans hr hzr
      have hcoef : 0 ≤ 1 - r / ‖z‖ := by
        have hle : r / ‖z‖ ≤ 1 := (div_le_one hzpos).mpr hzr.le
        linarith
      refine ⟨(r / ‖z‖) • z, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr hzpos), div_mul_cancel₀ r (ne_of_gt hzpos)]
      · rw [dist_eq_norm,
          show z - (r / ‖z‖) • z = (1 - r / ‖z‖) • z by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef, sub_mul, one_mul,
          div_mul_cancel₀ r (ne_of_gt hzpos)]
        linarith
  have hball : Metric.ball (0:ℂ) R₂ ⊆ Metric.ball (0:ℂ) R ∩ g ⁻¹' {0}ᶜ :=
    ((Metric.ball_subset_ball hR₂le).trans hthicken).trans hδsub
  have hg₂ : AnalyticOnNhd ℂ g (Metric.ball (0:ℂ) R₂) :=
    hg.mono (Metric.ball_subset_ball hR₂lt.le)
  have hne₂ : ∀ z ∈ Metric.ball (0:ℂ) R₂, g z ≠ 0 := fun z hz => by
    simpa using (hball hz).2
  obtain ⟨L, hLan, hexp⟩ :=
    GoldbachCircleToolkit.AnalyticLogOnBall.exists_analyticLog_on_ball
      (f := g) (c := (0:ℂ)) (R := R₂) hR₂pos hg₂ hne₂
  refine ⟨L, ⟨?_, ?_⟩, fun z hz => hexp z (Metric.closedBall_subset_ball hrR₂ hz)⟩
  · exact hLan.differentiableOn.mono (Metric.ball_subset_ball hrR₂.le)
  · rw [closure_ball (0:ℂ) (ne_of_gt hr)]
    exact hLan.continuousOn.mono (Metric.closedBall_subset_ball hrR₂)

/-- **Zero-Free Log-Derivative Bound with the Central Quotient**: if `g` is analytic on the unit
disk, nowhere zero and bounded by `M` on the closed disk of radius `22/25`, then for
`‖z‖ ≤ 83/100` the logarithmic derivative is at most `2736 * Real.log (M / ‖g 0‖)`. -/
theorem norm_logDeriv_le_of_zeroFree {M : ℝ} (hM : 0 < M)
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0:ℂ) 1))
    (hne : ∀ z ∈ Metric.closedBall (0:ℂ) (22/25), g z ≠ 0)
    (hbound : ∀ z ∈ Metric.closedBall (0:ℂ) (22/25), ‖g z‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ 83/100) :
    ‖logDeriv g z‖ ≤ 2736 * Real.log (M / ‖g (0:ℂ)‖) := by
  obtain ⟨L, hL, hexp⟩ :=
    exists_log_on_closedBall (g := g) (r := 22/25) (R := 1) (by norm_num) (by norm_num) hg hne
  have hz' : z ∈ Metric.closedBall (0:ℂ) (83/100) :=
    Metric.mem_closedBall.mpr (by simpa using hz)
  have h :=
    GoldbachCircleToolkit.AnalyticDiskDivisor.logDeriv_exp_disk_bound
      (g := g) (L := L) (c := (0:ℂ)) (r := 83/100) (R := 22/25) (M := M)
      (by norm_num) (by norm_num) hM hL hexp hbound z hz'
  have hcoef : 4 * (22/25 + 83/100) / (22/25 - 83/100) ^ 2 = (2736 : ℝ) := by norm_num
  rwa [hcoef] at h

/-- **Zero-Free Log-Derivative Bound in Terms of `M`**: the version of
`norm_logDeriv_le_of_zeroFree` for a function normalized so that `1 ≤ ‖g 0‖`, where the quotient
`M / ‖g 0‖` is at most `M` and the bound reads `2736 * M`. -/
theorem norm_logDeriv_le_of_zeroFree_of_norm_ge_one {M : ℝ} (hM : 0 < M)
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0:ℂ) 1))
    (hne : ∀ z ∈ Metric.closedBall (0:ℂ) (22/25), g z ≠ 0)
    (hbound : ∀ z ∈ Metric.closedBall (0:ℂ) (22/25), ‖g z‖ ≤ M)
    (h0 : 1 ≤ ‖g (0:ℂ)‖)
    {z : ℂ} (hz : ‖z‖ ≤ 83/100) :
    ‖logDeriv g z‖ ≤ 2736 * M := by
  have h := norm_logDeriv_le_of_zeroFree hM hg hne hbound hz
  have hg0 : 0 < ‖g (0:ℂ)‖ := lt_of_lt_of_le zero_lt_one h0
  have hratio : M / ‖g (0:ℂ)‖ ≤ M := by
    calc M / ‖g (0:ℂ)‖ ≤ M / 1 := by gcongr
      _ = M := by simp
  have hlog : Real.log (M / ‖g (0:ℂ)‖) ≤ M :=
    (Real.log_le_self (le_of_lt (div_pos hM hg0))).trans hratio
  calc ‖logDeriv g z‖ ≤ 2736 * Real.log (M / ‖g (0:ℂ)‖) := h
    _ ≤ 2736 * M := by nlinarith [hlog]

/-- **Zero-Free Log-Derivative Bound with Exponential Growth**: if in addition the normalized
supremum `M / ‖g 0‖` is at most `B ^ 29`, the bound takes the numerical form
`79344 * Real.log B`, since `2736 * 29 = 79344`. -/
theorem norm_logDeriv_le_of_zeroFree_log_bound {M B : ℝ} (hM : 0 < M)
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0:ℂ) 1))
    (hne : ∀ z ∈ Metric.closedBall (0:ℂ) (22/25), g z ≠ 0)
    (hbound : ∀ z ∈ Metric.closedBall (0:ℂ) (22/25), ‖g z‖ ≤ M)
    (hMB : M / ‖g (0:ℂ)‖ ≤ B ^ 29)
    {z : ℂ} (hz : ‖z‖ ≤ 83/100) :
    ‖logDeriv g z‖ ≤ 79344 * Real.log B := by
  have hg0 : 0 < ‖g (0:ℂ)‖ :=
    norm_pos_iff.mpr (hne 0 (Metric.mem_closedBall_self (by norm_num)))
  have hratio : 0 < M / ‖g (0:ℂ)‖ := div_pos hM hg0
  have hlog : Real.log (M / ‖g (0:ℂ)‖) ≤ 29 * Real.log B := by
    have h := Real.log_le_log hratio hMB
    rwa [Real.log_pow] at h
  have h := norm_logDeriv_le_of_zeroFree hM hg hne hbound hz
  calc ‖logDeriv g z‖ ≤ 2736 * Real.log (M / ‖g (0:ℂ)‖) := h
    _ ≤ 2736 * (29 * Real.log B) := by nlinarith [hlog]
    _ = 79344 * Real.log B := by ring

end GoldbachCircleToolkit.ZeroFreeLogDerivBound
