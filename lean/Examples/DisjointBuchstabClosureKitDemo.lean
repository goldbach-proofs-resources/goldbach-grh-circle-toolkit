/-
Copyright (c) 2026 zhaojianqing93. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.DisjointBuchstabClosureKit

open GoldbachCircleToolkit.DisjointBuchstabClosure

namespace GoldbachCircleToolkitExamples

/-- Disjointness of `minFac` layers on rough composites. -/
theorem disjointBuchstabDemo_layerDisjoint (N z₀ p₁ p₂ : ℕ) (hne : p₁ ≠ p₂) :
    Disjoint (disjointLayer N z₀ p₁) (disjointLayer N z₀ p₂) :=
  disjointLayer_disjoint N z₀ p₁ p₂ hne

/-- `L²` energy bound for bounded weights supported on disjoint Buchstab layers. -/
theorem disjointBuchstabDemo_energy (N z₀ : ℕ) (hz : 1 ≤ z₀)
    (U : Finset ℕ) (w : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hsupp : ∀ n ∈ U, n ∉ (primeCutoffSet N z₀).biUnion (disjointLayer N z₀) → w n = 0)
    (hbd : ∀ n ∈ (primeCutoffSet N z₀).biUnion (disjointLayer N z₀), |w n| ≤ B) :
    ∑ n ∈ U, (w n) ^ 2 ≤
      B ^ 2 * ∑ p ∈ primeCutoffSet N z₀, ((disjointLayer N z₀ p).card : ℝ) :=
  disjoint_buchstab_energy_le N z₀ hz U w B hB hsupp hbd

/-- Generic density-ratio support criterion from major/minor `M₂₄` bounds. -/
theorem disjointBuchstabDemo_densityRatio
    {α Ω : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {M_arc m_arc : Set α} (hm_meas : MeasurableSet m_arc)
    (sSq gSq : α → ℝ) (U : Finset Ω) (r : Ω → ℝ)
    (N L C₁ C_M E₂ M₂₄ κ : ℝ)
    (hN : 0 < N) (hL : 0 < L) (hC₁ : 0 < C₁)
    (hE₂ : 0 ≤ E₂) (hM₂₄ : 0 ≤ M₂₄) (hκ : 0 < κ)
    (hr_nonneg : ∀ m ∈ U, 0 ≤ r m)
    (hfirst : C₁ * N * L ≤ ∑ m ∈ U, r m)
    (hparseval :
      ∑ m ∈ U, (r m) ^ 2 ≤
        (∫ x in M_arc, sSq x * gSq x ∂μ) + (∫ x in m_arc, sSq x * gSq x ∂μ))
    (hmajor : ∫ x in M_arc, sSq x * gSq x ∂μ ≤ C_M * N * L ^ 2)
    (hm_sSq : ∀ x ∈ m_arc, 0 ≤ sSq x)
    (hm_gSq : ∀ x ∈ m_arc, 0 ≤ gSq x)
    (hi1 : MeasureTheory.IntegrableOn sSq m_arc μ)
    (hi2 : MeasureTheory.IntegrableOn (fun x => sSq x * gSq x) m_arc μ)
    (hi3 : MeasureTheory.IntegrableOn (fun x => sSq x * (gSq x) ^ 2) m_arc μ)
    (hminor_E2 : ∫ x in m_arc, sSq x ∂μ ≤ E₂ * N * L)
    (hminor_M24 : ∫ x in m_arc, sSq x * (gSq x) ^ 2 ∂μ ≤ M₂₄ * N * L ^ 3)
    (hthresh : (U.card : ℝ) * (C_M + Real.sqrt (E₂ * M₂₄)) < κ * C₁ ^ 2 * N) :
    (U.card : ℝ) < κ * ((U.filter (fun m => 0 < r m)).card : ℝ) :=
  cs_density_ratio_of_major_minor_m24 hm_meas sSq gSq U r N L C₁ C_M E₂ M₂₄ κ
    hN hL hC₁ hE₂ hM₂₄ hκ hr_nonneg hfirst hparseval hmajor hm_sSq hm_gSq
    hi1 hi2 hi3 hminor_E2 hminor_M24 hthresh

end GoldbachCircleToolkitExamples
