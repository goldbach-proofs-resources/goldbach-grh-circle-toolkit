import GoldbachCircleToolkit.DIIntegrationByPartsKit

set_option maxHeartbeats 1000000

public section

namespace GoldbachCircleToolkit

open DIProposition3Oscillatory
open MeasureTheory intervalIntegral Set Filter Topology

namespace DIProposition3DualIntegral

/-!
# The dual integral at the frequency `u = A`

Printed p.257 of Deshouillers--Iwaniec studies the Fourier transform

  `f̂(u) = ∫ η(t/N) e((A − u) t + B √t) dt`

and treats the frequency `u = A` separately.  There the linear part of the phase cancels,
as is visible directly from the displayed formula.  The printed line for that case is

  `f̂(A) = ∫ η(t/N) e(B √t) dt ≪ |B|⁻¹ N^{1/2} ≪ cN / (θ |m₁ − m₂|)`

`by partial integration, provided m₁ ≠ m₂`.  The coefficient
`B = 2(√m₁ − √m₂)θ / c` is the one printed on p.256 in
`f(n) = η(n/N) e(An + B√n)`.

This module proves the two facts behind that line.

* `diDual_whole_line_bound` — for a smooth cutoff `η` supported in `[a, diCutoffSupportHi]`
  with `0 < a`, and for `0 < N` and `B ≠ 0`,

    `‖∫ t : ℝ, η(t/N) · e(B √t)‖ ≤ K · |B|⁻¹ · √N`

  where `K` depends only on `a` and `η`.  The proof substitutes `t = N s²`
  (`diIbp_change_of_variables`), after which the phase `B √N · s` is linear, so a single
  integration by parts (`diIbp_step`) applies with the **constant** inverse derivative
  `(B √N)⁻¹`; the integration interval `[diDualLo a, diDualHi]` is chosen strictly larger
  than the support, so both boundary terms vanish.

* `diDual_inv_freq_le` — the algebraic step turning `|B|⁻¹ √N` into `√2 · c · N / (θ |m₁ − m₂|)`
  for `0 < N`, `0 < c`, `0 < θ`, `B = 2(√m₁ − √m₂)θ / c` and `m₁ ≠ m₂`.  Printed p.256
  states the block as `N < m, n ≦ 2N`; this module assumes the strictly weaker
  `0 < mᵢ ≤ 2N`, and the constant `√2` is this module's explicit choice, absorbed by the
  printed `≪`.

* `diDual_trivial_bound` — the estimate printed on the same line as `besides the trivial
  estimate f̂(A) ≪ N`: for every `B`, including `B = 0`, the same integral is at most `K · N`.
  Printed p.257 does not say where this branch is used; reading it as the diagonal `m₁ = m₂`
  case is this module's inference.

`exists_paperEta_dualIntegral` records that a cutoff compatible with the printed constraints
of p.256 (`exists_paperAdmissibleEta`) satisfies the hypotheses, so both estimates are
non-vacuous.  It is the analogue, for the two estimates of this file, of the upstream
`exists_paperEta_integrationByParts`.

## What this file does not contain

The summation over `u`, the Poisson step, the Cauchy--Schwarz expansion over `δ₁`, `δ₂`, the
printed zero-frequency line `|S_aa(0,m₁−m₂;c)| ≦ (m₁−m₂,c)`, and the final assembly into
(1.27) are **not** here.  This module is an input to that chain, not a proof of (1.27).
-/

/-! ### The `ω = 0` phase and its inverse derivative -/

/-- `Ψ(s) = B √N · s`, the phase after `t = N s²` when the linear frequency vanishes. -/
noncomputable def diDualPhase (N B : ℝ) (s : ℝ) : ℝ := B * Real.sqrt N * s

/-- `ρ = 1/Ψ' = (B √N)⁻¹`, a constant. -/
noncomputable def diDualRho (N B : ℝ) (_s : ℝ) : ℝ := (B * Real.sqrt N)⁻¹

/-- Left end of the integration interval: `√a / 2`, whose square `a / 4` lies below the
support of `η`. -/
noncomputable def diDualLo (a : ℝ) : ℝ := Real.sqrt a / 2

/-- Right end of the integration interval: `2 √(diCutoffSupportHi)`, whose square lies above
the support of `η`. -/
noncomputable def diDualHi : ℝ := 2 * Real.sqrt diCutoffSupportHi

/-- The explicit constant of the estimate.  It depends only on the support lower bound and
on the two uniform bounds `M₀`, `M₁` for `η` and `η'`. -/
noncomputable def diDualConst (a M₀ M₁ : ℝ) : ℝ :=
  (diDualHi - diDualLo a) * (2 * Real.pi)⁻¹ * (2 * M₀ + 4 * diDualHi ^ 2 * M₁)

theorem diDualLo_le_hi {a : ℝ} (ha3 : a ≤ diCutoffSupportHi) :
    diDualLo a ≤ diDualHi := by
  unfold diDualLo diDualHi
  have h1 : Real.sqrt a ≤ Real.sqrt diCutoffSupportHi := Real.sqrt_le_sqrt ha3
  have h2 : 0 ≤ Real.sqrt diCutoffSupportHi := Real.sqrt_nonneg _
  linarith

theorem diDualRho_mul_deriv_phase {N B : ℝ} (hN : 0 < N) (hB : B ≠ 0) (s : ℝ) :
    diDualRho N B s * deriv (diDualPhase N B) s = 1 := by
  have hne : B * Real.sqrt N ≠ 0 := mul_ne_zero hB (Real.sqrt_pos.mpr hN).ne'
  have hd : deriv (diDualPhase N B) s = B * Real.sqrt N := by
    unfold diDualPhase
    have h : deriv (fun s : ℝ => B * Real.sqrt N * s) s = B * Real.sqrt N * 1 :=
      ((hasDerivAt_id s).const_mul (B * Real.sqrt N)).deriv
    rw [h, mul_one]
  rw [hd]
  unfold diDualRho
  exact inv_mul_cancel₀ hne

theorem contDiff_diDualPhase (N B : ℝ) : ContDiff ℝ diIbpSmoothOrder (diDualPhase N B) :=
  contDiff_const.mul contDiff_id

theorem contDiff_diDualRho (N B : ℝ) : ContDiff ℝ diIbpSmoothOrder (diDualRho N B) :=
  contDiff_const

theorem contDiff_diIbpAmp {N : ℝ} {η : ℝ → ℝ}
    (hη : ContDiff ℝ diIbpSmoothOrder η) : ContDiff ℝ diIbpSmoothOrder (diIbpAmp N η) := by
  have hp : ContDiff ℝ diIbpSmoothOrder (fun s : ℝ => s ^ 2) := contDiff_id.pow 2
  have h1 : ContDiff ℝ diIbpSmoothOrder (fun s : ℝ => s * η (s ^ 2)) :=
    contDiff_id.mul (hη.comp hp)
  have h2 : diIbpAmp N η = fun s => (2 * N) * (s * η (s ^ 2)) := by
    funext s
    unfold diIbpAmp
    ring
  rw [h2]
  exact contDiff_const.mul h1

/-! ### The boundary terms vanish -/

theorem diIbpAmp_eq_zero_of_eta {N : ℝ} {η : ℝ → ℝ} {s : ℝ} (h : η (s ^ 2) = 0) :
    diIbpAmp N η s = 0 := by
  unfold diIbpAmp
  rw [h]
  ring

theorem diDual_amp_lo_eq_zero {N a : ℝ} {η : ℝ → ℝ} (ha0 : 0 < a)
    (hsupp : ∀ t, η t ≠ 0 → a ≤ t ∧ t ≤ diCutoffSupportHi) :
    diIbpAmp N η (diDualLo a) = 0 := by
  apply diIbpAmp_eq_zero_of_eta
  by_contra hne
  have h := (hsupp _ hne).1
  have hsq : diDualLo a ^ 2 = a / 4 := by
    unfold diDualLo
    rw [div_pow, Real.sq_sqrt ha0.le]
    norm_num
  rw [hsq] at h
  linarith

theorem diDual_amp_hi_eq_zero {N a : ℝ} {η : ℝ → ℝ}
    (hsupp : ∀ t, η t ≠ 0 → a ≤ t ∧ t ≤ diCutoffSupportHi) :
    diIbpAmp N η diDualHi = 0 := by
  apply diIbpAmp_eq_zero_of_eta
  by_contra hne
  have h := (hsupp _ hne).2
  have hsq : diDualHi ^ 2 = 4 * diCutoffSupportHi := by
    unfold diDualHi
    rw [mul_pow, Real.sq_sqrt (by unfold diCutoffSupportHi; norm_num)]
    ring
  have hhi : diCutoffSupportHi = (3 : ℝ) := rfl
  rw [hsq, hhi] at h
  linarith

/-! ### One integration by parts at `ω = 0` -/

theorem diDual_step {N B a : ℝ} {η : ℝ → ℝ}
    (hN : 0 < N) (hB : B ≠ 0) (ha0 : 0 < a)
    (hη : ContDiff ℝ diIbpSmoothOrder η)
    (hsupp : ∀ t, η t ≠ 0 → a ≤ t ∧ t ≤ diCutoffSupportHi) :
    (∫ s in diDualLo a..diDualHi,
        ((diIbpAmp N η s : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (diDualPhase N B s : ℂ))) =
      (1 / (2 * Real.pi * Complex.I)) *
        ∫ s in diDualLo a..diDualHi,
          (((-deriv (fun s => diIbpAmp N η s * diDualRho N B s) s) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (diDualPhase N B s : ℂ)) :=
  diIbp_step
    (fun _ _ => (contDiff_diIbpAmp hη).contDiffAt)
    (fun _ _ => (contDiff_diDualRho N B).contDiffAt)
    (fun _ _ => (contDiff_diDualPhase N B).contDiffAt)
    (fun s _ => diDualRho_mul_deriv_phase hN hB s)
    (diDual_amp_lo_eq_zero ha0 hsupp)
    (diDual_amp_hi_eq_zero hsupp)

theorem diDual_interval_bound {N B a D : ℝ} {η : ℝ → ℝ}
    (hN : 0 < N) (hB : B ≠ 0) (ha0 : 0 < a) (ha3 : a ≤ diCutoffSupportHi)
    (hη : ContDiff ℝ diIbpSmoothOrder η)
    (hsupp : ∀ t, η t ≠ 0 → a ≤ t ∧ t ≤ diCutoffSupportHi)
    (hD : ∀ s ∈ Icc (diDualLo a) diDualHi,
      ‖deriv (fun s => diIbpAmp N η s * diDualRho N B s) s‖ ≤ D) :
    ‖∫ s in diDualLo a..diDualHi,
        ((diIbpAmp N η s : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (diDualPhase N B s : ℂ))‖ ≤
      (2 * Real.pi)⁻¹ * (D * |diDualHi - diDualLo a|) := by
  rw [diDual_step hN hB ha0 hη hsupp, norm_mul]
  have hn1 : ‖(1 : ℂ) / (2 * Real.pi * Complex.I)‖ = (2 * Real.pi)⁻¹ := by
    have h : (2 * Real.pi * Complex.I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [norm_div, norm_one, h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity), one_div]
  rw [hn1]
  have hbound : ∀ s ∈ Set.uIcc (diDualLo a) diDualHi,
      ‖(((-deriv (fun s => diIbpAmp N η s * diDualRho N B s) s) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (diDualPhase N B s : ℂ))‖ ≤ D := by
    intro s hs
    have hs' : s ∈ Icc (diDualLo a) diDualHi := by
      rw [Set.uIcc_of_le (diDualLo_le_hi ha3)] at hs
      exact hs
    have hexp : (2 * Real.pi * Complex.I * (diDualPhase N B s : ℂ)) =
        ((2 * Real.pi * diDualPhase N B s : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_neg]
    exact hD s hs'
  have hint := norm_integral_le_of_norm_le_const
    (a := diDualLo a) (b := diDualHi) (C := D)
    (f := fun s => (((-deriv (fun s => diIbpAmp N η s * diDualRho N B s) s) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (diDualPhase N B s : ℂ)))
    (fun s hs => hbound s (Set.uIoc_subset_uIcc hs))
  exact mul_le_mul_of_nonneg_left hint (by positivity)

/-! ### The derivative of the amplitude times the inverse derivative -/

theorem hasDerivAt_amp_mul_rho {N B : ℝ} {η : ℝ → ℝ}
    (hη : ContDiff ℝ diIbpSmoothOrder η) (s : ℝ) :
    HasDerivAt (fun s : ℝ => diIbpAmp N η s * diDualRho N B s)
      (diDualRho N B s * (2 * N * η (s ^ 2) + 4 * N * s ^ 2 * deriv η (s ^ 2))) s := by
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have hη' : HasDerivAt η (deriv η (s ^ 2)) (s ^ 2) :=
    (hη.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => η (s ^ 2)) (deriv η (s ^ 2) * (2 * s)) s :=
    hη'.comp s hsq
  have hmul : HasDerivAt (fun s : ℝ => s * η (s ^ 2))
      (1 * η (s ^ 2) + s * (deriv η (s ^ 2) * (2 * s))) s := (hasDerivAt_id s).mul hcomp
  have h1 := hmul.const_mul (2 * N * diDualRho N B s)
  have hfun : (fun y : ℝ => (2 * N * diDualRho N B s) * (y * η (y ^ 2))) =
      (fun y : ℝ => diIbpAmp N η y * diDualRho N B s) := by
    funext y
    unfold diIbpAmp diDualRho
    ring
  rw [hfun] at h1
  refine h1.congr_deriv ?_
  unfold diDualRho
  ring

theorem norm_deriv_amp_rho_le {N B a M₀ M₁ : ℝ} {η : ℝ → ℝ}
    (hN : 0 < N) (ha0 : 0 < a)
    (hη : ContDiff ℝ diIbpSmoothOrder η)
    (hM₀ : ∀ t ∈ Icc (a / 4) (4 * diCutoffSupportHi), ‖η t‖ ≤ M₀)
    (hM₁ : ∀ t ∈ Icc (a / 4) (4 * diCutoffSupportHi), ‖deriv η t‖ ≤ M₁)
    (s : ℝ) (hs : s ∈ Icc (diDualLo a) diDualHi) :
    ‖deriv (fun s => diIbpAmp N η s * diDualRho N B s) s‖ ≤
      (|B| * Real.sqrt N)⁻¹ * (2 * N * M₀ + 4 * N * diDualHi ^ 2 * M₁) := by
  have hlo0 : 0 ≤ diDualLo a := by
    unfold diDualLo
    linarith [Real.sqrt_nonneg a]
  have hs0 : 0 ≤ s := le_trans hlo0 hs.1
  have hsq_lo : a / 4 ≤ s ^ 2 := by
    have h1 : diDualLo a ^ 2 = a / 4 := by
      unfold diDualLo
      rw [div_pow, Real.sq_sqrt ha0.le]
      norm_num
    have h2 : diDualLo a ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hlo0 hs.1 2
    linarith
  have hhi2 : diDualHi ^ 2 = 4 * diCutoffSupportHi := by
    unfold diDualHi
    rw [mul_pow, Real.sq_sqrt (by unfold diCutoffSupportHi; norm_num)]
    ring
  have hs2 : s ^ 2 ≤ diDualHi ^ 2 := pow_le_pow_left₀ hs0 hs.2 2
  have hsq_hi : s ^ 2 ≤ 4 * diCutoffSupportHi := by linarith [hs2, hhi2]
  have hmem : s ^ 2 ∈ Icc (a / 4) (4 * diCutoffSupportHi) := ⟨hsq_lo, hsq_hi⟩
  have hd : deriv (fun s => diIbpAmp N η s * diDualRho N B s) s =
      diDualRho N B s * (2 * N * η (s ^ 2) + 4 * N * s ^ 2 * deriv η (s ^ 2)) :=
    (hasDerivAt_amp_mul_rho hη s).deriv
  rw [hd]
  unfold diDualRho
  have hρ : ‖(B * Real.sqrt N)⁻¹‖ = (|B| * Real.sqrt N)⁻¹ := by
    rw [norm_inv, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hN)]
  rw [norm_mul, hρ]
  have e1 : |η (s ^ 2)| ≤ M₀ := by
    simpa [Real.norm_eq_abs] using hM₀ (s ^ 2) hmem
  have e2 : |deriv η (s ^ 2)| ≤ M₁ := by
    simpa [Real.norm_eq_abs] using hM₁ (s ^ 2) hmem
  have hterm : ‖2 * N * η (s ^ 2) + 4 * N * s ^ 2 * deriv η (s ^ 2)‖ ≤
      2 * N * M₀ + 4 * N * diDualHi ^ 2 * M₁ := by
    rw [Real.norm_eq_abs]
    have hA : |2 * N * η (s ^ 2)| ≤ 2 * N * M₀ := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * N)]
      exact mul_le_mul_of_nonneg_left e1 (by positivity)
    have hB : |4 * N * s ^ 2 * deriv η (s ^ 2)| ≤ 4 * N * diDualHi ^ 2 * M₁ := by
      have hsplit : 4 * N * s ^ 2 * deriv η (s ^ 2) = (4 * N) * (s ^ 2 * deriv η (s ^ 2)) := by
        ring
      rw [hsplit, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * N)]
      have hinner : |s ^ 2 * deriv η (s ^ 2)| ≤ diDualHi ^ 2 * M₁ := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
        exact mul_le_mul hs2 e2 (abs_nonneg _) (sq_nonneg _)
      calc (4 * N) * |s ^ 2 * deriv η (s ^ 2)|
          ≤ (4 * N) * (diDualHi ^ 2 * M₁) := mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = 4 * N * diDualHi ^ 2 * M₁ := by ring
    calc |2 * N * η (s ^ 2) + 4 * N * s ^ 2 * deriv η (s ^ 2)|
        ≤ |2 * N * η (s ^ 2)| + |4 * N * s ^ 2 * deriv η (s ^ 2)| := abs_add_le _ _
      _ ≤ 2 * N * M₀ + 4 * N * diDualHi ^ 2 * M₁ := add_le_add hA hB
  exact mul_le_mul_of_nonneg_left hterm (by positivity)

/-! ### The whole-line estimate -/

/-- **The printed `u = A` estimate.**  For a smooth cutoff supported in
`[a, diCutoffSupportHi]` with `0 < a`, the whole-line integral `∫ η(t/N) e(B √t) dt` is at most
`K · |B|⁻¹ · √N`, with `K` depending only on `a` and `η`. -/
theorem diDual_whole_line_bound {a : ℝ} {η : ℝ → ℝ}
    (ha0 : 0 < a) (ha3 : a ≤ diCutoffSupportHi)
    (hη : ContDiff ℝ diIbpSmoothOrder η)
    (hsupp : ∀ t, η t ≠ 0 → a ≤ t ∧ t ≤ diCutoffSupportHi) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N B : ℝ), 0 < N → B ≠ 0 →
      ‖∫ t : ℝ, (η (t / N) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((B * Real.sqrt t : ℝ) : ℂ))‖ ≤
        K * |B|⁻¹ * Real.sqrt N := by
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, ∀ t ∈ Icc (a / 4) (4 * diCutoffSupportHi), ‖η t‖ ≤ M₀ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hη.continuous.continuousOn
    exact ⟨C, hC⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, ∀ t ∈ Icc (a / 4) (4 * diCutoffSupportHi), ‖deriv η t‖ ≤ M₁ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hη.continuous_iteratedDeriv 1 (by simp)).continuousOn)
    refine ⟨C, fun t ht => ?_⟩
    have h1 : iteratedDeriv 1 η = deriv η := iteratedDeriv_one
    rw [← h1]
    exact hC t ht
  have hmem : a / 4 ∈ Icc (a / 4) (4 * diCutoffSupportHi) := by
    refine ⟨le_rfl, ?_⟩
    have hhi : diCutoffSupportHi = (3 : ℝ) := rfl
    rw [hhi]
    linarith [ha3, ha0]
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg (η (a / 4))).trans (hM₀ (a / 4) hmem)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg (deriv η (a / 4))).trans (hM₁ (a / 4) hmem)
  have hlo : 0 ≤ diDualHi - diDualLo a := sub_nonneg.mpr (diDualLo_le_hi ha3)
  have hK0 : 0 ≤ diDualConst a M₀ M₁ := by
    unfold diDualConst
    have hpi : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
    have hterm : 0 ≤ 2 * M₀ + 4 * diDualHi ^ 2 * M₁ :=
      add_nonneg (mul_nonneg (by norm_num) hM₀0)
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hM₁0)
    exact mul_nonneg (mul_nonneg hlo hpi) hterm
  refine ⟨diDualConst a M₀ M₁, hK0, fun N B hN hB => ?_⟩
  set F : ℝ → ℂ := fun t => (η (t / N) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ((B * Real.sqrt t : ℝ) : ℂ))
  set G : ℝ → ℂ := fun s => ((diIbpAmp N η s : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (diDualPhase N B s : ℂ))
  have hsuppF : Function.support F ⊆ Icc (a * N) (3 * N) := by
    intro t ht
    simp only [Function.mem_support] at ht
    have hηne : η (t / N) ≠ 0 := by
      intro h0
      apply ht
      simp only [F, h0, Complex.ofReal_zero, zero_mul]
    obtain ⟨h1, h2⟩ := hsupp (t / N) hηne
    have hhi : diCutoffSupportHi = (3 : ℝ) := rfl
    rw [hhi] at h2
    have h1' : a * N ≤ t := by
      have := (le_div_iff₀ hN).mp h1
      linarith
    have h2' : t ≤ 3 * N := by
      have := (div_le_iff₀ hN).mp h2
      linarith
    exact ⟨h1', h2'⟩
  have hwhole : (∫ t : ℝ, F t) = ∫ t in Icc (a * N) (3 * N), F t := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    refine congrArg (fun H : ℝ → ℂ => ∫ t, H t) ?_
    funext t
    by_cases ht : t ∈ Icc (a * N) (3 * N)
    · exact (Set.indicator_of_mem ht F).symm
    · rw [Set.indicator_of_notMem ht]
      by_contra hne
      exact ht (hsuppF (Function.mem_support.mpr hne))
  have hchg : (∫ t in Icc (a * N) (3 * N), F t) =
      ∫ s in Icc (Real.sqrt a) (Real.sqrt 3), (2 * N * s) • F (N * s ^ 2) :=
    diIbp_change_of_variables N hN ha0 ha3 F
  have hfun : ∀ s ∈ Icc (Real.sqrt a) (Real.sqrt 3), (2 * N * s) • F (N * s ^ 2) = G s := by
    intro s hs
    have hs0 : 0 ≤ s := le_trans (Real.sqrt_nonneg a) hs.1
    have hsq : Real.sqrt (N * s ^ 2) = Real.sqrt N * s := by
      rw [Real.sqrt_mul hN.le, Real.sqrt_sq hs0]
    have hdiv : (N * s ^ 2) / N = s ^ 2 := by field_simp [hN.ne']
    have hexp : (2 * Real.pi * Complex.I * ((B * Real.sqrt (N * s ^ 2) : ℝ) : ℂ)) =
        (2 * Real.pi * Complex.I * ((B * Real.sqrt N * s : ℝ) : ℂ)) := by
      rw [hsq]
      push_cast
      ring
    simp only [F, G, diIbpAmp, diDualPhase, hdiv, Complex.real_smul]
    rw [hexp]
    push_cast
    ring
  have hsub : Icc (Real.sqrt a) (Real.sqrt 3) ⊆ Icc (diDualLo a) diDualHi := by
    intro s hs
    refine ⟨?_, ?_⟩
    · unfold diDualLo
      linarith [hs.1, Real.sqrt_nonneg a]
    · unfold diDualHi
      have hhi : diCutoffSupportHi = (3 : ℝ) := rfl
      rw [hhi]
      linarith [hs.2, Real.sqrt_nonneg 3]
  have hGzero : ∀ s ∈ Icc (diDualLo a) diDualHi,
      s ∉ Icc (Real.sqrt a) (Real.sqrt 3) → G s = 0 := by
    intro s hs hnot
    have hs0 : 0 < s := lt_of_lt_of_le (by unfold diDualLo; linarith [Real.sqrt_pos.mpr ha0]) hs.1
    have hη0 : η (s ^ 2) = 0 := by
      by_contra hne
      obtain ⟨h1, h2⟩ := hsupp (s ^ 2) hne
      have hhi : diCutoffSupportHi = (3 : ℝ) := rfl
      rw [hhi] at h2
      have hA : Real.sqrt a ≤ s := by
        have h4 : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha0.le
        have h3 : (Real.sqrt a) ^ 2 ≤ s ^ 2 := by linarith
        have h5 := sq_le_sq.mp h3
        rw [abs_of_nonneg (Real.sqrt_nonneg a), abs_of_pos hs0] at h5
        exact h5
      have hB : s ≤ Real.sqrt 3 := by
        have h4 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
        have h3 : s ^ 2 ≤ Real.sqrt 3 ^ 2 := by linarith
        have h5 := sq_le_sq.mp h3
        rw [abs_of_pos hs0, abs_of_nonneg (Real.sqrt_nonneg 3)] at h5
        exact h5
      exact hnot ⟨hA, hB⟩
    simp only [G, diIbpAmp, hη0, mul_zero, Complex.ofReal_zero, zero_mul]
  have hwiden : (∫ s in Icc (Real.sqrt a) (Real.sqrt 3), G s) =
      ∫ s in Icc (diDualLo a) diDualHi, G s := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
    refine congrArg (fun H : ℝ → ℂ => ∫ s, H s) ?_
    funext s
    by_cases hs : s ∈ Icc (diDualLo a) diDualHi
    · by_cases hs' : s ∈ Icc (Real.sqrt a) (Real.sqrt 3)
      · rw [Set.indicator_of_mem hs', Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs', Set.indicator_of_mem hs]
        exact (hGzero s hs hs').symm
    · have hs' : s ∉ Icc (Real.sqrt a) (Real.sqrt 3) := fun h => hs (hsub h)
      rw [Set.indicator_of_notMem hs', Set.indicator_of_notMem hs]
  have hIcc : (∫ s in Icc (diDualLo a) diDualHi, G s) =
      ∫ s in diDualLo a..diDualHi, G s := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (diDualLo_le_hi ha3)]
  have hD : ∀ s ∈ Icc (diDualLo a) diDualHi,
      ‖deriv (fun s => diIbpAmp N η s * diDualRho N B s) s‖ ≤
        (|B| * Real.sqrt N)⁻¹ * (2 * N * M₀ + 4 * N * diDualHi ^ 2 * M₁) :=
    fun s hs => norm_deriv_amp_rho_le hN ha0 hη hM₀ hM₁ s hs
  have hbound := diDual_interval_bound hN hB ha0 ha3 hη hsupp hD
  have habslo : |diDualHi - diDualLo a| = diDualHi - diDualLo a := abs_of_nonneg hlo
  have hN' : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have hsqN : N = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN.le).symm
  have hfreq : (|B| * Real.sqrt N)⁻¹ * N = |B|⁻¹ * Real.sqrt N := by
    calc (|B| * Real.sqrt N)⁻¹ * N
        = |B|⁻¹ * ((Real.sqrt N)⁻¹ * N) := by rw [mul_inv]; ring
      _ = |B|⁻¹ * ((Real.sqrt N)⁻¹ * (Real.sqrt N * Real.sqrt N)) := by rw [← hsqN]
      _ = |B|⁻¹ * Real.sqrt N := by rw [inv_mul_cancel_left₀ hN']
  calc ‖∫ t : ℝ, F t‖
      = ‖∫ t in Icc (a * N) (3 * N), F t‖ := by rw [hwhole]
    _ = ‖∫ s in Icc (Real.sqrt a) (Real.sqrt 3), (2 * N * s) • F (N * s ^ 2)‖ := by rw [hchg]
    _ = ‖∫ s in Icc (Real.sqrt a) (Real.sqrt 3), G s‖ := by
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hfun]
    _ = ‖∫ s in Icc (diDualLo a) diDualHi, G s‖ := by rw [hwiden]
    _ = ‖∫ s in diDualLo a..diDualHi, G s‖ := by rw [hIcc]
    _ ≤ (2 * Real.pi)⁻¹ * (((|B| * Real.sqrt N)⁻¹ *
          (2 * N * M₀ + 4 * N * diDualHi ^ 2 * M₁)) * |diDualHi - diDualLo a|) := hbound
    _ = diDualConst a M₀ M₁ * |B|⁻¹ * Real.sqrt N := by
        unfold diDualConst
        rw [habslo]
        calc (2 * Real.pi)⁻¹ * (((|B| * Real.sqrt N)⁻¹ *
              (2 * N * M₀ + 4 * N * diDualHi ^ 2 * M₁)) * (diDualHi - diDualLo a))
            = (diDualHi - diDualLo a) * (2 * Real.pi)⁻¹ * (2 * M₀ + 4 * diDualHi ^ 2 * M₁) *
                ((|B| * Real.sqrt N)⁻¹ * N) := by ring
          _ = (diDualHi - diDualLo a) * (2 * Real.pi)⁻¹ * (2 * M₀ + 4 * diDualHi ^ 2 * M₁) *
                (|B|⁻¹ * Real.sqrt N) := by rw [hfreq]
          _ = (diDualHi - diDualLo a) * (2 * Real.pi)⁻¹ * (2 * M₀ + 4 * diDualHi ^ 2 * M₁) *
                |B|⁻¹ * Real.sqrt N := by ring

/-! ### The trivial estimate -/

/-- **The trivial estimate.**  For every `B`, including `B = 0`, the whole-line integral
`∫ η(t/N) e(B √t) dt` is at most `K · N`, with `K` depending only on `a` and `η`.  Printed
p.257 does not say where this branch is used; reading it as the diagonal `m₁ = m₂` case is
this module's inference. -/
theorem diDual_trivial_bound {a : ℝ} {η : ℝ → ℝ}
    (ha3 : a ≤ diCutoffSupportHi)
    (hη : ContDiff ℝ diIbpSmoothOrder η)
    (hsupp : ∀ t, η t ≠ 0 → a ≤ t ∧ t ≤ diCutoffSupportHi) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N B : ℝ), 0 < N →
      ‖∫ t : ℝ, (η (t / N) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((B * Real.sqrt t : ℝ) : ℂ))‖ ≤ K * N := by
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, ∀ t ∈ Icc a diCutoffSupportHi, ‖η t‖ ≤ M₀ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hη.continuous.continuousOn
    exact ⟨C, hC⟩
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg (η a)).trans (hM₀ a ⟨le_rfl, ha3⟩)
  refine ⟨(diCutoffSupportHi - a) * M₀, mul_nonneg (sub_nonneg.mpr ha3) hM₀0, fun N B hN => ?_⟩
  set F : ℝ → ℂ := fun t => (η (t / N) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ((B * Real.sqrt t : ℝ) : ℂ))
  have hsuppF : Function.support F ⊆ Icc (a * N) (diCutoffSupportHi * N) := by
    intro t ht
    simp only [Function.mem_support] at ht
    have hηne : η (t / N) ≠ 0 := by
      intro h0
      apply ht
      simp only [F, h0, Complex.ofReal_zero, zero_mul]
    obtain ⟨h1, h2⟩ := hsupp (t / N) hηne
    have h1' : a * N ≤ t := by
      have := (le_div_iff₀ hN).mp h1
      linarith
    have h2' : t ≤ diCutoffSupportHi * N := by
      have := (div_le_iff₀ hN).mp h2
      linarith
    exact ⟨h1', h2'⟩
  have hwhole : (∫ t : ℝ, F t) = ∫ t in Icc (a * N) (diCutoffSupportHi * N), F t := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    refine congrArg (fun H : ℝ → ℂ => ∫ t, H t) ?_
    funext t
    by_cases ht : t ∈ Icc (a * N) (diCutoffSupportHi * N)
    · exact (Set.indicator_of_mem ht F).symm
    · rw [Set.indicator_of_notMem ht]
      by_contra hne
      exact ht (hsuppF (Function.mem_support.mpr hne))
  have hle : a * N ≤ diCutoffSupportHi * N := mul_le_mul_of_nonneg_right ha3 hN.le
  have hIcc : (∫ t in Icc (a * N) (diCutoffSupportHi * N), F t) =
      ∫ t in (a * N)..(diCutoffSupportHi * N), F t := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  have hbound : ∀ t ∈ Set.uIcc (a * N) (diCutoffSupportHi * N), ‖F t‖ ≤ M₀ := by
    intro t ht
    have ht' : t ∈ Icc (a * N) (diCutoffSupportHi * N) := by
      rw [Set.uIcc_of_le hle] at ht
      exact ht
    have h1 : a ≤ t / N := (le_div_iff₀ hN).mpr ht'.1
    have h2 : t / N ≤ diCutoffSupportHi := (div_le_iff₀ hN).mpr ht'.2
    have hexp : (2 * Real.pi * Complex.I * ((B * Real.sqrt t : ℝ) : ℂ)) =
        ((2 * Real.pi * (B * Real.sqrt t) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    simp only [F]
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact hM₀ (t / N) ⟨h1, h2⟩
  have hint := norm_integral_le_of_norm_le_const
    (a := a * N) (b := diCutoffSupportHi * N) (C := M₀) (f := F)
    (fun t ht => hbound t (Set.uIoc_subset_uIcc ht))
  have habs : |diCutoffSupportHi * N - a * N| = (diCutoffSupportHi - a) * N := by
    rw [show diCutoffSupportHi * N - a * N = (diCutoffSupportHi - a) * N by ring,
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ha3) hN.le)]
  calc ‖∫ t : ℝ, F t‖
      = ‖∫ t in Icc (a * N) (diCutoffSupportHi * N), F t‖ := by rw [hwhole]
    _ = ‖∫ t in (a * N)..(diCutoffSupportHi * N), F t‖ := by rw [hIcc]
    _ ≤ M₀ * |diCutoffSupportHi * N - a * N| := hint
    _ = (diCutoffSupportHi - a) * M₀ * N := by rw [habs]; ring

/-! ### A cutoff compatible with the printed constraints of p.256 -/

/-- The printed constraints of p.256 are compatible with the hypotheses of
`diDual_whole_line_bound` and `diDual_trivial_bound`, so both estimates are non-vacuous. -/
theorem exists_paperEta_dualIntegral :
    ∃ η : ℝ → ℝ,
      (∀ t, |η t| ≤ 1) ∧
      (∀ t, t ∈ Icc 1 2 → η t = 1) ∧
      (∀ t, t ∉ Ioo (1 / 2) 3 → η t = 0) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ (N B : ℝ), 0 < N → B ≠ 0 →
        ‖∫ t : ℝ, (η (t / N) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((B * Real.sqrt t : ℝ) : ℂ))‖ ≤
          K * |B|⁻¹ * Real.sqrt N) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ (N B : ℝ), 0 < N →
        ‖∫ t : ℝ, (η (t / N) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((B * Real.sqrt t : ℝ) : ℂ))‖ ≤
          K * N) := by
  obtain ⟨η, h1, h2, h3, h4, h5⟩ := exists_paperAdmissibleEta
  refine ⟨η, h1, h4, h5, h3, ?_, ?_⟩
  · have ha0 : 0 < diPaperSupportLo := by
      unfold diPaperSupportLo
      norm_num
    have ha3 : diPaperSupportLo ≤ diCutoffSupportHi := by
      unfold diPaperSupportLo diCutoffSupportHi
      norm_num
    exact diDual_whole_line_bound ha0 ha3 h3 h2
  · have ha3 : diPaperSupportLo ≤ diCutoffSupportHi := by
      unfold diPaperSupportLo diCutoffSupportHi
      norm_num
    exact diDual_trivial_bound ha3 h3 h2

/-! ### The algebraic step `|B|⁻¹ √N ≪ cN / (θ |m₁ − m₂|)` -/

/-- With `0 < N`, `0 < c`, `0 < θ`, `B = 2(√m₁ − √m₂)θ / c`, `m₁ ≠ m₂`, and `m₁`, `m₂`
in the printed p.256 block `N < m, n ≦ 2N` — used here in the strictly weaker form
`0 < mᵢ ≤ 2N` — the factor `|B|⁻¹ √N` of the printed line is at most
`√2 · c · N / (θ |m₁ − m₂|)`. -/
theorem diDual_inv_freq_le {N c θ m₁ m₂ B : ℝ}
    (hN : 0 < N) (hc : 0 < c) (hθ : 0 < θ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₁N : m₁ ≤ 2 * N) (hm₂N : m₂ ≤ 2 * N)
    (hne : m₁ ≠ m₂) (hB : B = 2 * (Real.sqrt m₁ - Real.sqrt m₂) * θ / c) :
    |B|⁻¹ * Real.sqrt N ≤ Real.sqrt 2 * c * N / (θ * |m₁ - m₂|) := by
  have hkey : (Real.sqrt m₁ - Real.sqrt m₂) * (Real.sqrt m₁ + Real.sqrt m₂) = m₁ - m₂ := by
    calc (Real.sqrt m₁ - Real.sqrt m₂) * (Real.sqrt m₁ + Real.sqrt m₂)
        = Real.sqrt m₁ ^ 2 - Real.sqrt m₂ ^ 2 := by ring
      _ = m₁ - m₂ := by rw [Real.sq_sqrt hm₁.le, Real.sq_sqrt hm₂.le]
  have hsum_pos : 0 < Real.sqrt m₁ + Real.sqrt m₂ := by
    have e1 : 0 < Real.sqrt m₁ := Real.sqrt_pos.mpr hm₁
    have e2 : 0 < Real.sqrt m₂ := Real.sqrt_pos.mpr hm₂
    linarith
  have hdiff_ne : Real.sqrt m₁ - Real.sqrt m₂ ≠ 0 := by
    intro h0
    apply hne
    have h1 : m₁ = Real.sqrt m₁ ^ 2 := (Real.sq_sqrt hm₁.le).symm
    have h2 : m₂ = Real.sqrt m₂ ^ 2 := (Real.sq_sqrt hm₂.le).symm
    rw [h1, h2, sub_eq_zero.mp h0]
  have hsum_le : Real.sqrt m₁ + Real.sqrt m₂ ≤ 2 * Real.sqrt (2 * N) := by
    have e1 : Real.sqrt m₁ ≤ Real.sqrt (2 * N) := Real.sqrt_le_sqrt hm₁N
    have e2 : Real.sqrt m₂ ≤ Real.sqrt (2 * N) := Real.sqrt_le_sqrt hm₂N
    linarith
  have habs : |m₁ - m₂| = |Real.sqrt m₁ - Real.sqrt m₂| * (Real.sqrt m₁ + Real.sqrt m₂) := by
    rw [← abs_of_pos hsum_pos, ← abs_mul, hkey]
  have hDpos : 0 < |m₁ - m₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hkey2 : |m₁ - m₂| ≤ 2 * Real.sqrt (2 * N) * |Real.sqrt m₁ - Real.sqrt m₂| := by
    rw [habs]
    calc |Real.sqrt m₁ - Real.sqrt m₂| * (Real.sqrt m₁ + Real.sqrt m₂)
        ≤ |Real.sqrt m₁ - Real.sqrt m₂| * (2 * Real.sqrt (2 * N)) :=
          mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      _ = 2 * Real.sqrt (2 * N) * |Real.sqrt m₁ - Real.sqrt m₂| := by ring
  have hsqrtN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hmul : Real.sqrt N * Real.sqrt (2 * N) = Real.sqrt 2 * N := by
    rw [← Real.sqrt_mul hN.le, show N * (2 * N) = 2 * N ^ 2 by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hN.le]
  have hcross : (c * Real.sqrt N) * (θ * |m₁ - m₂|) ≤
      (Real.sqrt 2 * c * N) * (2 * |Real.sqrt m₁ - Real.sqrt m₂| * θ) := by
    have hstep : Real.sqrt N * |m₁ - m₂| ≤
        2 * Real.sqrt (2 * N) * Real.sqrt N * |Real.sqrt m₁ - Real.sqrt m₂| := by
      calc Real.sqrt N * |m₁ - m₂|
          ≤ Real.sqrt N * (2 * Real.sqrt (2 * N) * |Real.sqrt m₁ - Real.sqrt m₂|) :=
            mul_le_mul_of_nonneg_left hkey2 hsqrtN.le
        _ = 2 * Real.sqrt (2 * N) * Real.sqrt N * |Real.sqrt m₁ - Real.sqrt m₂| := by ring
    have hstep' : Real.sqrt N * |m₁ - m₂| ≤
        2 * Real.sqrt 2 * N * |Real.sqrt m₁ - Real.sqrt m₂| := by
      calc Real.sqrt N * |m₁ - m₂|
          ≤ 2 * Real.sqrt (2 * N) * Real.sqrt N * |Real.sqrt m₁ - Real.sqrt m₂| := hstep
        _ = 2 * (Real.sqrt N * Real.sqrt (2 * N)) * |Real.sqrt m₁ - Real.sqrt m₂| := by ring
        _ = 2 * (Real.sqrt 2 * N) * |Real.sqrt m₁ - Real.sqrt m₂| := by rw [hmul]
        _ = 2 * Real.sqrt 2 * N * |Real.sqrt m₁ - Real.sqrt m₂| := by ring
    calc (c * Real.sqrt N) * (θ * |m₁ - m₂|)
        = c * θ * (Real.sqrt N * |m₁ - m₂|) := by ring
      _ ≤ c * θ * (2 * Real.sqrt 2 * N * |Real.sqrt m₁ - Real.sqrt m₂|) :=
          mul_le_mul_of_nonneg_left hstep' (mul_nonneg hc.le hθ.le)
      _ = (Real.sqrt 2 * c * N) * (2 * |Real.sqrt m₁ - Real.sqrt m₂| * θ) := by ring
  have habsB : |B| = 2 * |Real.sqrt m₁ - Real.sqrt m₂| * θ / c := by
    rw [hB, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hθ, abs_of_pos hc]
  have hApos : 0 < 2 * |Real.sqrt m₁ - Real.sqrt m₂| * θ :=
    mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (abs_pos.mpr hdiff_ne)) hθ
  have hθDpos : 0 < θ * |m₁ - m₂| := mul_pos hθ hDpos
  rw [habsB, inv_div]
  calc c / (2 * |Real.sqrt m₁ - Real.sqrt m₂| * θ) * Real.sqrt N
      = (c * Real.sqrt N) / (2 * |Real.sqrt m₁ - Real.sqrt m₂| * θ) := by ring
    _ = ((c * Real.sqrt N) * (θ * |m₁ - m₂|)) /
          ((2 * |Real.sqrt m₁ - Real.sqrt m₂| * θ) * (θ * |m₁ - m₂|)) := by
          rw [mul_div_mul_right (c * Real.sqrt N) (2 * |Real.sqrt m₁ - Real.sqrt m₂| * θ)
            hθDpos.ne']
    _ ≤ ((Real.sqrt 2 * c * N) * (2 * |Real.sqrt m₁ - Real.sqrt m₂| * θ)) /
          ((2 * |Real.sqrt m₁ - Real.sqrt m₂| * θ) * (θ * |m₁ - m₂|)) :=
          div_le_div_of_nonneg_right hcross (mul_nonneg hApos.le hθDpos.le)
    _ = Real.sqrt 2 * c * N / (θ * |m₁ - m₂|) := by
          rw [mul_comm (2 * |Real.sqrt m₁ - Real.sqrt m₂| * θ) (θ * |m₁ - m₂|),
              mul_div_mul_right (Real.sqrt 2 * c * N) (θ * |m₁ - m₂|) hApos.ne']

end DIProposition3DualIntegral
end GoldbachCircleToolkit
