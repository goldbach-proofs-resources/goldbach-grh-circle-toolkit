import GoldbachCircleToolkit.DIProposition3OscillatoryKit
import Mathlib

/-!
# Discharging the DI Poisson summation obligation

`DIProposition3OscillatoryKit` states the Poisson summation step of printed
pages 256--257 as the unproved `Prop` `diPoissonSummationObligation`:

  `∑_n f(n) = ∑_u f̂(u)`,  `f(n) = η(n/N) e(An + B√n)`,
  `f̂(u) = ∫ η(t/N) e((A − u)t + B√t) dt`.

This module discharges it.  No new analysis is needed: Mathlib already has
Poisson summation for Schwartz functions (`SchwartzMap.tsum_eq_tsum_fourier`),
and its Fourier transform uses the *minus* convention
`𝓕 f w = ∫ v, exp(-2 * π * ⟪v, w⟫ * I) • f v` (`Real.fourier_eq'`, the form
actually used below), which is exactly the convention of the paper.  So the
obligation reduces to showing that the integrand is a Schwartz function.

Two facts make that immediate:

* `Real.contDiffAt_sqrt` gives `ContDiffAt ℝ n (√·) x` for **every**
  `n : WithTop ℕ∞` at every `x ≠ 0`, so the phase `t ↦ A t + B √t` is smooth
  away from the origin.
* At the origin the cutoff kills the integrand: the support hypothesis gives
  `η (t / N) = 0` for `t < N / 2`, and `0 < N / 2`, so the integrand agrees
  with the zero function on a neighbourhood of `0`.

Compact support follows from the same support hypothesis, and
`HasCompactSupport.toSchwartzMap` then turns the integrand into an element of
`𝓢(ℝ, ℂ)`.

A note on the smoothness order.  The obligation supplies
`ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η`, that is, `η` is `C^∞`.  This is exactly
the order that `HasCompactSupport.toSchwartzMap` asks for, and it is what the
`abbrev diSmoothOrder` below names; no downgrade is needed.  The order must not
be a bare `⊤`: in `ContDiff`, `⊤ : WithTop ℕ∞` is `ω`, i.e. analytic, and an
analytic `η` that vanishes outside `[1/2, 3]` is identically zero, which would
make the obligation vacuous.

A note on the sign bookkeeping: the obligation's right-hand side is
`∑_u ∫ η(t/N) e((A − u)t + B√t) dt`, which is `∑_u 𝓕 f u` directly, with no
reindexing, because Mathlib's `𝓕` already carries the minus sign.
-/

public section

open scoped FourierTransform SchwartzMap RealInnerProductSpace

namespace GoldbachCircleToolkit

open DIProposition3Oscillatory

/-- The smooth order `↑(⊤ : ℕ∞)` in `WithTop ℕ∞`, which is what
`HasCompactSupport.toSchwartzMap` asks for and what the obligation supplies.
It is written out because the `∞` notation is not in scope here. -/
abbrev diSmoothOrder : WithTop ℕ∞ := (⊤ : ℕ∞)

/-! ## The integrand -/

/-- The integrand `f(t) = η(t/N) e(At + B√t)` of printed pages 256--257. -/
noncomputable def diPoissonIntegrand (N A B : ℝ) (η : ℝ → ℝ) (t : ℝ) : ℂ :=
  (η (t / N) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ((A * t + B * Real.sqrt t : ℝ) : ℂ))

/-- The real phase `t ↦ A t + B √t`. -/
noncomputable def diPoissonPhase (A B : ℝ) (t : ℝ) : ℝ := A * t + B * Real.sqrt t

/-! ## Smoothness -/

/-- The exponential wrapper `x ↦ e(x) = exp(2πi x)` is smooth on `ℝ`. -/
private lemma contDiff_exp_ofReal :
    ContDiff ℝ diSmoothOrder
      (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) := by
  have h1 : ContDiff ℝ diSmoothOrder
      (fun x : ℝ => (2 * Real.pi * Complex.I) * (x : ℂ)) := by
    simpa [smul_eq_mul] using
      (Complex.ofRealCLM.contDiff (n := diSmoothOrder)).const_smul (2 * Real.pi * Complex.I)
  exact Complex.contDiff_exp.comp h1

/-- Away from the origin the phase is smooth, because `√·` is smooth there. -/
private lemma contDiffAt_diPoissonPhase {A B t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ diSmoothOrder (diPoissonPhase A B) t := by
  unfold diPoissonPhase
  exact (contDiffAt_const.mul contDiffAt_id).add
    (contDiffAt_const.mul (Real.contDiffAt_sqrt ht))

/-- Away from the origin the integrand is smooth. -/
private lemma contDiffAt_diPoissonIntegrand_of_ne_zero {N A B : ℝ} {η : ℝ → ℝ}
    (hη : ContDiff ℝ diSmoothOrder η) {t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ diSmoothOrder (diPoissonIntegrand N A B η) t := by
  unfold diPoissonIntegrand
  have hdiv : ContDiffAt ℝ diSmoothOrder (fun s : ℝ => s / N) t :=
    contDiffAt_id.div_const N
  have hcut : ContDiffAt ℝ diSmoothOrder (fun s : ℝ => (η (s / N) : ℂ)) t :=
    (Complex.ofRealCLM.contDiff (n := diSmoothOrder)).contDiffAt.comp t
      (hη.contDiffAt.comp t hdiv)
  have hph : ContDiffAt ℝ diSmoothOrder (diPoissonPhase A B) t :=
    contDiffAt_diPoissonPhase ht
  have hexp : ContDiffAt ℝ diSmoothOrder
      (fun s : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * (diPoissonPhase A B s : ℂ))) t :=
    (contDiff_exp_ofReal.contDiffAt).comp t hph
  exact hcut.mul hexp

/-- At the origin the integrand vanishes on a neighbourhood, hence is smooth there. -/
private lemma contDiffAt_diPoissonIntegrand_zero {N A B : ℝ} {η : ℝ → ℝ}
    (hN : 0 < N)
    (hsupp : ∀ t, η t ≠ 0 → diCutoffSupportLo ≤ t ∧ t ≤ diCutoffSupportHi) :
    ContDiffAt ℝ diSmoothOrder (diPoissonIntegrand N A B η) 0 := by
  have hmem : Set.Iio (N / 2) ∈ nhds (0 : ℝ) := Iio_mem_nhds (by linarith)
  have hzero : (fun _ : ℝ => (0 : ℂ)) =ᶠ[nhds (0 : ℝ)] diPoissonIntegrand N A B η := by
    filter_upwards [hmem] with s hs
    have hlt : s / N < diCutoffSupportLo := by
      rw [diCutoffSupportLo, div_lt_iff₀ hN]
      have : s < N / 2 := hs
      linarith
    have hη0 : η (s / N) = 0 := by
      by_contra hne
      have h1 := (hsupp (s / N) hne).1
      linarith
    simp [diPoissonIntegrand, hη0]
  exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hzero.symm

/-- The integrand is smooth on all of `ℝ`. -/
theorem contDiff_diPoissonIntegrand {N A B : ℝ} {η : ℝ → ℝ} (hN : 0 < N)
    (hsupp : ∀ t, η t ≠ 0 → diCutoffSupportLo ≤ t ∧ t ≤ diCutoffSupportHi)
    (hη : ContDiff ℝ diSmoothOrder η) :
    ContDiff ℝ diSmoothOrder (diPoissonIntegrand N A B η) := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  by_cases ht : t = 0
  · subst ht
    exact contDiffAt_diPoissonIntegrand_zero hN hsupp
  · exact contDiffAt_diPoissonIntegrand_of_ne_zero hη ht

/-! ## Compact support -/

/-- The integrand is supported in `[N/2, 3N]`, hence has compact support. -/
theorem hasCompactSupport_diPoissonIntegrand {N A B : ℝ} {η : ℝ → ℝ} (hN : 0 < N)
    (hsupp : ∀ t, η t ≠ 0 → diCutoffSupportLo ≤ t ∧ t ≤ diCutoffSupportHi) :
    HasCompactSupport (diPoissonIntegrand N A B η) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (K := Set.Icc (N / 2) (3 * N)) isCompact_Icc ?_
  intro t ht
  have hηne : η (t / N) ≠ 0 := by
    intro h0
    apply ht
    simp [diPoissonIntegrand, h0]
  have hs := hsupp (t / N) hηne
  rw [diCutoffSupportLo, diCutoffSupportHi] at hs
  have hlo : N / 2 ≤ t := by
    have h1 : (1 / 2 : ℝ) ≤ t / N := hs.1
    rw [le_div_iff₀ hN] at h1
    linarith
  have hhi : t ≤ 3 * N := by
    have h2 : t / N ≤ 3 := hs.2
    rw [div_le_iff₀ hN] at h2
    linarith
  exact ⟨hlo, hhi⟩

/-! ## The Schwartz function -/

/-- The integrand as a Schwartz function. -/
noncomputable def diPoissonSchwartz (N A B : ℝ) (η : ℝ → ℝ) (hN : 0 < N)
    (hsupp : ∀ t, η t ≠ 0 → diCutoffSupportLo ≤ t ∧ t ≤ diCutoffSupportHi)
    (hη : ContDiff ℝ diSmoothOrder η) : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_diPoissonIntegrand (A := A) (B := B) hN hsupp).toSchwartzMap
    (contDiff_diPoissonIntegrand (A := A) (B := B) hN hsupp hη)

/-- The Schwartz function agrees pointwise with the integrand. -/
theorem diPoissonSchwartz_apply (N A B : ℝ) (η : ℝ → ℝ) (hN : 0 < N)
    (hsupp : ∀ t, η t ≠ 0 → diCutoffSupportLo ≤ t ∧ t ≤ diCutoffSupportHi)
    (hη : ContDiff ℝ diSmoothOrder η) (t : ℝ) :
    diPoissonSchwartz N A B η hN hsupp hη t = diPoissonIntegrand N A B η t := rfl

/-! ## The obligation -/

/-- The pointwise identity matching Mathlib's Fourier integrand with the printed one. -/
private lemma fourierIntegrand_eq {N A B : ℝ} {η : ℝ → ℝ} (t u : ℝ) :
    Complex.exp ((↑(-2 * Real.pi * ⟪t, u⟫) * Complex.I)) •
        diPoissonIntegrand N A B η t =
      (η (t / N) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((A - u) * t + B * Real.sqrt t : ℝ) : ℂ)) := by
  have hinner : ⟪t, u⟫ = t * u := by simp; ring
  rw [hinner, smul_eq_mul]
  unfold diPoissonIntegrand
  have hX : (↑(-2 * Real.pi * (t * u)) * Complex.I) +
      2 * Real.pi * Complex.I * ((A * t + B * Real.sqrt t : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (((A - u) * t + B * Real.sqrt t : ℝ) : ℂ) := by
    push_cast
    ring
  calc
    Complex.exp ((↑(-2 * Real.pi * (t * u)) * Complex.I)) *
        ((η (t / N) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((A * t + B * Real.sqrt t : ℝ) : ℂ)))
      = (η (t / N) : ℂ) *
          (Complex.exp ((↑(-2 * Real.pi * (t * u)) * Complex.I)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((A * t + B * Real.sqrt t : ℝ) : ℂ))) := by ring
    _ = (η (t / N) : ℂ) *
          Complex.exp ((↑(-2 * Real.pi * (t * u)) * Complex.I) +
            2 * Real.pi * Complex.I * ((A * t + B * Real.sqrt t : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
    _ = (η (t / N) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((A - u) * t + B * Real.sqrt t : ℝ) : ℂ)) := by rw [hX]

/-- Poisson summation at `x = 0` for a Schwartz function presented as a plain
function `g`.  This wrapper keeps the Schwartz coercion out of the main proof,
so that no heavy definitional unfolding is needed there. -/
private lemma poisson_at_zero {F : 𝓢(ℝ, ℂ)} {g : ℝ → ℂ} (hF : ∀ t, F t = g t) :
    (∑' n : ℤ, g (n : ℝ)) = ∑' n : ℤ, 𝓕 (g : ℝ → ℂ) n := by
  have hS := SchwartzMap.tsum_eq_tsum_fourier F 0
  have hfe : (F : ℝ → ℂ) = g := funext hF
  have hL : (∑' n : ℤ, F (0 + (n : ℝ))) = ∑' n : ℤ, g (n : ℝ) := by
    congr 1 with n
    rw [zero_add, hF n]
  have hR : (∑' n : ℤ, 𝓕 F n * fourier n ((0 : ℝ) : UnitAddCircle)) =
      ∑' n : ℤ, 𝓕 (g : ℝ → ℂ) n := by
    congr 1 with n
    have hz : ((0 : ℝ) : UnitAddCircle) = 0 := by simp
    rw [hz, fourier_eval_zero, mul_one, SchwartzMap.fourier_coe, hfe]
  rw [hL, hR] at hS
  exact hS

/-- **The Poisson summation obligation of printed pages 256--257 holds.**

It is discharged by Mathlib's Poisson summation formula for Schwartz
functions, whose Fourier transform uses the paper's minus convention.

The two `Summable` hypotheses of the obligation are not used: Mathlib's
`SchwartzMap.tsum_eq_tsum_fourier` is an unconditional identity of `tsum`s, so
the equality proved here is slightly stronger than the obligation asks for.
The bound `|η t| ≤ 1` is not used either; only `0 < N`, the support
hypothesis and `C^∞` smoothness of `η` enter. -/
theorem diPoissonSummationObligation_holds : diPoissonSummationObligation := by
  intro N A B η hN _hbound hsupp hη _hs1 _hs2
  have hF : ∀ t, diPoissonSchwartz N A B η hN hsupp hη t =
      diPoissonIntegrand N A B η t :=
    diPoissonSchwartz_apply N A B η hN hsupp hη
  have hP := poisson_at_zero hF
  have hLHS : (∑' n : ℤ, diPoissonIntegrand N A B η (n : ℝ)) =
      ∑' n : ℤ, (η ((n : ℝ) / N) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((A * (n : ℝ) + B * Real.sqrt (n : ℝ) : ℝ) : ℂ)) := by
    refine tsum_congr fun n => rfl
  have hRHS : (∑' u : ℤ, 𝓕 (diPoissonIntegrand N A B η : ℝ → ℂ) u) =
      ∑' u : ℤ, ∫ t : ℝ, (η (t / N) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((A - (u : ℝ)) * t + B * Real.sqrt t : ℝ) : ℂ)) := by
    congr 1 with u
    rw [Real.fourier_eq']
    refine congrArg (fun g : ℝ → ℂ => ∫ t : ℝ, g t) ?_
    funext t
    exact fourierIntegrand_eq t (u : ℝ)
  rw [hLHS, hRHS] at hP
  exact hP

end GoldbachCircleToolkit
