import GoldbachCircleToolkit.DIPoissonSummationKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit
open GoldbachCircleToolkit.DIProposition3Oscillatory

/-- The Poisson summation obligation of printed pages 256--257, discharged by
Mathlib's Poisson summation formula for Schwartz functions. -/
theorem diPoissonSummationDemo :
    GoldbachCircleToolkit.DIProposition3Oscillatory.diPoissonSummationObligation :=
  GoldbachCircleToolkit.diPoissonSummationObligation_holds

/-- The integrand `η(t/N) e(At + B√t)` is smooth on all of `ℝ`, including at
the origin, where the cutoff kills it on a neighbourhood. -/
theorem diPoissonIntegrandSmoothDemo {N A B : ℝ} {η : ℝ → ℝ} (hN : 0 < N)
    (hsupp : ∀ t, η t ≠ 0 → diCutoffSupportLo ≤ t ∧ t ≤ diCutoffSupportHi)
    (hη : ContDiff ℝ GoldbachCircleToolkit.diSmoothOrder η) :
    ContDiff ℝ GoldbachCircleToolkit.diSmoothOrder
      (GoldbachCircleToolkit.diPoissonIntegrand N A B η) :=
  GoldbachCircleToolkit.contDiff_diPoissonIntegrand hN hsupp hη

/-- The smoothness order supplied by the obligation is exactly `diSmoothOrder`,
the order `HasCompactSupport.toSchwartzMap` asks for; no downgrade is needed. -/
theorem diPoissonObligationOrderDemo {η : ℝ → ℝ}
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) :
    ContDiff ℝ GoldbachCircleToolkit.diSmoothOrder η :=
  hη

/-- The integrand is supported in `[N/2, 3N]`. -/
theorem diPoissonIntegrandCompactSupportDemo {N A B : ℝ} {η : ℝ → ℝ} (hN : 0 < N)
    (hsupp : ∀ t, η t ≠ 0 → diCutoffSupportLo ≤ t ∧ t ≤ diCutoffSupportHi) :
    HasCompactSupport (GoldbachCircleToolkit.diPoissonIntegrand N A B η) :=
  GoldbachCircleToolkit.hasCompactSupport_diPoissonIntegrand (A := A) (B := B) hN hsupp

end GoldbachCircleToolkitExamples
