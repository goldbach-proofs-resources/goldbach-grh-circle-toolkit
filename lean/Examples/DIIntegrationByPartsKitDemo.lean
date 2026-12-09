import GoldbachCircleToolkit.DIIntegrationByPartsKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit
open GoldbachCircleToolkit.DIProposition3Oscillatory
open MeasureTheory intervalIntegral

/-- The repeated integration-by-parts obligation of printed pages 256--257,
discharged by the substitution `t = N s²`, an interval widening, and the
real-valued recursion `g_{k+1} = −(g_k ρ)'`. -/
theorem diIntegrationByPartsDemo :
    GoldbachCircleToolkit.DIProposition3Oscillatory.diIntegrationByPartsObligation :=
  GoldbachCircleToolkit.diIntegrationByPartsObligation_holds

/-- The single integration-by-parts step, in `ContDiffAt` form on the interval.
No global smoothness of `ρ` is assumed, because `ρ` has a pole at `s = −μ`. -/
theorem diIbpStepDemo {a b : ℝ} {g ρ Ψ : ℝ → ℝ}
    (hg : ∀ s ∈ Set.uIcc a b, ContDiffAt ℝ GoldbachCircleToolkit.diIbpSmoothOrder g s)
    (hρ : ∀ s ∈ Set.uIcc a b, ContDiffAt ℝ GoldbachCircleToolkit.diIbpSmoothOrder ρ s)
    (hΨ : ∀ s ∈ Set.uIcc a b, ContDiffAt ℝ GoldbachCircleToolkit.diIbpSmoothOrder Ψ s)
    (hinv : ∀ s ∈ Set.uIcc a b, ρ s * deriv Ψ s = 1)
    (ha : g a = 0) (hb : g b = 0) :
    (∫ s in a..b, ((g s : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (Ψ s : ℂ))) =
      (1 / (2 * Real.pi * Complex.I)) *
        ∫ s in a..b, (((-deriv (fun s => g s * ρ s) s) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (Ψ s : ℂ)) :=
  GoldbachCircleToolkit.diIbp_step hg hρ hΨ hinv ha hb

/-- The interval estimate is uniform in `N`, `ω`, `B` and `c`: the constant `K`
is chosen **before** them, which is the shape the obligation requires. -/
theorem diIbpIntervalBoundUniformDemo {θ : ℝ} {η : ℝ → ℝ}
    (hθ0 : 0 < θ) (hθ : θ < (2 + Real.sqrt 2) / 2)
    (hη : ContDiff ℝ GoldbachCircleToolkit.diIbpSmoothOrder η)
    (hsupp : ∀ t, η t ≠ 0 → diCutoffSupportLo ≤ t ∧ t ≤ diCutoffSupportHi)
    (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N ω B c : ℝ), 0 < N → 0 < c → 1 / c ≤ |ω| →
      |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c →
      ‖∫ s in GoldbachCircleToolkit.diIbpLo θ..GoldbachCircleToolkit.diIbpHi θ,
          ((GoldbachCircleToolkit.diIbpAmp N η s : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I *
              (GoldbachCircleToolkit.diIbpPhase N ω B s : ℂ))‖ ≤
        K * N * (N * |ω|)⁻¹ ^ p :=
  GoldbachCircleToolkit.diIbp_interval_bound_uniform hθ0 hθ hη hsupp p

/-- A **definitional-equality witness**, not a mathematical statement: the
smoothness order supplied by the obligation is exactly `diIbpSmoothOrder`, the
finite top of `ℕ∞`, so no downgrade is needed.  The proof term is `hη` itself,
which type-checks only because the two `ContDiff` orders are definitionally
equal. -/
theorem diIbpObligationOrderDemo {η : ℝ → ℝ}
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) :
    ContDiff ℝ GoldbachCircleToolkit.diIbpSmoothOrder η :=
  hη

end GoldbachCircleToolkitExamples
