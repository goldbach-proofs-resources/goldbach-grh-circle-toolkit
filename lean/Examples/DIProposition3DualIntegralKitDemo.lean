import GoldbachCircleToolkit.DIProposition3DualIntegralKit

/-!
# Worked example for `DIProposition3DualIntegralKit`

Concrete instances of the interval and phase lemmas, and of the algebraic half of the
printed `u = A` line.  The module proves the two printed estimates of Deshouillers--Iwaniec
p.257 for the frequency `u = A`, where the linear part of the phase cancels:
`f̂(A) ≪ |B|⁻¹ N^{1/2}` and the trivial estimate `f̂(A) ≪ N`.  Those two estimates are
stated for an arbitrary cutoff satisfying the module's smoothness and support hypotheses,
so they are not instantiated here.  Neither is the printed line of (1.27); this module is
an input to that chain, not a proof of it.
-/

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.DIProposition3DualIntegral
open GoldbachCircleToolkit.DIProposition3Oscillatory

/-- `diDualLo_le_hi` at `a = 1`: the widened `s`-interval is non-empty. -/
theorem diDualLo_le_hiDemo : diDualLo 1 ≤ diDualHi :=
  diDualLo_le_hi (a := 1) (by unfold diCutoffSupportHi; norm_num)

/-- `diDualRho_mul_deriv_phase` at `N = 1`, `B = 1`, `s = 0`: the constant inverse
derivative really inverts the derivative of the `ω = 0` phase. -/
theorem diDualRho_mul_deriv_phaseDemo :
    diDualRho 1 1 0 * deriv (diDualPhase 1 1) 0 = 1 :=
  diDualRho_mul_deriv_phase (N := 1) (B := 1) (by norm_num) (by norm_num) 0

/-- `diDual_inv_freq_le` at `N = 1`, `c = 1`, `θ = 1`, `m₁ = 2`, `m₂ = 1/2`: the printed
factor `|B|⁻¹ √N` is at most `√2 · c · N / (θ |m₁ − m₂|)` in a concrete case. -/
theorem diDual_inv_freq_leDemo :
    |(2 * (Real.sqrt 2 - Real.sqrt (1 / 2)) * 1 / 1 : ℝ)|⁻¹ * Real.sqrt 1 ≤
      Real.sqrt 2 * 1 * 1 / (1 * |(2 : ℝ) - 1 / 2|) :=
  diDual_inv_freq_le (N := 1) (c := 1) (θ := 1) (m₁ := 2) (m₂ := 1 / 2)
    (B := 2 * (Real.sqrt 2 - Real.sqrt (1 / 2 : ℝ)) * 1 / 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) rfl

end GoldbachCircleToolkitExamples
