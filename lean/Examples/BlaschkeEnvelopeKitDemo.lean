/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.BlaschkeEnvelopeKit



/-! A majorant can be integrated on the actual tail set. -/
namespace GoldbachCircleToolkit.BlaschkeBound.Example
open MeasureTheory Set

/-- Uniform exponential tail bound for all positive lengths. -/
theorem ternary_tail (L : ℕ) (hL : 1 ≤ L) :
    (volume.restrict (Ioc (0 : ℝ) 1)).real {x | 1 / 2 ≤ family 3 L x} ≤
      1339 / 2 * Real.exp (-(0.1114360645636 * (L : ℝ))) := by
  obtain ⟨P, hP, hp, ht, hmean⟩ := all_lengths L hL
  let A := {x | 1 / 2 ≤ family 3 L x}
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have ha : MeasurableSet A :=
    measurableSet_le measurable_const (family_cost (b := 3) (by decide) hL).continuous.measurable
  have hi : Integrable (fun _ : ℝ => (1 : ℝ)) μ := by
    have : IsFiniteMeasure μ := by unfold μ; infer_instance
    exact integrable_const _
  have bound : A.indicator (fun _ => (1 : ℝ)) ≤ P := by
    intro x
    by_cases hx : x ∈ A
    · simpa only [Set.indicator_of_mem hx] using ht x hx
    · simpa only [Set.indicator_of_notMem hx] using hp x
  have h := integral_mono (hi.indicator ha) hP.continuous.integrableOn_Ioc bound
  rw [integral_indicator ha, setIntegral_const, smul_eq_mul, mul_one] at h
  exact h.trans hmean

end GoldbachCircleToolkit.BlaschkeBound.Example
