/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.SignedMomentTailKit

namespace GoldbachCircleToolkit.SignedMomentTail
open MeasureTheory

/-- A fixed projection with positive excess forces a lower bound on the combined
moment cost of every splitting of the response. -/
theorem splitCostDemo {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T D B : ℝ} (w : ℂ) (hw : ‖w‖ ≤ 1) (R U L : X → ℂ) (hR : ∀ x, R x = U x + L x)
    (ht : 0 < T) (hs : MeasurableSet {x | T ≤ ‖R x‖})
    (hu : Integrable (fun x => ‖U x‖) μ) (hl : Integrable (fun x => ‖L x‖ ^ 2) μ)
    (hr : Integrable (fun x => (w * R x).re) μ)
    (h2 : Integrable (fun x => (w * R x).re ^ 2) μ)
    (hm : MeasurableSet {x | T < (w * R x).re})
    (hd : D ≤ ∫ x, (w * R x).re ∂μ) (hb : (∫ x, (w * R x).re ^ 2 ∂μ) ≤ B)
    (hgap : T * μ.real Set.univ ≤ D) :
    (D - T * μ.real Set.univ) ^ 2 ≤
      B * (2 / T * (∫ x, ‖U x‖ ∂μ) + 1 / T ^ 2 * ∫ x, ‖L x‖ ^ 2 ∂μ) := by
  have hp : 0 ≤ B := (integral_nonneg fun _ => sq_nonneg _).trans hb
  refine (tail_bound hr h2 hm ht.le hd hb hgap).trans (mul_le_mul_of_nonneg_left
    ((measureReal_mono ?_).trans (upper hR ht hs hu hl le_rfl le_rfl)) hp)
  intro x hx
  have h : T < (w * R x).re := hx
  have h' := h.le.trans (Complex.re_le_norm _)
  rw [norm_mul] at h'
  exact h'.trans (mul_le_of_le_one_left (norm_nonneg _) hw)

end GoldbachCircleToolkit.SignedMomentTail
