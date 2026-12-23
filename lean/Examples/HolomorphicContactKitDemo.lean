/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.HolomorphicContactKit

/-!
# Contact with a scalar leading block

The leading block is `1 + w`. Its inverse contributes the rational term
`w ^ 2 • ((1 + w)⁻¹ • c)` to a Schur complement. A local maximum for a touching
potential gives a bound on the linear coefficient for a unit input direction.
-/

open Filter Topology

namespace GoldbachCircleToolkit.HolomorphicContact

/-- The pole at `-1` does not affect the estimate at zero. -/
theorem scalarBlockDemo {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b c : H) {P : ℂ → ℝ} {z s : ℝ}
    (hlower : ∀ᶠ w in 𝓝 (0 : ℂ),
      z * Real.log (‖1 + w‖ ^ 2) + ‖a + w • b - w ^ 2 • ((1 + w)⁻¹ • c)‖ ^ 2 ≤ P w)
    (heq : P 0 = ‖a‖ ^ 2)
    (hmax : IsLocalMax (fun w : ℂ => P w - s * ‖w‖ ^ 2) 0) :
    ‖b‖ ^ 2 ≤ s := by
  have hd : AnalyticAt ℂ (fun w : ℂ => 1 + w) 0 := analyticAt_const.add analyticAt_id
  have hn : (1 : ℂ) + 0 ≠ 0 := by simp
  have hR : AnalyticAt ℂ (fun w : ℂ => (1 + w)⁻¹ • c) 0 :=
    (hd.inv hn).smul analyticAt_const
  have h := norm_sq_le_of_log_contact (a := a) (b := b) (z := z) (k := 0)
    (x := (0 : ℂ)) (y := (1 : ℂ)) (s := s) (P := P) hd hn hR
    (by simpa using hlower) (by simpa using heq) (by simpa using hmax)
  simpa using h

end GoldbachCircleToolkit.HolomorphicContact
