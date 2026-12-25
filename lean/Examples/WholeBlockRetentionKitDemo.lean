/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.WholeBlockRetentionKit

/-!
# Rounding with no spare dimensions
-/

namespace GoldbachCircleToolkit.WholeBlockRetention

open Finset

/-- With no expansion the factor H + 1 works for every fractional allocation. -/
theorem noExpansionDemo {I : Type*} [Fintype I] [DecidableEq I]
    {d : I → ℕ} {x v : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hd : ∀ i, x i ≤ d i)
    (hv : ∀ i, 0 ≤ v i) {H : ℕ} (hH : ∑ i, x i ≤ H) :
    ∃ s : Finset I, ∑ i ∈ s, d i ≤ H ∧
      ∑ i ∈ univ \ s, (d i : ℝ) * v i ≤
        ((H : ℝ) + 1) * ∑ i, ((d i : ℝ) - x i) * v i := by
  simpa using integer_budget hx hd hv hH 0

end GoldbachCircleToolkit.WholeBlockRetention
