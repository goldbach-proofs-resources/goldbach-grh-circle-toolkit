/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.RationalFiberLoadKit

namespace GoldbachCircleToolkit.RationalFiberLoad

open Finset

variable {H : Type*} [SeminormedAddCommGroup H]

/-- Two edges sharing a row and a column have squared cost four. -/
theorem repeatedEdgesDemo (F : Bool → H) (x : ℝ) (hF : ∀ e, ‖F e‖ ≤ x) :
    ‖∑ e, F e‖ ^ 2 ≤ 4 * x ^ 2 := by
  have q := VectorEnvelope.bound (fun _ : Bool => ()) (fun _ => ()) (fun _ => 1)
    (fun _ => x) F (by simpa using hF) (fun _ => 1) 4
    (fun _ => zero_lt_one) (fun _ => zero_lt_one)
    (by intro t; norm_num [EdgePrice.y, Fintype.sum_bool])
  simpa using q

/-- The test vector with constant value one attains the bound on two unit edges. -/
theorem equalEdgesDemo :
    (∑ _b : Unit, (∑ _e : Bool, (1 : ℝ)) ^ 2) =
      4 * ∑ _t : Unit, (1 : ℝ) ^ 2 := by
  have h := EdgePrice.attained (fun _ : Bool => ()) (fun _ => ())
    (fun _ => 1) (fun _ => 1) 4 (by intro t; norm_num [EdgePrice.y, Fintype.sum_bool])
  simpa using h

end GoldbachCircleToolkit.RationalFiberLoad
