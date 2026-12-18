/-
Copyright (c) 2026 msqiqi10. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked drop-in example for `GoldbachCircleToolkit.LinnikK6WheelTailKit`
(migrated from `lean/Examples.lean` in PR #122 per `docs/tooling/DROPIN_SHARDING.md`).
-/
import GoldbachCircleToolkit.LinnikK6WheelTailKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.LinnikK6WheelTail in
/-- K=6 full-modulus wheel-tail and mod-3 cube-root orbit bridge (`LinnikK6WheelTailKit`):
for any complex orbit coordinates `(x, y)` and wheel modulus `M = 15 = 3 * 5` with `h = 6`,
combines the exact real Ramanujan wheel Euler product, the closed-form quartic mod-3 orbit
moment `D_4(x, y)`, and the Cauchy-Schwarz fifth-moment bridge `D_5(x, y) ≤ √(D_4(x, y) * D_6(x, y))`. -/
theorem linnikK6WheelTailDemo (x y : ℂ) :
    (∑ q ∈ (15 : ℕ).divisors, (wheelRamanujanSum q 6).re / ((Nat.totient q : ℝ) ^ 2) =
      ((15 : ℝ) / ((Nat.totient 15 : ℝ) ^ 2)) *
        ∏ p ∈ (15 : ℕ).primeFactors, ((p : ℝ) - 2 + if (p : ℤ) ∣ 6 then 1 else 0)) ∧
    orbitMoment 4 x y =
      (3 / 4 : ℝ) * (‖x + y‖ ^ 4 + ‖x‖ ^ 4 + 4 * ‖x‖ ^ 2 * ‖y‖ ^ 2 + ‖y‖ ^ 4) ∧
    orbitMoment 5 x y ≤ Real.sqrt (orbitMoment 4 x y * orbitMoment 6 x y) := by
  have h15 : Squarefree (15 : ℕ) := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num]
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr
      ⟨(by decide : Nat.Prime 3).squarefree, (by decide : Nat.Prime 5).squarefree⟩
  exact ⟨wheel_ramanujan_sum_re_eq h15 6, orbitMoment_four_eq x y, orbitMoment_five_le_sqrt x y⟩

end GoldbachCircleToolkitExamples
