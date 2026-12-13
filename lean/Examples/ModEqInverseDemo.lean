/-
Copyright (c) 2026 wangyekai871242120-ai. Released under the Apache 2.0 license.
-/
import GoldbachCircleToolkit.ModEqInverse

open GoldbachCircleToolkit.ModEqInverse

namespace GoldbachCircleToolkitExamples

/-- Inverse demo: `3` is coprime to `7`, so some `u` has `u * 3 ≡ 1 [MOD 7]` (namely `u = 5`). -/
theorem modEqInverseExistsDemo : ∃ u : ℕ, Nat.ModEq 7 (u * 3) 1 :=
  inv_exists (x := 3) (n := 7) (by norm_num) (by norm_num)

/-- Cancellation demo: from `9 ≡ 30 [MOD 7]` and `Nat.Coprime 3 7`, cancel the `3`. -/
theorem modEqInverseCancelDemo : Nat.ModEq 7 3 10 :=
  modEq_cancel (m := 3) (x := 3) (y := 10) (n := 7)
    (by norm_num) (by norm_num) (by decide)

/-- Lifting demo: `3 ≡ 10 [MOD 7]` upgrades to `15 ≡ 50 [MOD 35]`. -/
theorem modEqInverseLiftDemo : Nat.ModEq 35 (5 * 3) (5 * 10) :=
  modEq_mul_lift (c := 7) (p := 5) (X := 3) (Y := 10) (by decide)

end GoldbachCircleToolkitExamples