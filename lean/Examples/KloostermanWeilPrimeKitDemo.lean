import Mathlib
import GoldbachCircleToolkit.KloostermanWeilPrimeKit

open GoldbachCircleToolkit
open GoldbachCircleToolkit.KloostermanWeilPrime

/-- End-to-end worked example of `KloostermanWeilPrimeKit`: unconditional prime-modulus
    Weil bound `‖S(1, 3; 17)‖ <= 2 * sqrt 17`. -/
theorem kloostermanWeilPrimeKitDemo :
    ‖kloostermanSum (1 : ZMod 17) (3 : ZMod 17)‖ ≤ 2 * Real.sqrt (17 : ℝ) := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact kloostermanSum_weil_bound_prime (p := 17) (by decide) (by decide)

/-- General invocation for arbitrary prime `p` and nonzero frequencies `a, b : ZMod p`. -/
theorem kloostermanWeilPrimeKitDemoGeneral {p : ℕ} [Fact p.Prime]
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖kloostermanSum a b‖ ≤ 2 * Real.sqrt (p : ℝ) :=
  kloostermanSum_weil_bound_prime ha hb
