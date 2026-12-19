/-
Copyright (c) 2026 wufanghan703-commits. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.BenderTools

open Polynomial

namespace GoldbachCircleToolkitExamples

/-- The `n = 2` slice of Bender's theorem: `Q = 0` works. -/
theorem benderToolsDemo :
    ∃ Q : ℕ, ∀ q : ℕ, Q < q → Nat.Prime q → q ≠ 2 →
      ∀ f : Polynomial (ZMod q), f.Monic → f.natDegree = 2 →
        ∃ g h : Polynomial (ZMod q), g.Monic ∧ Irreducible g ∧ g.natDegree = 2 ∧
          h.Monic ∧ Irreducible h ∧ h.natDegree = 1 ∧ f = g + h :=
  GoldbachCircleToolkit.BenderN2.bender_two_statement

/-- The `n = 3`, `q ≡ 1 (mod 3)` slice. -/
theorem benderThreeDemo {q : ℕ} [Fact q.Prime] (hq : 11 ≤ q) (h3 : 3 ∣ q - 1)
    (a b c : ZMod q) :
    ∃ g h : Polynomial (ZMod q), g.Monic ∧ Irreducible g ∧ g.natDegree = 3 ∧
      h.Monic ∧ Irreducible h ∧ h.natDegree = 2 ∧
      X ^ 3 + C a * X ^ 2 + C b * X + C c = g + h :=
  GoldbachCircleToolkit.bender_three_q1 hq h3 a b c

end GoldbachCircleToolkitExamples
