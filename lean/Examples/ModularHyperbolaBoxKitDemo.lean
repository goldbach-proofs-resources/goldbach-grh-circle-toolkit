import GoldbachCircleToolkit.ModularHyperbolaBoxKit

/-!
# Worked examples for ModularHyperbolaBoxKit

SPDX-License-Identifier: Apache-2.0
-/

open GoldbachCircleToolkit.ModularHyperbolaBox

namespace GoldbachCircleToolkit.Examples.ModularHyperbolaBoxDemo

private theorem squarefree_two_mul_three : Squarefree (2 * 3) :=
  Nat.squarefree_mul_iff.mpr ⟨by decide, Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩

/-- Rectangle count bound on the squarefree modulus `q = 6`. -/
theorem mod6_rectangle_demo (a b m n : ℕ) :
    |(rectCount (1 : (ZMod 6)ˣ) a b m n : ℝ) - (m : ℝ) * n * Nat.totient 6 / (6 : ℝ) ^ 2| ≤
      hyperFactor 6 * modeWeight 6 * ((Nat.log 2 6 : ℝ) + 2 + ((m : ℝ) + n) / 6) :=
  rectangle_count squarefree_two_mul_three 1 a b m n

/-- Divisibility-scaled modular hyperbola box count on `a = 2, r = 3, u = 5, v = 7`. -/
theorem mod6_scaled_box_demo (C N : ℕ) :
    |(scaledCount (1 : (ZMod (2 * 3))ˣ) C (2 * C) 0 (N / C) 5 7 : ℝ) -
      (C : ℝ) * (N / C : ℕ) * ((Nat.totient 2 : ℝ) / 2 ^ 2) *
        ((Nat.totient 3 : ℝ) / ((3 : ℝ) ^ 2 * 5 * 7))| ≤
      boxError (2 * 3) (2 * C) (N / C) :=
  sieve_box 2 3 squarefree_two_mul_three 1 C N 5 7 (by decide) (by decide) (by decide)

end GoldbachCircleToolkit.Examples.ModularHyperbolaBoxDemo
