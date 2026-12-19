/-
Copyright (c) 2026 zhaojianqing93. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.DiscreteMomentAndCarryDecoherenceKit

open scoped BigOperators
open GoldbachCircleToolkit.DiscreteMomentAndCarryDecoherence

namespace GoldbachCircleToolkitExamples

/-- Discrete Dawson–Sankoff improves over Cauchy–Schwarz at `μ = 2, ν = 5`. -/
theorem discreteMomentAndCarryDemo_dsDominatesCs :
    let k := Nat.floor ((5 : ℝ) / 2)
    1 ≤ k ∧
      (2 : ℝ) ^ 2 / 5 ≤ dsLower 2 5 k ∧
      dsLower 2 5 k - (2 : ℝ) ^ 2 / 5 ≤ (2 : ℝ) ^ 2 / (4 * (k : ℝ) * ((k : ℝ) + 1) * 5) :=
  dawson_sankoff_dominates_cs (by norm_num) (by norm_num)

/-- Reverse 2-adic carry characterization on a concrete shift. -/
theorem discreteMomentAndCarryDemo_reverseCarry (p a : ℕ) :
    carryLength p a = reverseCarryLength (p + 2 ^ (a + 1)) a :=
  carry_length_reverse_eq_padic_val p a

/-- Coprimality of `r - 2^j` with `315 = 3² · 5 · 7` agrees with its radical `rad(315)`. -/
theorem discreteMomentAndCarryDemo_radInvariant (r : ℤ) (j : ℕ) :
    Int.gcd (r - (2 : ℤ) ^ j) (315 : ℤ) = 1 ↔
      Int.gcd (r - (2 : ℤ) ^ j) (natRad 315 : ℤ) = 1 :=
  mod_coprime_shift_rad_invariant (by decide : 0 < 315) r j

end GoldbachCircleToolkitExamples
