/-
Copyright (c) 2026 heyishengrou. Released under Apache-2.0.
Original development with OpenAI GPT-6 in Codex.
-/
import GoldbachCircleToolkit.IntegerIntervalUnionKit

namespace GoldbachCircleToolkit.IntegerIntervalUnionDemo

open IntegerIntervalUnion

/-- A repeated start and gaps of sizes 3 and 12. At width 3 the first
two distinct intervals touch. At width 4 they overlap in one integer. -/
theorem integerIntervalUnionDemo (w : ℕ) :
    (covered ([-5, -2, -2, 10] : List ℤ).toFinset w).card =
      w + min w 3 + min w 12 := by
  rw [card_of_pairwise _ w (by decide)]
  change w + (min w 3 + (min w 0 + (min w 12 + 0))) = _
  simp [Nat.add_assoc]

/-- Once widening by one adds only one integer, the same holds at every
larger width. The lower bound needs a nonempty set of starts. -/
theorem unit_growth_persists {s : Finset ℤ} (hs : s.Nonempty) {u v : ℕ} (h : u ≤ v)
    (hu : (covered s (u+1)).card = (covered s u).card + 1) :
    (covered s (v+1)).card = (covered s v).card + 1 := by
  have upper := marginal_antitone s h
  have lower := card_succ s v
  rw [ite_eq_right hs.ne_empty] at lower
  dsimp only at upper
  omega

end GoldbachCircleToolkit.IntegerIntervalUnionDemo
