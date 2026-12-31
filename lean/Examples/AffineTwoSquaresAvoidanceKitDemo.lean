/-
Copyright (c) 2026 JHFYZ. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Consecutive gaps in the sequence of sums of two squares.
-/
import GoldbachCircleToolkit.AffineTwoSquaresAvoidanceKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.AffineTwoSquares

/-- Arbitrarily far along any given arithmetic progression we can start a
block of length L containing no sum of two squares. -/
theorem twoSquaresGapDemo (L B t : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ n : ℕ, B < n ∧ n ≡ t [MOD m] ∧
      ∀ j < L, ∀ x y : ℕ, n + j ≠ x ^ 2 + y ^ 2 := by
  obtain ⟨M, r, hM, _, h⟩ := exists_avoiding_subprogression
    (Finset.range L) (fun _ => 1) id (fun _ => 0) (by simp) hm t
  let n := r + (B + 1) * M
  have hn : n ≡ r [MOD M] := by simp [n]
  obtain ⟨ht, hb⟩ := h n hn
  have hB := Nat.le_mul_of_pos_right (B + 1) hM
  refine ⟨n, by unfold n; omega, ht, ?_⟩
  intro j hj x y
  simpa using hb j (Finset.mem_range.mpr hj) x y

end GoldbachCircleToolkitExamples
