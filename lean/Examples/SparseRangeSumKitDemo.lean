/-
Copyright (c) 2026 PrussianBlueCN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import GoldbachCircleToolkit.SparseRangeSumKit

/-!
# A sparse square-root bound

Only multiples of three contribute. Split the interval at eight, check each
piece with integers, then combine the receipts and deduce a real inequality.
The example also checks several malformed certificates.
-/

open Finset GoldbachCircleToolkit.SparseRangeSum

namespace GoldbachCircleToolkitExamples.SparseRangeSum

def marked (i : ℕ) : Bool := decide (3 ∣ i)

def upperRoot (i b : ℕ) : Option ℕ := if i ≤ b ^ 2 then some b else none

def leftRows : List (ℕ × ℕ) := [(0, 0), (3, 2), (6, 3)]
def rightRows : List (ℕ × ℕ) := [(9, 3), (12, 4), (15, 4)]

theorem left_ok : scan marked upperRoot 0 8 leftRows = some 5 := by
  decide +kernel

theorem right_ok : scan marked upperRoot 8 8 rightRows = some 11 := by
  decide +kernel

theorem combined_ok : scan marked upperRoot 0 16 (leftRows ++ rightRows) = some 16 :=
  scan_append left_ok right_ok

/-- The row at zero is compulsory even though it adds nothing to the sum. -/
theorem missing_zero : scan marked upperRoot 0 8 [(3, 2), (6, 3)] = none := by
  decide +kernel

/-- Wrong order, duplicate, wrong witness, inactive key and trailing row. -/
theorem malformed :
    scan marked upperRoot 0 8 [(0, 0), (6, 3), (3, 2)] = none ∧
    scan marked upperRoot 0 8 [(0, 0), (0, 0), (3, 2), (6, 3)] = none ∧
    scan marked upperRoot 0 8 [(0, 0), (3, 1), (6, 3)] = none ∧
    scan marked upperRoot 0 8 [(0, 0), (1, 1), (3, 2), (6, 3)] = none ∧
    scan marked upperRoot 0 8 (leftRows ++ [(9, 3)]) = none := by
  decide +kernel

theorem sqrtSumLeDemo :
    (∑ i ∈ Ico (0 : ℕ) 16, if 3 ∣ i then Real.sqrt i else 0) ≤ 16 := by
  have hs (i w v : ℕ) (_ : marked i = true) (hv : upperRoot i w = some v) :
      Real.sqrt i ≤ Nat.castAddMonoidHom ℝ v := by
    unfold upperRoot at hv
    split at hv
    next h =>
      have hw := Option.some.inj hv
      subst v
      change Real.sqrt i ≤ (w : ℝ)
      exact (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by exact_mod_cast h⟩)
    next => contradiction
  simpa [marked] using
    sum_le_of_scan (Nat.castAddMonoidHom ℝ) (fun i => Real.sqrt i) hs combined_ok

end GoldbachCircleToolkitExamples.SparseRangeSum
