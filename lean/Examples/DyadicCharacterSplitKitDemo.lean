import GoldbachCircleToolkit.DyadicCharacterSplitKit

open Finset ZMod GoldbachCircleToolkit.DyadicCharacterSplit

/-- The four-to-eight lift for the class one modulo four. -/
example (S : Finset ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ S, if n % 4 = 1 ∧ n % 8 = 1 then w n else 0) =
      ((∑ n ∈ S, if n % 4 = 1 then w n else 0) +
        (∑ n ∈ S, if n % 4 = 1 then w n * (χ₈ n : ℝ) else 0)) / 2 := by
  have hodd (n : ℕ) : (n % 4 = 1 ∧ n % 2 = 1) ↔ n % 4 = 1 := by omega
  have hclass (n : ℕ) : (n % 4 = 1 ∧ n % 2 = 1 ∧ n % 8 = 1) ↔
      n % 4 = 1 ∧ n % 8 = 1 := by omega
  have hchar : χ₈ (1 : ℕ) = 1 := by decide
  simpa [hodd, hclass, hchar] using eight_split 1 1 S odd_one odd_one w
