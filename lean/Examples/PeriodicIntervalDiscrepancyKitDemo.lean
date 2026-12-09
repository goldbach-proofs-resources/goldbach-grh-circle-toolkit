import GoldbachCircleToolkit.PeriodicIntervalDiscrepancyKit

namespace GoldbachCircleToolkit.PeriodicIntervalExamples

open PeriodicInterval

/-- The first two residues modulo five form a consecutive marked block. -/
private theorem periodicMarks : Function.Periodic (fun n : ℕ => Nat.mod n 5 < 2) 5 := by
  intro n
  have hm : Nat.mod (n+5) 5 = Nat.mod n 5 := Nat.add_mod_right n 5
  change (Nat.mod (n+5) 5 < 2) = (Nat.mod n 5 < 2)
  rw [hm]

/-- The error bound applies at every starting position and at every length. -/
theorem twoOfFive (a X : ℕ) :
    |(countOn (fun n : ℕ => Nat.mod n 5 < 2) a X : ℝ) - (X:ℝ)*2/5| ≤ 6/5 := by
  have h := sharp_interval_discrepancy _ (by decide : 0 < 5) periodicMarks a X
  have hmarks : Nat.count (fun n : ℕ => Nat.mod n 5 < 2) 5 = 2 := by decide
  rw [hmarks] at h
  norm_num at h ⊢
  linarith only [h]

/-- An interval crossing complete periods and a partial period attains equality. -/
theorem twoOfFiveEquality :
    |(countOn (fun n : ℕ => Nat.mod n 5 < 2) 5 12 : ℝ) - (12:ℝ)*2/5| = 6/5 := by
  have h : countOn (fun n : ℕ => Nat.mod n 5 < 2) 5 12 = 6 := by decide
  rw [h]
  norm_num

end GoldbachCircleToolkit.PeriodicIntervalExamples
