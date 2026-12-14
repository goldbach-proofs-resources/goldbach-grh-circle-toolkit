import GoldbachCircleToolkit.ResidueClassCountKit

/-!
# End-to-end demo for `ResidueClassCountKit`

The kit is read on two small cases.

* The predicate `n ≡ 1 (mod 4)` has period 4; among `0, …, 99` it holds 25 times.
* Modulo 3, the ten integers `7, …, 16` meet the two nonzero classes seven times.  The exact
  formula of the kit gives the same seven, and the two discrepancy bounds are read off.
-/

namespace GoldbachCircleToolkit.ResidueClassCountDemo

open Finset ResidueClassCount

/-- `n ≡ 1 (mod 4)` has period 4. -/
theorem residueClassCountDemo_periodic : Function.Periodic (fun n : ℕ => n % 4 = 1) 4 := by
  intro n
  simp only []
  rw [Nat.add_mod_right]

/-- 100 is 25 whole periods and nothing else. -/
theorem residueClassCountDemo_split :
    Nat.count (fun n : ℕ => n % 4 = 1) 100 =
      (100 / 4) * Nat.count (fun n : ℕ => n % 4 = 1) 4 +
        Nat.count (fun n : ℕ => n % 4 = 1) (100 % 4) :=
  count_div_add_mod_of_periodic residueClassCountDemo_periodic 100

/-- One period holds one solution, so the count is 25. -/
theorem residueClassCountDemo_count : Nat.count (fun n : ℕ => n % 4 = 1) 100 = 25 := by
  rw [residueClassCountDemo_split]
  decide

/-- Counted directly: seven of the ten integers lie in the classes 1 and 2 modulo 3. -/
theorem residueClassCountDemo_direct :
    ((Ico 7 17).filter (fun n : ℕ => (n : ZMod 3) ∈ ({1, 2} : Finset (ZMod 3)))).card = 7 := by
  decide

/-- Through the kit: three whole periods with two classes each, and the incomplete block of
length one reaches the class 1. -/
theorem residueClassCountDemo_formula :
    ((Ico 7 17).filter (fun n : ℕ => (n : ZMod 3) ∈ ({1, 2} : Finset (ZMod 3)))).card =
      (10 / 3) * ({1, 2} : Finset (ZMod 3)).card +
        (({1, 2} : Finset (ZMod 3)).filter (fun r => (r - (7 : ZMod 3)).val < 10 % 3)).card := by
  have h := card_Ico_zmod_mem 7 10 ({1, 2} : Finset (ZMod 3))
  norm_num only [Nat.reduceAdd] at h
  exact h

/-- The right side of that formula is seven. -/
theorem residueClassCountDemo_formula_value :
    (10 / 3) * ({1, 2} : Finset (ZMod 3)).card +
        (({1, 2} : Finset (ZMod 3)).filter (fun r => (r - (7 : ZMod 3)).val < 10 % 3)).card = 7 := by
  decide

/-- The discrepancy bound, at every starting point and every length. -/
theorem residueClassCountDemo_discrepancy (a N : ℕ) :
    |(((Ico a (a + N)).filter (fun n : ℕ => (n : ZMod 3) ∈ ({1, 2} : Finset (ZMod 3)))).card : ℝ) -
        (N : ℝ) * (({1, 2} : Finset (ZMod 3)).card : ℝ) / 3|
      ≤ ({1, 2} : Finset (ZMod 3)).card :=
  abs_card_Ico_zmod_mem_sub a N _

/-- The sharp discrepancy bound: two thirds at most, since a period of three holds two. -/
theorem residueClassCountDemo_sharp (a N : ℕ) :
    |(((Ico a (a + N)).filter (fun n : ℕ => (n : ZMod 3) ∈ ({1, 2} : Finset (ZMod 3)))).card : ℝ) -
        (N : ℝ) * (({1, 2} : Finset (ZMod 3)).card : ℝ) / 3|
      ≤ ({1, 2} : Finset (ZMod 3)).card * ((3 : ℝ) - ({1, 2} : Finset (ZMod 3)).card) / 3 :=
  sharp_abs_card_Ico_zmod_mem_sub a N _

end GoldbachCircleToolkit.ResidueClassCountDemo
