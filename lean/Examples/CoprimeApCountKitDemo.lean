/-
CoprimeApCountKitDemo.lean

Worked instances for the residue-class coprime counting kit.  Each named theorem
below is one public declaration of `CoprimeApCountKit` instantiated at explicit
values of the modulus `q`, the period `P`, the target residue `a`, the bound `n`
or the real endpoint `t`; the numeric values asserted alongside are checked by
`decide`, `norm_num` or `simp` on the unfolded definition.

  * `demo_hit`                        : `5` is `1 mod 2` and coprime to `6`.
  * `demo_hit_periodic`               : `2 ∣ 6`, so `hit 2 6 0` is `6`-periodic.
  * `demo_apCount_zero`               : on `[0, 6)` no `i` is even and coprime to `6`.
  * `demo_apCount_periodic`           : the one-period split at `n = 1`.
  * `demo_apCount_cycles`             : two periods of `6` at `r = 0`.
  * `demo_apCount_eq_card_filter_range`: `q = 3`, `P = 10`, `a = 2`, `n = 10`.
  * `demo_apCount_eq_card_Icc`        : `q = 2`, `P = 6`, `a = 1`, `t = 7`.
-/
import GoldbachCircleToolkit.CoprimeApCountKit

open Finset

namespace GoldbachCircleToolkit.CoprimeApCount

/-- `5 % 2 = 1` and `5` is coprime to `6`. -/
theorem demo_hit : hit 2 6 1 5 := by
  unfold hit
  decide

/-- Since `2 ∣ 6`, the predicate `hit 2 6 0` is periodic with period `6`. -/
theorem demo_hit_periodic (n : ℕ) : hit 2 6 0 (6 + n) ↔ hit 2 6 0 n :=
  hit_periodic (by norm_num)

/-- No `i < 6` is congruent to `0` modulo `2` and coprime to `6`. -/
theorem demo_apCount_zero : apCount 2 6 0 6 = 0 := by decide

/-- One period of `6` splits the count of `hit 2 6 1` at `n = 1`. -/
theorem demo_apCount_periodic : apCount 2 6 1 7 = apCount 2 6 1 6 + apCount 2 6 1 1 :=
  apCount_periodic (q := 2) (P := 6) (a := 1) (n := 1) (hd := by norm_num)

/-- Two periods of `6` give twice the mass of one period, with empty tail. -/
theorem demo_apCount_cycles : apCount 2 6 0 12 = 2 * apCount 2 6 0 6 := by
  simpa [apCount] using
    apCount_cycles (q := 2) (P := 6) (a := 0) (k := 2) (r := 0) (hd := by norm_num)

/-- The count is the cardinality of the filtered `range` at `q = 3`, `P = 10`. -/
theorem demo_apCount_eq_card_filter_range : apCount 3 10 2 10 =
    ((range 10).filter (fun i => i % 3 = 2 ∧ i.Coprime 10)).card :=
  apCount_eq_card_filter_range 3 10 2 10

/-- At the real endpoint `t = 7` the count is the cardinality of the filtered
interval `Icc 1 7` for `q = 2` and `P = 6`. -/
theorem demo_apCount_eq_card_Icc : apCount 2 6 1 (⌊(7 : ℝ)⌋₊ + 1) =
    ((Icc 1 ⌊(7 : ℝ)⌋₊).filter (fun n => n.Coprime 6 ∧ n % 2 = 1)).card :=
  apCount_eq_card_Icc (q := 2) (P := 6) (a := 1) (hP := by norm_num) (t := (7 : ℝ))

end GoldbachCircleToolkit.CoprimeApCount
