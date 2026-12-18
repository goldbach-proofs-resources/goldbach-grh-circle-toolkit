/-
Copyright (c) 2026 Goldbach Circle Toolkit Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Numerical instances for the nine public theorems of
`GoldbachCircleToolkit.PackedDigitAlgebraKit`.
-/
import Mathlib
import GoldbachCircleToolkit.PackedDigitAlgebraKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.PackedDigitAlgebra
open scoped BigOperators Polynomial
open Polynomial

/-- The digit function of `1473` in base `10`. -/
private def digits1473 : ℕ → ℤ :=
  fun i => if i = 0 then 3 else if i = 1 then 7 else if i = 2 then 4 else
    if i = 3 then 1 else 0

/-- The digit function of `4321` in base `10`. -/
private def digits4321 : ℕ → ℤ :=
  fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else
    if i = 3 then 4 else 0

/-- The digit function of `54321` in base `10`. -/
private def digits54321 : ℕ → ℤ :=
  fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else
    if i = 3 then 4 else if i = 4 then 5 else 0

/-- The `w = 4` packed inputs of the Hadamard and rounding demos. -/
private def hadA : ℕ → ℕ :=
  fun i => if i = 0 then 5 else if i = 1 then 3 else 0

private def hadB : ℕ → ℕ :=
  fun i => if i = 0 then 2 else if i = 1 then 1 else 0

/-- `pack_ediv_split`: `1473 / 100 = 14` with `base = 10`, `m = n = 2`. -/
example : pack 10 4 digits1473 / 10 ^ 2 = 14 := by
  rw [show (4 : ℕ) = 2 + 2 by norm_num]
  rw [pack_ediv_split (base := 10) (m := 2) (n := 2) (a := digits1473) (by norm_num)
    (by intro i hi; interval_cases i <;> norm_num [digits1473])]
  norm_num [pack, digits1473, Finset.sum_range_succ]

/-- `pack_emod_split`: `1473 % 100 = 73` with `base = 10`, `m = n = 2`. -/
example : pack 10 4 digits1473 % 10 ^ 2 = 73 := by
  rw [show (4 : ℕ) = 2 + 2 by norm_num]
  rw [pack_emod_split (base := 10) (m := 2) (n := 2) (a := digits1473) (by norm_num)
    (by intro i hi; interval_cases i <;> norm_num [digits1473])]
  norm_num [pack, digits1473, Finset.sum_range_succ]

/-- `pack_window`: `(54321 / 100) % 100 = 43` with `base = 10`, `start = len = 2`,
`rest = 1`. -/
example : (pack 10 5 digits54321 / 10 ^ 2) % 10 ^ 2 = 43 := by
  rw [show (5 : ℕ) = 2 + (2 + 1) by norm_num]
  rw [pack_window (base := 10) (hbase := by norm_num) (start := 2) (len := 2) (rest := 1)
    (a := digits54321)
    (by intro i hi; interval_cases i <;> norm_num [digits54321])]
  norm_num [pack, digits54321, Finset.sum_range_succ]

/-- `digit_pack`: the `j = 2` digit of the base-10 word `4321` is `3`. -/
example : digit 10 2 (pack 10 4 digits4321) = 3 := by
  rw [digit_pack (base := 10) (hbase := by norm_num) (n := 4) (j := 2) (hj := by norm_num)
    (a := digits4321)
    (by intro i hi; interval_cases i <;> norm_num [digits4321])]
  norm_num [digits4321]

/-- The guarded cubic `p = X^2 + 2X + 3` with `base = 10`, `guard = 5`. -/
private noncomputable def cubic : ℤ[X] := 3 + 2 * X + X ^ 2

/-- `guarded_eval_digit`: `digit 10 1 (123 + 555) = 3 + 5 = 7`. -/
example : digit 10 1 (cubic.eval 10 + pack 10 3 (fun _ => 5)) = 7 := by
  have hdeg : cubic.natDegree < 3 := by
    dsimp [cubic]
    compute_degree!
  have hbound : ∀ i < 3, -5 ≤ cubic.coeff i ∧ cubic.coeff i < 10 - 5 := by
    intro i hi
    interval_cases i <;> norm_num [cubic, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  rw [guarded_eval_digit (base := 10) (guard := 5) (p := cubic) (n := 3) (j := 1)
    (by norm_num) hdeg (by norm_num) hbound]
  norm_num [cubic, Polynomial.coeff_X, Polynomial.coeff_X_pow]

/-- The factors `p = X + 1`, `q = X + 2` of the convolution demo. -/
private noncomputable def facP : ℤ[X] := 1 + X
private noncomputable def facQ : ℤ[X] := 2 + X

/-- `guarded_convolution_digit`: `digit 10 1 (132 + 555) - 5 = 3`, the coefficient of
`X` in `(X + 1)(X + 2)`. -/
example : digit 10 1 (facP.eval 10 * facQ.eval 10 + pack 10 3 (fun _ => 5)) - 5 = 3 := by
  have hprod : facP * facQ = (2 : ℤ[X]) + 3 * X + X ^ 2 := by
    rw [facP, facQ]
    ring
  have hdeg : (facP * facQ).natDegree < 3 := by
    rw [hprod]
    compute_degree!
  have hbound : ∀ i < 3, -5 ≤ (facP * facQ).coeff i ∧ (facP * facQ).coeff i < 10 - 5 := by
    intro i hi
    rw [hprod]
    interval_cases i <;> norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow]
  rw [guarded_convolution_digit (base := 10) (guard := 5) (p := facP) (q := facQ)
    (n := 3) (j := 1) (by norm_num) hdeg (by norm_num) hbound]
  rw [show (1 : ℕ) = 0 + 1 by norm_num, Finset.Nat.sum_antidiagonal_succ]
  norm_num [facP, facQ, Finset.Nat.antidiagonal_zero, Polynomial.coeff_one,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]

/-- `bernsteinLeft18_pack`: `bernsteinLeft18 10 2 54321 = 642`. -/
example : bernsteinLeft18 10 2 (pack 10 5 digits54321) = 642 := by
  rw [bernsteinLeft18_pack (base := 10) (hbase := by norm_num) (n := 2) (a := digits54321)
    (by intro i hi; interval_cases i <;> norm_num [digits54321])]
  norm_num [pack, digits54321, Finset.sum_range_succ]

/-- `packed_hadamard`: the base-16 packed inputs `a = 53` (`[5, 3]`) and `b = 18`
(`[2, 1]`) give the pointwise ceiling `[10, 3]`, i.e. `58`. -/
example :
    (∑ l ∈ Finset.range (2 : ℕ), 2 ^ l *
        (natPack (2 ^ 4) 2 hadA &&&
          (((natPack (2 ^ 4) 2 hadB >>> l) &&& natPack (2 ^ 4) 2 (fun _ => 1)) *
            (2 ^ 4 - 1)))) = 58 := by
  rw [packed_hadamard (w := 4) (n := 2) (p := 2) (by norm_num) (by norm_num) hadA hadB
    (by intro i hi; interval_cases i <;> norm_num [hadA])
    (by intro i hi; interval_cases i <;> norm_num [hadB])]
  norm_num [natPack, hadA, hadB, Finset.sum_range_succ]

/-- `packed_round_right`: `w = 4`, `n = 2`, `r = 2`, `a = [5, 3]` gives
`((53 + 34) >>> 2) &&& 51 = 17`. -/
example :
    (((natPack (2 ^ 4) 2 hadA + natPack (2 ^ 4) 2 (fun _ => 2 ^ (2 - 1))) >>> 2) &&&
      natPack (2 ^ 4) 2 (fun _ => 2 ^ (4 - 2) - 1)) = 17 := by
  rw [packed_round_right (w := 4) (n := 2) (r := 2) (by norm_num) (by norm_num) hadA
    (by intro i hi; interval_cases i <;> norm_num [hadA])]
  norm_num [natPack, hadA, Finset.sum_range_succ]

end GoldbachCircleToolkitExamples
