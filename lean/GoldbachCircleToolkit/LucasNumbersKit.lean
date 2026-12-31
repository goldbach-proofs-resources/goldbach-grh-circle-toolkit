/-
Copyright 2026 The GoldbachCircleToolkit Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib

open Finset

/-!
# Lucas numbers and their Fibonacci identities

`lucas` is the Lucas sequence `L₀ = 2`, `L₁ = 1`, `Lₙ₊₂ = Lₙ₊₁ + Lₙ`.
The module relates it to `Nat.fib` and records the closed form, product,
sum, square-sum and norm identities used in elementary number theory.

*References:*
- [OEIS A000032: Lucas numbers](https://oeis.org/A000032)
- [Wikipedia: Lucas number](https://en.wikipedia.org/wiki/Lucas_number)
- [Mathlib: `Nat.fib`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Fib/Basic.lean)
-/

namespace GoldbachCircleToolkit.LucasNumbers

/-- The Lucas numbers: `L₀ = 2`, `L₁ = 1`, and `Lₙ₊₂ = Lₙ₊₁ + Lₙ`. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- The zeroth Lucas number is `2`. -/
@[simp] theorem lucas_zero : lucas 0 = 2 := rfl

/-- The first Lucas number is `1`. -/
@[simp] theorem lucas_one : lucas 1 = 1 := rfl

/-- The Lucas recurrence `Lₙ₊₂ = Lₙ₊₁ + Lₙ`. -/
@[simp] theorem lucas_add_two (n : ℕ) : lucas (n + 2) = lucas (n + 1) + lucas n := rfl

/-- Every Lucas number is positive. -/
theorem lucas_pos (n : ℕ) : 0 < lucas n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [lucas_add_two]
      exact add_pos (ih (k + 1) (by omega)) (ih k (by omega))

/-- The Lucas and Fibonacci numbers satisfy `Lₙ + Fₙ = 2 * Fₙ₊₁`. -/
theorem lucas_add_fib (n : ℕ) :
    lucas n + Nat.fib n = 2 * Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [lucas_add_two]
      have hk1 : lucas (k + 1) + Nat.fib (k + 1) = 2 * Nat.fib (k + 2) := by
        simpa only [show k + 1 + 1 = k + 2 by omega] using ih (k + 1) (by omega)
      have hk0 : lucas k + Nat.fib k = 2 * Nat.fib (k + 1) := ih k (by omega)
      have h1 : Nat.fib (k + 2) = Nat.fib (k + 1) + Nat.fib k := by
        simpa [add_comm] using (Nat.fib_add_two (n := k))
      have h2 : Nat.fib (k + 3) = Nat.fib (k + 2) + Nat.fib (k + 1) := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          (Nat.fib_add_two (n := k + 1))
      rw [h1, h2]
      omega

/-- The closed form `Lₙ = 2 * Fₙ₊₁ - Fₙ`. -/
theorem lucas_eq_two_mul_fib_succ_sub_fib (n : ℕ) :
    lucas n = 2 * Nat.fib (n + 1) - Nat.fib n := by
  have h := lucas_add_fib n
  omega

/-- The product identity `Lₙ * Fₙ = F₂ₙ`. -/
theorem lucas_mul_fib (n : ℕ) : lucas n * Nat.fib n = Nat.fib (2 * n) := by
  rw [lucas_eq_two_mul_fib_succ_sub_fib, Nat.fib_two_mul, mul_comm]

/-- The first `n` Lucas numbers sum to `Lₙ₊₁ - 1`. -/
theorem sum_lucas_range (n : ℕ) :
    (∑ k ∈ Finset.range n, lucas k) = lucas (n + 1) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, lucas_add_two]
    have := lucas_pos (n + 1)
    omega

/-- The first `n + 1` squares of Lucas numbers sum to `Lₙ * Lₙ₊₁ + 2`. -/
theorem sum_lucas_sq (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), lucas k ^ 2) = lucas n * lucas (n + 1) + 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show n + 1 + 1 = (n + 1) + 1 by omega, lucas_add_two]
    ring

private lemma fib_succ_sub (n : ℕ) :
    (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) = Int.fib ((n : ℤ) - 1) := by
  cases n with
  | zero => norm_num [Nat.fib]
  | succ m =>
    have hrec : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    have hrecZ : (Nat.fib (m + 2) : ℤ) =
        (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ) := by exact_mod_cast hrec
    have hidx : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by norm_num
    rw [show m + 1 + 1 = m + 2 by omega, hidx, Int.fib_natCast]
    linarith

/-- The Lucas–Fibonacci norm identity
`Lₙ ^ 2 - 5 * Fₙ ^ 2 = 4 * (-1) ^ n`, over the integers. -/
theorem lucas_sq_sub_five_mul_fib_sq (n : ℕ) :
    (lucas n : ℤ) ^ 2 - 5 * (Nat.fib n : ℤ) ^ 2 = 4 * (-1 : ℤ) ^ n := by
  have hsum : (lucas n : ℤ) + (Nat.fib n : ℤ) = 2 * (Nat.fib (n + 1) : ℤ) := by
    exact_mod_cast lucas_add_fib n
  have hL : (lucas n : ℤ) =
      2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) := by linarith
  have hA : Int.fib ((n : ℤ) + 1) = (Nat.fib (n + 1) : ℤ) := by
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by norm_num, Int.fib_natCast]
  have hC : (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) = Int.fib ((n : ℤ) - 1) :=
    fib_succ_sub n
  have hCass := Int.fib_succ_mul_fib_pred_sub_fib_sq (n : ℤ)
  rw [hA, Int.fib_natCast, ← hC] at hCass
  have hCass' : (Nat.fib (n + 1) : ℤ) *
      ((Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ)) - (Nat.fib n : ℤ) ^ 2 =
      (-1 : ℤ) ^ n := by simpa using hCass
  rw [hL]
  calc
    (2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ)) ^ 2 -
        5 * (Nat.fib n : ℤ) ^ 2 =
      4 * ((Nat.fib (n + 1) : ℤ) *
        ((Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ)) - (Nat.fib n : ℤ) ^ 2) := by ring
    _ = 4 * (-1 : ℤ) ^ n := by rw [hCass']

end GoldbachCircleToolkit.LucasNumbers
