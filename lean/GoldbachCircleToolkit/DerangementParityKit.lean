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

/-!
# Parity and mod-four pattern of derangements

`numDerangements n` counts the derangements of an `n`-element set. From the recurrence
`numDerangements (n + 2) = (n + 1) * (numDerangements n + numDerangements (n + 1))` one gets

- `odd_numDerangements_iff : Odd (numDerangements n) ↔ Even n`,
- `even_numDerangements_iff : Even (numDerangements n) ↔ Odd n`,
- `numDerangements_mod_four`, which gives the value modulo four according to the parity and
  the residue of `n` modulo four,

together with the three explicit mod-four cases. The proofs are by strong induction on `n`.

*References:*
- [OEIS A000166: Derangements](https://oeis.org/A000166)
- [Wikipedia: Derangement](https://en.wikipedia.org/wiki/Derangement)
-/
namespace GoldbachCircleToolkit.DerangementParity

/-- The number of derangements of an `n`-element set is odd exactly when `n` is even. -/
theorem odd_numDerangements_iff (n : ℕ) : Odd (numDerangements n) ↔ Even n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      rw [numDerangements_add_two]
      rcases Nat.even_or_odd n with hn | hn
      · rcases hn with ⟨m, hm⟩
        have hEvenN : Even n := ⟨m, hm⟩
        have hOddN1 : Odd (n + 1) := ⟨m, by omega⟩
        have hIhN : Odd (numDerangements n) := (ih n (by omega)).mpr hEvenN
        have hEvenD1 : Even (numDerangements (n + 1)) := by
          rw [← Nat.not_odd_iff_even]
          rw [ih (n + 1) (by omega)]
          exact Nat.not_even_iff_odd.mpr hOddN1
        have hSum : Odd (numDerangements n + numDerangements (n + 1)) :=
          Odd.add_even hIhN hEvenD1
        have hOddD2 : Odd ((n + 1) * (numDerangements n + numDerangements (n + 1))) :=
          Odd.mul hOddN1 hSum
        have hEvenN2 : Even (n + 2) := ⟨m + 1, by omega⟩
        exact iff_of_true hOddD2 hEvenN2
      · rcases hn with ⟨m, hm⟩
        have hOddN : Odd n := ⟨m, hm⟩
        have hEvenN1 : Even (n + 1) := ⟨m + 1, by omega⟩
        have hEvenD2 : Even ((n + 1) * (numDerangements n + numDerangements (n + 1))) :=
          Even.mul_right hEvenN1 _
        have hNotOddD2 :
            ¬ Odd ((n + 1) * (numDerangements n + numDerangements (n + 1))) :=
          Nat.not_odd_iff_even.mpr hEvenD2
        have hOddN2 : Odd (n + 2) := ⟨m + 1, by omega⟩
        have hNotEvenN2 : ¬ Even (n + 2) := Nat.not_even_iff_odd.mpr hOddN2
        exact iff_of_false hNotOddD2 hNotEvenN2

/-- The number of derangements of an `n`-element set is even exactly when `n` is odd. -/
theorem even_numDerangements_iff (n : ℕ) : Even (numDerangements n) ↔ Odd n := by
  rw [← Nat.not_odd_iff_even, odd_numDerangements_iff]
  exact Nat.not_even_iff_odd

private lemma mod_four_add {a b A B : ℕ} (ha : a % 4 = A) (hb : b % 4 = B) :
    (a + b) % 4 = (A + B) % 4 := by
  rw [Nat.add_mod, ha, hb]

private lemma mod_four_mul {a b A B : ℕ} (ha : a % 4 = A) (hb : b % 4 = B) :
    (a * b) % 4 = (A * B) % 4 := by
  rw [Nat.mul_mod, ha, hb]

private lemma numDerangements_mod_four_aux (n : ℕ) :
    (n % 4 = 0 → numDerangements n % 4 = 1) ∧
      (n % 4 = 1 → numDerangements n % 4 = 0) ∧
      (n % 4 = 2 → numDerangements n % 4 = 1) ∧
      (n % 4 = 3 → numDerangements n % 4 = 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp_all
    | 1 =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp_all
    | n + 2 =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hn4
        have hn : n % 4 = 2 := by omega
        rw [numDerangements_add_two]
        have hDn : numDerangements n % 4 = 1 := (ih n (by omega)).2.2.1 hn
        have hDn1 : numDerangements (n + 1) % 4 = 2 :=
          (ih (n + 1) (by omega)).2.2.2 (by omega)
        have hsum : (numDerangements n + numDerangements (n + 1)) % 4 = 3 := by
          rw [mod_four_add hDn hDn1]
        have hfac : (n + 1) % 4 = 3 := by omega
        rw [mod_four_mul hfac hsum]
      · intro hn4
        have hn : n % 4 = 3 := by omega
        rw [numDerangements_add_two]
        have hDn : numDerangements n % 4 = 2 := (ih n (by omega)).2.2.2 hn
        have hDn1 : numDerangements (n + 1) % 4 = 1 :=
          (ih (n + 1) (by omega)).1 (by omega)
        have hsum : (numDerangements n + numDerangements (n + 1)) % 4 = 3 := by
          rw [mod_four_add hDn hDn1]
        have hfac : (n + 1) % 4 = 0 := by omega
        rw [mod_four_mul hfac hsum]
      · intro hn4
        have hn : n % 4 = 0 := by omega
        rw [numDerangements_add_two]
        have hDn : numDerangements n % 4 = 1 := (ih n (by omega)).1 hn
        have hDn1 : numDerangements (n + 1) % 4 = 0 :=
          (ih (n + 1) (by omega)).2.1 (by omega)
        have hsum : (numDerangements n + numDerangements (n + 1)) % 4 = 1 := by
          rw [mod_four_add hDn hDn1]
        have hfac : (n + 1) % 4 = 1 := by omega
        rw [mod_four_mul hfac hsum]
      · intro hn4
        have hn : n % 4 = 1 := by omega
        rw [numDerangements_add_two]
        have hDn : numDerangements n % 4 = 0 := (ih n (by omega)).2.1 hn
        have hDn1 : numDerangements (n + 1) % 4 = 1 :=
          (ih (n + 1) (by omega)).2.2.1 (by omega)
        have hsum : (numDerangements n + numDerangements (n + 1)) % 4 = 1 := by
          rw [mod_four_add hDn hDn1]
        have hfac : (n + 1) % 4 = 2 := by omega
        rw [mod_four_mul hfac hsum]

/-- The number of derangements modulo four is determined by the index modulo four. -/
theorem numDerangements_mod_four (n : ℕ) :
    numDerangements n % 4 =
      (if Even n then 1 else if n % 4 = 1 then 0 else 2) := by
  have h := numDerangements_mod_four_aux n
  rcases Nat.even_or_odd n with hn | hn
  · have hEven : Even n := hn
    rw [ite_eq_left hEven]
    rcases hn with ⟨m, hm⟩
    have h4 : n % 4 = 0 ∨ n % 4 = 2 := by omega
    rcases h4 with h4 | h4
    · exact h.1 h4
    · exact h.2.2.1 h4
  · have hNotEven : ¬ Even n := Nat.not_even_iff_odd.mpr hn
    rw [ite_eq_right hNotEven]
    rcases hn with ⟨m, hm⟩
    have h4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases h4 with h4 | h4
    · rw [ite_eq_left h4]
      exact h.2.1 h4
    · rw [ite_eq_right (by omega)]
      exact h.2.2.2 h4

/-- Even indices give derangement numbers congruent to one modulo four. -/
theorem numDerangements_mod_four_of_even {n : ℕ} (hn : Even n) :
    numDerangements n % 4 = 1 := by
  rw [numDerangements_mod_four, ite_eq_left hn]

/-- Indices congruent to one modulo four give derangement numbers divisible by four. -/
theorem numDerangements_mod_four_of_odd_mod_four_one {n : ℕ} (hn : n % 4 = 1) :
    numDerangements n % 4 = 0 := by
  have hNotEven : ¬ Even n := by
    intro h
    rcases h with ⟨r, hr⟩
    omega
  rw [numDerangements_mod_four, ite_eq_right hNotEven, ite_eq_left hn]

/-- Indices congruent to three modulo four give derangement numbers congruent to two. -/
theorem numDerangements_mod_four_of_odd_mod_four_three {n : ℕ} (hn : n % 4 = 3) :
    numDerangements n % 4 = 2 := by
  have hNotEven : ¬ Even n := by
    intro h
    rcases h with ⟨r, hr⟩
    omega
  rw [numDerangements_mod_four, ite_eq_right hNotEven, ite_eq_right (by omega)]

end GoldbachCircleToolkit.DerangementParity
