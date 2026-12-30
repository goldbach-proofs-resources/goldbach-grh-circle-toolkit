/-
Adapted from SchubertPairBudgetEntropy.lean by 2894638479,
CGandGameEngineLearner/goldbach-proofs, PR #15861, commit
bc2b01314c0b31f6ab73c3477b12e4f46e17fa7d (Apache-2.0).
Changes: express the finite counting argument directly with Nat.multinomial
and Finset.piAntidiag on an arbitrary finite alphabet. Omit the budget and
asymptotic arguments. The source has no separate file-level license notice.

Copyright 2026 2894638479

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

# Multinomial modes and polynomial bounds for type classes

The full license and fixed source link are in docs/attribution.d/MultinomialModeKit.md.
-/
import Mathlib

/-!
The empirical count vector is a mode of its own multinomial expansion
(`term_le_mode`). Bound the sum by the number of terms times that mode
(`mode_bounds_card`), then use a polynomial estimate for this number
(`mode_bounds`, `weighted_bounds`). Everything takes place in ℕ.
-/

open Finset

namespace GoldbachCircleToolkit.MultinomialMode

/-! ### Comparison with the empirical profile -/

/-- Compare a coordinate with any competing exponent, including at zero.
This is the cross-multiplied statement that `x ^ y / y!` is maximal at `y = x`. -/
theorem factorial_mul_pow_le (x y : ℕ) :
    x.factorial * x ^ y ≤ y.factorial * x ^ x := by
  rcases le_total x y with h | h
  · have step : x.factorial * x ^ (y - x) ≤ y.factorial := calc
      _ ≤ x.factorial * (x + 1) ^ (y - x) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ x) _)
      _ ≤ (x + (y - x)).factorial := Nat.factorial_mul_pow_le_factorial
      _ = _ := by rw [Nat.add_sub_of_le h]
    simpa only [mul_assoc, ← pow_add, Nat.sub_add_cancel h] using
      Nat.mul_le_mul_right (x ^ x) step
  · have step : x.factorial ≤ y.factorial * x ^ (x - y) := calc
      _ = y.factorial * x.descFactorial (x - y) := by
        simpa only [Nat.sub_sub_self h] using
          (Nat.factorial_mul_descFactorial (Nat.sub_le x y)).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    simpa only [mul_assoc, ← pow_add, Nat.sub_add_cancel h] using
      Nat.mul_le_mul_right (x ^ y) step

variable {ι : Type*}

/-- Among profiles of equal total, the multinomial term with bases `x i` is
maximal at `x`. Only values on `s` matter. In particular no positivity
or support assumptions on `x` or `y` are needed. -/
theorem term_le_mode (s : Finset ι) (x y : ι → ℕ) (h : s.sum y = s.sum x) :
    Nat.multinomial s y * (∏ i ∈ s, x i ^ y i) ≤
      Nat.multinomial s x * (∏ i ∈ s, x i ^ x i) := by
  let d (f : ι → ℕ) := ∏ i ∈ s, (f i).factorial
  have step : d x * (∏ i ∈ s, x i ^ y i) ≤ d y * (∏ i ∈ s, x i ^ x i) := by
    unfold d
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_le_prod fun i _ => factorial_mul_pow_le _ _
  have normalize (u v : ι → ℕ) (z : ℕ) :
      d u * d v * (Nat.multinomial s v * z) = (s.sum v).factorial * (d u * z) := by
    rw [mul_assoc, ← mul_assoc (d v), show d v * _ = _ from Nat.multinomial_spec s v,
      mul_left_comm]
  apply Nat.le_of_mul_le_mul_left _ (mul_pos (show 0 < d x from Nat.prod_factorial_pos s x)
    (show 0 < d y from Nat.prod_factorial_pos s y))
  rw [normalize, h, mul_comm (d x) (d y), normalize]
  exact Nat.mul_le_mul_left _ step

/-- There are at most `(n+1)^|s|` profiles of total `n` supported on `s`.
The ambient alphabet need not be finite. -/
theorem card_piAntidiag_le [DecidableEq ι] (s : Finset ι) (n : ℕ) :
    (s.piAntidiag n).card ≤ (n + 1) ^ s.card := by
  let encode : ↥(s.piAntidiag n) → (↥s → Fin (n + 1)) := fun y i =>
    ⟨y.val i, Nat.lt_succ_of_le (by
      have hn := (mem_piAntidiag.mp y.property).1
      exact (single_le_sum (f := y.val) (fun _ _ => Nat.zero_le _) i.property).trans hn.le)⟩
  have inj : Function.Injective encode := by
    intro y z h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · exact congrArg Fin.val (congrFun h ⟨i, hi⟩)
    · have off (u : ↥(s.piAntidiag n)) : u.val i = 0 :=
        by_contra fun hu => hi ((mem_piAntidiag.mp u.property).2 i hu)
      rw [off y, off z]
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective encode inj

/-- Bound the total of the multinomial expansion above and below by its
empirical term. The exact profile count can be replaced by any upper bound. -/
theorem mode_bounds_card [DecidableEq ι] (s : Finset ι) (x : ι → ℕ) :
    let n := s.sum x
    let m := Nat.multinomial s x * (∏ i ∈ s, x i ^ x i)
    m ≤ n ^ n ∧ n ^ n ≤ (s.piAntidiag n).card * m := by
  let n := s.sum x
  let term (y : ι → ℕ) := Nat.multinomial s y * (∏ i ∈ s, x i ^ y i)
  have total : (∑ y ∈ s.piAntidiag n, term y) = n ^ n := by
    simpa only [term, Nat.cast_id] using (sum_pow_eq_sum_piAntidiag s x n).symm
  change term x ≤ n ^ n ∧ n ^ n ≤ (s.piAntidiag n).card * term x
  rw [← total]
  constructor
  · -- The antidiagonal requires zero off the selected alphabet.
    let z := fun i => if i ∈ s then x i else 0
    have hz (i) (hi : i ∈ s) : z i = x i := ite_eq_left hi
    have mem : z ∈ s.piAntidiag n := by
      refine mem_piAntidiag.mpr ⟨sum_congr rfl hz, ?_⟩
      intro i hi
      by_contra h
      exact hi (ite_eq_right h)
    have eq : term z = term x := by
      unfold term
      rw [Nat.multinomial_congr hz]
      exact congrArg _ (prod_congr rfl fun i hi => by rw [hz i hi])
    rw [← eq]
    exact single_le_sum (fun _ _ => Nat.zero_le _) mem
  · calc
      _ ≤ ∑ _y ∈ s.piAntidiag n, term x :=
        sum_le_sum fun y hy => term_le_mode s x y (mem_piAntidiag.mp hy).1
      _ = _ := by rw [sum_const, smul_eq_mul]

/-- The elementary method-of-types bound on a multinomial coefficient,
with all denominators cleared. This includes `s = ∅` and `s.sum x = 0`. -/
theorem mode_bounds (s : Finset ι) (x : ι → ℕ) :
    let n := s.sum x
    let m := Nat.multinomial s x * (∏ i ∈ s, x i ^ x i)
    m ≤ n ^ n ∧ n ^ n ≤ (n + 1) ^ s.card * m := by
  classical
  obtain ⟨lo, hi⟩ := mode_bounds_card s x
  exact ⟨lo, hi.trans (Nat.mul_le_mul_right _ (card_piAntidiag_le s _))⟩

/-- A type with multiplicities `x` and `q i` choices per occurrence of symbol
`i` has weight `m`. The two bounds compare `m` to the entropy expression
without logarithms or division, even if some `q i` vanish. -/
theorem weighted_bounds (s : Finset ι) (x q : ι → ℕ) :
    let n := s.sum x
    let w := ∏ i ∈ s, q i ^ x i
    let m := Nat.multinomial s x * w
    let d := ∏ i ∈ s, x i ^ x i
    m * d ≤ n ^ n * w ∧ n ^ n * w ≤ (n + 1) ^ s.card * (m * d) := by
  obtain ⟨lo, hi⟩ := mode_bounds s x
  dsimp only
  rw [mul_right_comm (Nat.multinomial s x), ← mul_assoc ((s.sum x + 1) ^ s.card)]
  exact ⟨Nat.mul_le_mul_right _ lo, Nat.mul_le_mul_right _ hi⟩

end GoldbachCircleToolkit.MultinomialMode
