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

open scoped Classical

/-!
# The Frobenius number of two coprime integers

For coprime `a, b ≥ 2` the largest natural number that is not of the form
`a * x + b * y` with `x, y : ℕ` is `a * b - a - b`, the Frobenius number of the
two-coin problem.  `frobenius_not_representable` shows that `a * b - a - b` is not
representable, `frobenius_representable_of_gt` that every larger number is, using
Mathlib's `Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le`, and `frobenius_number`
bundles the two into the `IsGreatest` characterisation.

Also included: `exists_rep_or_complement` and `representable_iff_not_complement` (for
`0 ≤ n ≤ a * b - a - b`, exactly one of `n` and its complement `a * b - a - b - n` is
representable), and Sylvester's count `card_not_representable`: for coprime `a, b ≥ 2`,
exactly `(a - 1) * (b - 1) / 2` positive integers are not representable.

*References:*
- [Wikipedia: Coin problem](https://en.wikipedia.org/wiki/Coin_problem)
-/

namespace GoldbachCircleToolkit.FrobeniusNumberKit

/-- For coprime `a, b ≥ 2`, `a * b - a - b` is not of the form `a * x + b * y` with
`x, y : ℕ`. -/
theorem frobenius_not_representable {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hcop : Nat.Coprime a b) :
    ¬ ∃ x y : ℕ, a * x + b * y = a * b - a - b := by
  rintro ⟨x, y, hxy⟩
  have hab : a + b ≤ a * b := by nlinarith
  have hshift : a * x + b * y + a + b = a * b := by omega
  have h' : a * (x + 1) + b * (y + 1) = a * b := by
    have e1 : a * (x + 1) = a * x + a := by ring
    have e2 : b * (y + 1) = b * y + b := by ring
    rw [e1, e2]; omega
  have hle : b * (y + 1) ≤ a * b := by omega
  have hle' : b * (y + 1) ≤ b * a := by rwa [Nat.mul_comm a b] at hle
  have hyle : y + 1 ≤ a := Nat.le_of_mul_le_mul_left hle' (by omega)
  have hxle : x + 1 ≤ b := by
    have h2 : a * (x + 1) ≤ a * b := by omega
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have hdvd : a ∣ b * (y + 1) := by
    have hsub : a * (b - (x + 1)) = a * b - a * (x + 1) := Nat.mul_sub_left_distrib a b (x+1)
    refine ⟨b - (x + 1), ?_⟩
    rw [hsub]
    omega
  have hdvd2 : a ∣ y + 1 := Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd
  have hy_eq : y + 1 = a := by
    obtain ⟨t, ht⟩ := hdvd2
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · rw [ht0] at ht; simp at ht
    · have : a ≤ a * t := Nat.le_mul_of_pos_right a htpos
      omega
  have hzero : a * (x + 1) = 0 := by
    rw [hy_eq] at h'
    rw [Nat.mul_comm b a] at h'
    omega
  have hpos : 0 < a * (x + 1) := by positivity
  omega

/-- Every `n > a * b - a - b` is of the form `a * x + b * y` with `x, y : ℕ` for coprime
`a, b ≥ 2`. -/
theorem frobenius_representable_of_gt {a b n : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hcop : Nat.Coprime a b) (hn : a * b - a - b < n) :
    ∃ x y : ℕ, a * x + b * y = n := by
  have h1 : a.pred = a - 1 := Nat.pred_eq_sub_one
  have h2 : b.pred = b - 1 := Nat.pred_eq_sub_one
  have hab : a + b ≤ a * b := by nlinarith
  have heq : (a - 1) * (b - 1) = a * b - a - b + 1 := by
    have e1 : (a - 1) * (b - 1) = (a - 1) * b - (a - 1) := by
      rw [Nat.mul_sub_left_distrib]; simp
    have e2 : (a - 1) * b = a * b - b := by
      rw [Nat.mul_comm (a - 1) b, Nat.mul_sub_left_distrib]
      rw [Nat.mul_comm b a]; simp
    rw [e1, e2]
    omega
  have hle : a.pred * b.pred ≤ n := by
    rw [h1, h2, heq]
    omega
  have hdvd : a.gcd b ∣ n := by
    rw [hcop.gcd_eq_one]
    exact one_dvd n
  obtain ⟨x, y, h⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le a b n hdvd hle
  exact ⟨x, y, by rwa [Nat.mul_comm x a, Nat.mul_comm y b] at h⟩

/-- The Frobenius number of coprime `a, b ≥ 2`: the greatest number not of the form
`a * x + b * y` (with `x, y : ℕ`) is `a * b - a - b`. -/
theorem frobenius_number {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hcop : Nat.Coprime a b) :
    IsGreatest {n : ℕ | ¬ ∃ x y : ℕ, a * x + b * y = n} (a * b - a - b) := by
  refine ⟨frobenius_not_representable ha hb hcop, ?_⟩
  intro n hn
  by_contra hle
  have hlt : a * b - a - b < n := by omega
  exact hn (frobenius_representable_of_gt ha hb hcop hlt)

/-- For every `n ≤ a * b - a - b`, at least one of `n` and `a * b - a - b - n` is of the
form `a * x + b * y` (`x, y : ℕ`).  Take `x < b` with `a * x ≡ n (mod b)` (a modular inverse
of `a`); the sign of the cofactor decides which of the two is representable. -/
theorem exists_rep_or_complement {a b : ℕ} (hb : 2 ≤ b) (hcop : Nat.Coprime a b) {n : ℕ} (hn : n ≤ a * b - a - b) :
    (∃ x y : ℕ, a * x + b * y = n) ∨ (∃ x y : ℕ, a * x + b * y = a * b - a - b - n) := by
  have _ := hn
  have hb0 : b ≠ 0 := by omega
  have : NeZero b := ⟨hb0⟩
  let u : (ZMod b)ˣ := ZMod.unitOfCoprime a hcop
  let z : ZMod b := (↑u⁻¹ : ZMod b) * (n : ZMod b)
  let x : ℕ := z.val
  have hxlt : x < b := ZMod.val_lt z
  have hmod : (a * x : ZMod b) = (n : ZMod b) := by
    have hcoe : (↑u : ZMod b) = (a : ZMod b) := ZMod.coe_unitOfCoprime a hcop
    have hmul : (↑u : ZMod b) * (↑u⁻¹ : ZMod b) = 1 := by
      rw [← Units.val_mul]; simp
    calc (a * x : ZMod b) = (a : ZMod b) * (x : ZMod b) := by rfl
      _ = (↑u : ZMod b) * (x : ZMod b) := by rw [hcoe]
      _ = (↑u : ZMod b) * z := by rw [show (x : ZMod b) = z from ZMod.natCast_zmod_val z]
      _ = (↑u : ZMod b) * ((↑u⁻¹ : ZMod b) * (n : ZMod b)) := rfl
      _ = ((↑u : ZMod b) * (↑u⁻¹ : ZMod b)) * (n : ZMod b) := by ring
      _ = (n : ZMod b) := by rw [hmul, one_mul]
  have hmod'' : ((a * x : ℕ) : ZMod b) = (n : ZMod b) := by rw [Nat.cast_mul]; exact hmod
  have hmod' : a * x ≡ n [MOD b] := (ZMod.natCast_eq_natCast_iff (a * x) n b).mp hmod''
  by_cases hle : a * x ≤ n
  · left
    have hdvd : b ∣ n - a * x := (Nat.modEq_iff_dvd' hle).mp hmod'
    set y := (n - a * x) / b
    have hy : b * y = n - a * x := Nat.mul_div_cancel' hdvd
    refine ⟨x, y, ?_⟩
    omega
  · right
    have hlt : n < a * x := by omega
    have hdvd : b ∣ a * x - n := (hmod'.symm).dvd'
    set Y := (a * x - n) / b
    have hY : b * Y = a * x - n := Nat.mul_div_cancel' hdvd
    have hYpos : 1 ≤ Y := by
      rcases Nat.eq_zero_or_pos Y with h0 | hp
      · exfalso; rw [h0, mul_zero] at hY; omega
      · exact hp
    refine ⟨b - 1 - x, Y - 1, ?_⟩
    have h1 : a * (b - 1) + a = a * b := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    have h2 : a * (b - 1 - x) + a * x = a * (b - 1) := by
      rw [← Nat.mul_add]; congr 1; omega
    have h3 : b * (Y - 1) + b = b * Y := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    omega

/-- For `0 ≤ n ≤ a * b - a - b`, exactly one of `n` and its complement
`a * b - a - b - n` is representable. -/
theorem representable_iff_not_complement {a b n : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hcop : Nat.Coprime a b) (hn : n ≤ a * b - a - b) :
    (∃ x y : ℕ, a * x + b * y = n) ↔
      ¬ ∃ x y : ℕ, a * x + b * y = a * b - a - b - n := by
  constructor
  · rintro ⟨x, y, hxy⟩ ⟨x', y', hxy'⟩
    apply frobenius_not_representable ha hb hcop
    refine ⟨x + x', y + y', ?_⟩
    rw [Nat.mul_add, Nat.mul_add]
    omega
  · intro h
    rcases exists_rep_or_complement hb hcop hn with h1 | h2
    · exact h1
    · exact absurd h2 h

/-- Sylvester's count: for coprime `a, b ≥ 2`, exactly `(a - 1) * (b - 1) / 2` positive
integers are not of the form `a * x + b * y` (`x, y : ℕ`).  The involution `n ↦ N - n` on
`[0, N]` (`N = a * b - a - b`) pairs the representable integers with the non-representable
ones. -/
theorem card_not_representable {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) :
    ((Finset.Icc 1 (a * b - a - b)).filter (fun n => ¬ ∃ x y : ℕ, a * x + b * y = n)).card
      = (a - 1) * (b - 1) / 2 := by
  classical
  have hNnot : ¬ ∃ x y : ℕ, a * x + b * y = a * b - a - b := frobenius_not_representable ha hb hcop
  set N := a * b - a - b with hNdef
  set S : Finset ℕ := Finset.Icc 0 N
  set R : Finset ℕ := S.filter (fun n => ∃ x y : ℕ, a * x + b * y = n)
  set G : Finset ℕ := S.filter (fun n => ¬ ∃ x y : ℕ, a * x + b * y = n)
  have hbij : R.card = G.card := by
    refine Finset.card_bij (fun n (_ : n ∈ R) => N - n) ?_ ?_ ?_
    · intro n hn
      have hnS : n ∈ S := (Finset.mem_filter.mp hn).1
      have hnrep : ∃ x y : ℕ, a * x + b * y = n := (Finset.mem_filter.mp hn).2
      have hnle : n ≤ N := (Finset.mem_Icc.mp hnS).2
      have h0le : 0 ≤ n := (Finset.mem_Icc.mp hnS).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rintro ⟨x', y', h'⟩
      rcases hnrep with ⟨x, y, h⟩
      apply hNnot
      refine ⟨x + x', y + y', ?_⟩
      rw [Nat.mul_add, Nat.mul_add]
      omega
    · intro n1 hn1 n2 hn2 h
      have h1 : n1 ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn1).1).2
      have h2 : n2 ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn2).1).2
      omega
    · intro m hm
      have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
      have hmnot : ¬ ∃ x y : ℕ, a * x + b * y = m := (Finset.mem_filter.mp hm).2
      have hmle : m ≤ N := (Finset.mem_Icc.mp hmS).2
      refine ⟨N - m, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rcases exists_rep_or_complement hb hcop (n := m) (by omega) with hr | hr
        · exact absurd hr hmnot
        · exact hr
      · omega
  have hpart : R.card + G.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (p := fun n => ∃ x y : ℕ, a * x + b * y = n)
  have hScard : S.card = N + 1 := by simp [S]
  have hG : G.card = (N + 1) / 2 := by omega
  have hGeq : G = (Finset.Icc 1 N).filter (fun n => ¬ ∃ x y : ℕ, a * x + b * y = n) := by
    ext n
    constructor
    · intro hn
      have hnS : n ∈ S := (Finset.mem_filter.mp hn).1
      have hnnot : ¬ ∃ x y : ℕ, a * x + b * y = n := (Finset.mem_filter.mp hn).2
      have hle : n ≤ N := (Finset.mem_Icc.mp hnS).2
      have h1 : 1 ≤ n := by
        by_contra h0
        have : n = 0 := by omega
        exact hnnot ⟨0, 0, by rw [this]; simp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hle⟩, hnnot⟩
    · intro hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      have hnnot : ¬ ∃ x y : ℕ, a * x + b * y = n := (Finset.mem_filter.mp hn).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnN⟩, hnnot⟩
  have hN1 : N + 1 = (a - 1) * (b - 1) := by
    have h1 : (a - 1) * (b - 1) = (a - 1) * b - (a - 1) := by
      rw [Nat.mul_sub_left_distrib]; simp
    have h2 : (a - 1) * b = a * b - b := by
      rw [Nat.mul_comm (a - 1) b, Nat.mul_sub_left_distrib]
      rw [Nat.mul_comm b a]; simp
    rw [h1, h2]
    omega
  rw [← hGeq, hG, hN1]

end GoldbachCircleToolkit.FrobeniusNumberKit
