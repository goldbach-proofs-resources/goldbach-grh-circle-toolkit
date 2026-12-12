/-
# Distinct-ratio product bound

For a finset `S` of distinct naturals with every element at least `2`,

  ∏ p ∈ S, p / (p - 1) ≤ S.card + 1.

Writing `S = {a_0 < a_1 < ... < a_{n-1}}`, distinctness gives `a_i ≥ 2 + i`, and
`t ↦ t / (t - 1)` is antitone on `[2, ∞)`, so `a_i / (a_i - 1) ≤ (i + 2) / (i + 1)`.
The product of the right-hand sides telescopes to `n + 1`.

More generally, if every element of `S` is at least `m` (with `2 ≤ m`), then

  ∏ p ∈ S, p / (p - 1) ≤ (m + S.card - 1) / (m - 1).

Main results:

* `prod_div_sub_one_le_card_add_one` : the bound with lower bound `2`;
* `prod_div_sub_one_le` : the general lower-bound form;
* `div_sub_one_antitone` : antitonicity of `t ↦ t / (t - 1)` on `[2, ∞)`.

Only distinctness, integrality and `2 ≤ p` are used: neither primality nor any analytic
input (prime number theorem, exponential bounds) enters.  The proof is an induction on the
maximum element; the maximum of a finset of `n` distinct integers that are all at least `m`
is at least `m + n`, which is exactly what makes the last factor small enough.

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.
-/
import Mathlib

namespace GoldbachCircleToolkit.DistinctRatioProduct

open Finset

/-- The map `t ↦ t / (t - 1)` is antitone on `[2, ∞)`. -/
theorem div_sub_one_antitone {a b : ℝ} (hb : 2 ≤ b) (hba : b ≤ a) :
    a / (a - 1) ≤ b / (b - 1) := by
  have hb1 : (0 : ℝ) < b - 1 := by linarith
  have ha1 : (0 : ℝ) < a - 1 := by linarith
  rw [div_le_div_iff₀ ha1 hb1]
  nlinarith

/-- Strong form of the distinct-ratio product bound, with an arbitrary lower bound `m ≥ 2`
for the elements of `S`. -/
theorem prod_div_sub_one_le (m : ℕ) (hm : 2 ≤ m) (S : Finset ℕ) (hS : ∀ p ∈ S, m ≤ p) :
    (∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1)) ≤
      ((m : ℝ) + (S.card : ℝ) - 1) / ((m : ℝ) - 1) := by
  induction S using Finset.induction_on_max with
  | empty =>
    have hm1 : (m : ℝ) - 1 ≠ 0 := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    simp [hm1]
  | insert a s ha ih =>
    have haS : ∀ p ∈ s, m ≤ p := fun p hp => hS p (mem_insert_of_mem hp)
    have ham : m ≤ a := hS a (mem_insert_self a s)
    have han : a ∉ s := fun h => absurd (ha a h) (lt_irrefl a)
    -- each factor is nonnegative
    have hterm : ∀ p ∈ s, (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        have h2p : 2 ≤ p := le_trans hm (haS p hp)
        exact_mod_cast h2p
      have hppos : (0 : ℝ) < (p : ℝ) := by linarith
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      exact (div_pos hppos hp1).le
    have hprod_nonneg : (0 : ℝ) ≤ ∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 1) :=
      Finset.prod_nonneg hterm
    -- the elements of `s` are distinct integers in `[m, a - 1]`
    have hcard : s.card ≤ a - m := by
      have hsub : s ⊆ Finset.Icc m (a - 1) := by
        intro p hp
        refine Finset.mem_Icc.mpr ⟨haS p hp, ?_⟩
        have hp : p < a := ha p hp
        omega
      calc s.card ≤ (Finset.Icc m (a - 1)).card := Finset.card_le_card hsub
        _ = a - m := by rw [Nat.card_Icc]; omega
    have hcard' : (m : ℝ) + (s.card : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast (show m + s.card ≤ a by omega)
    have hx2 : (2 : ℝ) ≤ (m : ℝ) + (s.card : ℝ) := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hsc : (0 : ℝ) ≤ (s.card : ℝ) := by positivity
      linarith
    have hfac : (a : ℝ) / ((a : ℝ) - 1) ≤
        ((m : ℝ) + (s.card : ℝ)) / ((m : ℝ) + (s.card : ℝ) - 1) :=
      div_sub_one_antitone hx2 hcard'
    have hxpos : (0 : ℝ) < ((m : ℝ) + (s.card : ℝ)) / ((m : ℝ) + (s.card : ℝ) - 1) := by
      refine div_pos ?_ ?_
      · linarith
      · linarith
    have hmul : (a : ℝ) / ((a : ℝ) - 1) * (∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 1))
        ≤ ((m : ℝ) + (s.card : ℝ)) / ((m : ℝ) + (s.card : ℝ) - 1) *
            (((m : ℝ) + (s.card : ℝ) - 1) / ((m : ℝ) - 1)) :=
      mul_le_mul hfac (ih haS) hprod_nonneg hxpos.le
    rw [prod_insert han, card_insert_of_notMem han, Nat.cast_add, Nat.cast_one]
    refine hmul.trans (le_of_eq ?_)
    have hm1 : (m : ℝ) - 1 ≠ 0 := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hmn : (m : ℝ) + (s.card : ℝ) - 1 ≠ 0 := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hsc : (0 : ℝ) ≤ (s.card : ℝ) := by positivity
      linarith
    have ha1 : (a : ℝ) - 1 ≠ 0 := by
      have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (le_trans hm ham)
      linarith
    field_simp
    ring

/-- For a finset `S` of distinct naturals with all elements at least `2`, the product of
`p / (p - 1)` over `S` is at most `S.card + 1`. -/
theorem prod_div_sub_one_le_card_add_one (S : Finset ℕ) (hs : ∀ p ∈ S, 2 ≤ p) :
    (∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1)) ≤ (S.card : ℝ) + 1 := by
  have h := prod_div_sub_one_le 2 (by norm_num) S hs
  have h2 : (((2 : ℕ) : ℝ) + (S.card : ℝ) - 1) / (((2 : ℕ) : ℝ) - 1) =
      (S.card : ℝ) + 1 := by
    rw [show (((2 : ℕ) : ℝ) - 1) = 1 by norm_num, div_one]
    ring
  rw [h2] at h
  exact h

end GoldbachCircleToolkit.DistinctRatioProduct
