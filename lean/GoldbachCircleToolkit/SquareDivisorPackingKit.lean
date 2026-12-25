import Mathlib.Order.Interval.Finset.Nat

/-!
# Counting integers with a large square divisor

Given a positive integer `n ≤ N` divisible by `q * q` with `q > z ≥ 1`,
write `n = r * (q * q)`. The integer `N / q + r` belongs to the interval
`(N / q, N / (q - 1)]`. These intervals are disjoint for distinct `q`.
The interval determines `q`, and the offset determines `r`.
This gives an injection into the positive integers up to `N / z`.

Original formalization by githubofhuo with OpenAI GPT-6 via Codex.
Released under the Apache License 2.0. See LICENSE.
-/

namespace GoldbachCircleToolkit.SquareDivisorPacking

open Finset

/-- A positive multiple of `q * q` up to `N` determines a point in the interval
between two consecutive integer quotients of `N`. -/
lemma square_slot {N q r : ℕ} (hq : 1 < q) (hr : 0 < r) (h : r * (q * q) ≤ N) :
    N / q < N / q + r ∧ N / q + r ≤ N / (q - 1) := by
  have hq₀ : 0 < q := by omega
  have hstep : r * q ≤ N / q := (Nat.le_div_iff_mul_le hq₀).mpr (by rwa [Nat.mul_assoc])
  refine ⟨by omega, (Nat.le_div_iff_mul_le (by omega : 0 < q - 1)).mpr ?_⟩
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.add_mul]
  have hu := Nat.div_mul_le_self N q
  omega

/-- An injective family of positive integers up to `N`, each divisible by
some square `q * q` with `z < q`, has at most `N / z` members. The base `q`
may be composite and need not be unique. -/
theorem square_packing {ι : Type*} (A : Finset ι) (v : ι → ℕ)
    {N z : ℕ} (hz : 1 ≤ z) (hv : Set.InjOn v ↑A)
    (h : ∀ a ∈ A, 0 < v a ∧ v a ≤ N ∧ ∃ q : ℕ, z < q ∧ q * q ∣ v a) :
    z * A.card ≤ N := by
  classical
  let q (a : ι) := if ha : a ∈ A then Classical.choose (h a ha).2.2 else 0
  let r (a : ι) := v a / (q a * q a)
  let f (a : ι) := N / q a + r a
  have data : ∀ a ∈ A, z < q a ∧ r a * (q a * q a) = v a ∧
      N / q a < f a ∧ f a ≤ N / (q a - 1) := by
    intro a ha
    have hf : z < q a ∧ q a * q a ∣ v a := by
      simp only [q, dite_eq_left ha]
      exact Classical.choose_spec (h a ha).2.2
    have he : r a * (q a * q a) = v a := Nat.div_mul_cancel hf.2
    have hq : 0 < q a := (Nat.zero_le z).trans_lt hf.1
    have hr : 0 < r a := Nat.div_pos (Nat.le_of_dvd (h a ha).1 hf.2) (Nat.mul_pos hq hq)
    exact ⟨hf.1, he, square_slot (hz.trans_lt hf.1) hr (he.trans_le (h a ha).2.1)⟩
  have hmono : ∀ a ∈ A, ∀ b ∈ A, q a < q b → f b < f a := by
    intro a ha b hb hab
    have hqa : 0 < q a := (Nat.zero_le z).trans_lt (data a ha).1
    calc
      f b ≤ N / (q b - 1) := (data b hb).2.2.2
      _ ≤ N / q a := Nat.div_le_div_left (by omega) hqa
      _ < f a := (data a ha).2.2.1
  have hcard : A.card ≤ (Ioc 0 (N / z)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro a ha
      obtain ⟨hqa, _, hl, hu⟩ := data a ha
      exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hl,
        hu.trans (Nat.div_le_div_left (by omega : z ≤ q a - 1) hz)⟩
    · intro a ha b hb he
      have heq : q a = q b := by
        rcases lt_trichotomy (q a) (q b) with hlt | heq | hgt
        · exact ((hmono a ha b hb hlt).ne he.symm).elim
        · exact heq
        · exact ((hmono b hb a ha hgt).ne he).elim
      have her : r a = r b := by
        unfold f at he
        rw [heq] at he
        exact Nat.add_left_cancel he
      apply hv ha hb
      rw [← (data a ha).2.1, ← (data b hb).2.1, heq, her]
  rw [Nat.card_Ioc, Nat.sub_zero] at hcard
  exact (Nat.mul_le_mul_left z hcard).trans (Nat.mul_div_le N z)

end GoldbachCircleToolkit.SquareDivisorPacking
