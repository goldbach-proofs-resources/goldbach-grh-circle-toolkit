/-
Copyright (c) 2026 the goldbach-proofs-resources contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Explicit counting bound for twin primes.

Elementary period counting modulo 105 = 3 * 5 * 7.  Only 15 of the 105 residue
classes avoid divisibility of both `n` and `n + 2` by 3, 5 and 7, and each class
holds at most `N / 105 + 1` elements, so the twin primes up to `N` number at most
`N / 7 + 15`.  This is the small primes part of the sieve picture, made fully
explicit; it is not a two dimensional Selberg main term.

Attribution: independently authored pure-Mathlib Lean 4.36.0 toolkit module
(zero upstream Conjectures dependencies; strictly standard axioms
[propext, Classical.choice, Quot.sound]).
-/
import Mathlib

/-!
# Twin primes are few: an explicit counting bound

For every `N`, the number of `n ∈ [10, N]` for which both `n` and `n + 2` are
prime is at most `N / 7 + 15`.

This is the elementary period-counting part of the sieve picture (the small
primes `3, 5, 7` alone), not a full Selberg main term: the admissible residues
modulo `105 = 3 * 5 * 7` number

`(3 - 2) * (5 - 2) * (7 - 2) = 15`,

i.e. `prod_{p in {3,5,7}} (p - 2)`, and the density is
`prod_{p in {3,5,7}} (1 - 2/p) = 1/7`.  Each residue class modulo `105`
contributes at most `N / 105 + 1` values `n ≤ N`, which gives the bound.

Numerically the bound is very slack (`1222` twin pairs below `10^5` against
`14300`), as expected: it only uses three primes.
-/

open Finset

namespace GoldbachCircleToolkit.TwinBound

/-- `n` survives the small primes `3, 5, 7` together with `n + 2`. -/
abbrev twinOk (n : ℕ) : Prop :=
  ¬ 3 ∣ n ∧ ¬ 3 ∣ (n + 2) ∧ ¬ 5 ∣ n ∧ ¬ 5 ∣ (n + 2) ∧ ¬ 7 ∣ n ∧ ¬ 7 ∣ (n + 2)

/-- Divisibility of `n % b + c` by `p`, for `p ∣ b`. -/
lemma dvd_mod_add_iff {p b n c : ℕ} (hb : p ∣ b) : (p ∣ n % b + c ↔ p ∣ n + c) := by
  have h1 : p ∣ b * (n / b) := dvd_trans hb (dvd_mul_right b _)
  have hle : b * (n / b) ≤ n := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self n b
  have hn : n = b * (n / b) + n % b := (Nat.div_add_mod n b).symm
  have h2 : b * (n / b) + (n % b + c) = n + c := by
    rw [← Nat.add_assoc, ← hn]
  constructor
  · intro h
    rw [← h2]
    exact dvd_add h1 h
  · intro h
    have hd : p ∣ (n + c) - b * (n / b) := Nat.dvd_sub h h1
    have heq : (n + c) - b * (n / b) = n % b + c := by
      rw [← h2, Nat.add_sub_cancel_left]
    rwa [heq] at hd

/-- Divisibility of `n % b` by `p`, for `p ∣ b`. -/
lemma dvd_mod_iff {p b n : ℕ} (hb : p ∣ b) : (p ∣ n % b ↔ p ∣ n) := by
  simpa using dvd_mod_add_iff (p := p) (b := b) (n := n) (c := 0) hb

/-- The condition only depends on `n` modulo `105`. -/
lemma twinOk_mod (n : ℕ) : twinOk (n % 105) ↔ twinOk n := by
  have h3 : (3 : ℕ) ∣ 105 := by norm_num
  have h5 : (5 : ℕ) ∣ 105 := by norm_num
  have h7 : (7 : ℕ) ∣ 105 := by norm_num
  unfold twinOk
  rw [dvd_mod_iff h3, dvd_mod_add_iff (c := 2) h3,
    dvd_mod_iff h5, dvd_mod_add_iff (c := 2) h5,
    dvd_mod_iff h7, dvd_mod_add_iff (c := 2) h7]

/-- The admissible residues modulo `105` number `15`. -/
lemma twinOk_adm_card : ((range 105).filter twinOk).card = 15 := by decide

/-- A prime `p` below a prime `n` does not divide `n`. -/
lemma not_dvd_of_prime_lt {p n : ℕ} (hpp : p.Prime) (hn : n.Prime) (hlt : p < n) :
    ¬ p ∣ n := by
  intro h
  rcases hn.eq_one_or_self_of_dvd p h with h1 | h1
  · exact hpp.ne_one h1
  · omega

/-- Twin primes above `7` survive `3, 5, 7`. -/
lemma twinOk_of_prime {n : ℕ} (hn10 : 10 ≤ n) (hp : n.Prime) (hq : (n + 2).Prime) :
    twinOk n := by
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact not_dvd_of_prime_lt h3 hp (by omega)
  · exact not_dvd_of_prime_lt h3 hq (by omega)
  · exact not_dvd_of_prime_lt h5 hp (by omega)
  · exact not_dvd_of_prime_lt h5 hq (by omega)
  · exact not_dvd_of_prime_lt h7 hp (by omega)
  · exact not_dvd_of_prime_lt h7 hq (by omega)

/-- In a fixed residue class modulo `105`, at most `N / 105 + 1` values `n ≤ N`. -/
lemma fiber_card_le (N r : ℕ) :
    ((Icc 10 N).filter (fun n => n % 105 = r)).card ≤ N / 105 + 1 := by
  have hinj : ∀ a ∈ (Icc 10 N).filter (fun n => n % 105 = r),
      ∀ b ∈ (Icc 10 N).filter (fun n => n % 105 = r),
      a / 105 = b / 105 → a = b := by
    intro a ha b hb hab
    have har : a % 105 = r := (mem_filter.mp ha).2
    have hbr : b % 105 = r := (mem_filter.mp hb).2
    calc a = 105 * (a / 105) + a % 105 := (Nat.div_add_mod a 105).symm
      _ = 105 * (b / 105) + b % 105 := by rw [hab, har, hbr]
      _ = b := Nat.div_add_mod b 105
  calc ((Icc 10 N).filter (fun n => n % 105 = r)).card
      ≤ (range (N / 105 + 1)).card := by
        refine card_le_card_of_injOn (fun n => n / 105) ?_ hinj
        intro a ha
        have haN : a ≤ N := (mem_Icc.mp (mem_filter.mp ha).1).2
        refine mem_range.mpr ?_
        exact Nat.lt_succ_of_le (Nat.div_le_div_right haN)
    _ = N / 105 + 1 := card_range _

/-- Twin primes up to `N` are at most `N / 7 + 15`. -/
theorem twin_prime_count_le (N : ℕ) :
    (((Icc 10 N).filter (fun n => n.Prime ∧ (n + 2).Prime)).card : ℝ) ≤ (N : ℝ) / 7 + 15 := by
  set S := (Icc 10 N).filter twinOk with hS
  have hsub : (Icc 10 N).filter (fun n => n.Prime ∧ (n + 2).Prime) ⊆ S := by
    intro n hn
    have hn10 : 10 ≤ n := (mem_Icc.mp (mem_filter.mp hn).1).1
    have hp : n.Prime := (mem_filter.mp hn).2.1
    have hq : (n + 2).Prime := (mem_filter.mp hn).2.2
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1, twinOk_of_prime hn10 hp hq⟩
  have hcard : ((Icc 10 N).filter (fun n => n.Prime ∧ (n + 2).Prime)).card ≤ S.card :=
    card_le_card hsub
  have hmap : ((S : Set ℕ)).MapsTo (fun n => n % 105) ((range 105).filter twinOk) := by
    intro n hn
    have htwin : twinOk n := (mem_filter.mp hn).2
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by norm_num)),
      (twinOk_mod n).mpr htwin⟩
  have hsum : S.card ≤ 15 * (N / 105 + 1) := by
    rw [card_eq_sum_card_fiberwise hmap]
    calc ∑ r ∈ (range 105).filter twinOk, (S.filter (fun n => n % 105 = r)).card
        ≤ ∑ r ∈ (range 105).filter twinOk, (N / 105 + 1) := by
          refine sum_le_sum fun r _ => ?_
          have hle : (S.filter (fun n => n % 105 = r)).card
              ≤ ((Icc 10 N).filter (fun n => n % 105 = r)).card := by
            refine card_le_card ?_
            intro n hn
            exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,
              (mem_filter.mp hn).2⟩
          exact le_trans hle (fiber_card_le N r)
      _ = ((range 105).filter twinOk).card * (N / 105 + 1) := by
          rw [sum_const, smul_eq_mul]
      _ = 15 * (N / 105 + 1) := by rw [twinOk_adm_card]
  have hstep : ((S.card : ℕ) : ℝ) ≤ 15 * ((N / 105 : ℕ) + 1 : ℝ) := by
    calc ((S.card : ℕ) : ℝ) ≤ ((15 * (N / 105 + 1) : ℕ) : ℝ) := by exact_mod_cast hsum
      _ = 15 * ((N / 105 : ℕ) + 1 : ℝ) := by push_cast; ring
  have hdiv : ((N / 105 : ℕ) : ℝ) ≤ (N : ℝ) / 105 := Nat.cast_div_le
  have hstep2 : 15 * ((N / 105 : ℕ) + 1 : ℝ) ≤ 15 * ((N : ℝ) / 105 + 1) := by
    nlinarith
  have hfinal : 15 * ((N : ℝ) / 105 + 1) = (N : ℝ) / 7 + 15 := by ring
  calc (((Icc 10 N).filter (fun n => n.Prime ∧ (n + 2).Prime)).card : ℝ)
      ≤ (S.card : ℝ) := by exact_mod_cast hcard
    _ ≤ 15 * ((N : ℝ) / 105 + 1) := le_trans hstep hstep2
    _ = (N : ℝ) / 7 + 15 := hfinal

/-!
# Sharper constant: the five prime counting bound

Adding `11` and `13` to the small prime test replaces the modulus `105` by
`15015 = 3 * 5 * 7 * 11 * 13`, the admissible class count `15` by
`15 * 9 * 11 = 1485`, and the constant `1/7` by `1485 / 15015 = 9/91`.
-/

/-- Neither `n` nor `n + 2` is divisible by `3, 5, 7, 11, 13`. -/
abbrev twinOk5 (n : ℕ) : Prop :=
  ¬ 3 ∣ n ∧ ¬ 3 ∣ (n + 2) ∧ ¬ 5 ∣ n ∧ ¬ 5 ∣ (n + 2) ∧ ¬ 7 ∣ n ∧ ¬ 7 ∣ (n + 2) ∧
    ¬ 11 ∣ n ∧ ¬ 11 ∣ (n + 2) ∧ ¬ 13 ∣ n ∧ ¬ 13 ∣ (n + 2)

/-- The condition only depends on `n` modulo `15015`. -/
lemma twinOk5_mod (n : ℕ) : twinOk5 (n % 15015) ↔ twinOk5 n := by
  have h3 : (3 : ℕ) ∣ 15015 := by norm_num
  have h5 : (5 : ℕ) ∣ 15015 := by norm_num
  have h7 : (7 : ℕ) ∣ 15015 := by norm_num
  have h11 : (11 : ℕ) ∣ 15015 := by norm_num
  have h13 : (13 : ℕ) ∣ 15015 := by norm_num
  unfold twinOk5
  rw [dvd_mod_iff h3, dvd_mod_add_iff (c := 2) h3,
    dvd_mod_iff h5, dvd_mod_add_iff (c := 2) h5,
    dvd_mod_iff h7, dvd_mod_add_iff (c := 2) h7,
    dvd_mod_iff h11, dvd_mod_add_iff (c := 2) h11,
    dvd_mod_iff h13, dvd_mod_add_iff (c := 2) h13]

set_option maxRecDepth 400000 in
/-- The admissible residues modulo `15015` number `1485`. -/
lemma twinOk5_adm_card : ((range 15015).filter twinOk5).card = 1485 := by
  decide

/-- Twin primes above `13` survive `3, 5, 7, 11, 13`. -/
lemma twinOk5_of_prime {n : ℕ} (hn14 : 14 ≤ n) (hp : n.Prime) (hq : (n + 2).Prime) :
    twinOk5 n := by
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact not_dvd_of_prime_lt h3 hp (by omega)
  · exact not_dvd_of_prime_lt h3 hq (by omega)
  · exact not_dvd_of_prime_lt h5 hp (by omega)
  · exact not_dvd_of_prime_lt h5 hq (by omega)
  · exact not_dvd_of_prime_lt h7 hp (by omega)
  · exact not_dvd_of_prime_lt h7 hq (by omega)
  · exact not_dvd_of_prime_lt h11 hp (by omega)
  · exact not_dvd_of_prime_lt h11 hq (by omega)
  · exact not_dvd_of_prime_lt h13 hp (by omega)
  · exact not_dvd_of_prime_lt h13 hq (by omega)

/-- In a fixed residue class modulo `15015`, at most `N / 15015 + 1` values `n ≤ N`. -/
lemma fiber_card_le_15015 (N r : ℕ) :
    ((Icc 14 N).filter (fun n => n % 15015 = r)).card ≤ N / 15015 + 1 := by
  have hinj : ∀ a ∈ (Icc 14 N).filter (fun n => n % 15015 = r),
      ∀ b ∈ (Icc 14 N).filter (fun n => n % 15015 = r),
      a / 15015 = b / 15015 → a = b := by
    intro a ha b hb hab
    have har : a % 15015 = r := (mem_filter.mp ha).2
    have hbr : b % 15015 = r := (mem_filter.mp hb).2
    calc a = 15015 * (a / 15015) + a % 15015 := (Nat.div_add_mod a 15015).symm
      _ = 15015 * (b / 15015) + b % 15015 := by rw [hab, har, hbr]
      _ = b := Nat.div_add_mod b 15015
  calc ((Icc 14 N).filter (fun n => n % 15015 = r)).card
      ≤ (range (N / 15015 + 1)).card := by
        refine card_le_card_of_injOn (fun n => n / 15015) ?_ hinj
        intro a ha
        have haN : a ≤ N := (mem_Icc.mp (mem_filter.mp ha).1).2
        refine mem_range.mpr ?_
        exact Nat.lt_succ_of_le (Nat.div_le_div_right haN)
    _ = N / 15015 + 1 := card_range _

/-- Twin primes up to `N` are at most `1485 * (N / 15015 + 1)`, i.e. about `0.0989 N`. -/
theorem twin_prime_count_le_five (N : ℕ) :
    (((Icc 14 N).filter (fun n => n.Prime ∧ (n + 2).Prime)).card : ℝ)
      ≤ 1485 * ((N : ℝ) / 15015 + 1) := by
  set S := (Icc 14 N).filter twinOk5 with hS
  have hsub : (Icc 14 N).filter (fun n => n.Prime ∧ (n + 2).Prime) ⊆ S := by
    intro n hn
    have hn14 : 14 ≤ n := (mem_Icc.mp (mem_filter.mp hn).1).1
    have hp : n.Prime := (mem_filter.mp hn).2.1
    have hq : (n + 2).Prime := (mem_filter.mp hn).2.2
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1, twinOk5_of_prime hn14 hp hq⟩
  have hcard : ((Icc 14 N).filter (fun n => n.Prime ∧ (n + 2).Prime)).card ≤ S.card :=
    card_le_card hsub
  have hmap : ((S : Set ℕ)).MapsTo (fun n => n % 15015) ((range 15015).filter twinOk5) := by
    intro n hn
    have htwin : twinOk5 n := (mem_filter.mp hn).2
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by norm_num)),
      (twinOk5_mod n).mpr htwin⟩
  have hsum : S.card ≤ 1485 * (N / 15015 + 1) := by
    rw [card_eq_sum_card_fiberwise hmap]
    calc ∑ r ∈ (range 15015).filter twinOk5, (S.filter (fun n => n % 15015 = r)).card
        ≤ ∑ r ∈ (range 15015).filter twinOk5, (N / 15015 + 1) := by
          refine sum_le_sum fun r _ => ?_
          have hle : (S.filter (fun n => n % 15015 = r)).card
              ≤ ((Icc 14 N).filter (fun n => n % 15015 = r)).card := by
            refine card_le_card ?_
            intro n hn
            exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,
              (mem_filter.mp hn).2⟩
          exact le_trans hle (fiber_card_le_15015 N r)
      _ = ((range 15015).filter twinOk5).card * (N / 15015 + 1) := by
          rw [sum_const, smul_eq_mul]
      _ = 1485 * (N / 15015 + 1) := by rw [twinOk5_adm_card]
  have hstep : ((S.card : ℕ) : ℝ) ≤ 1485 * ((N / 15015 : ℕ) + 1 : ℝ) := by
    calc ((S.card : ℕ) : ℝ) ≤ ((1485 * (N / 15015 + 1) : ℕ) : ℝ) := by exact_mod_cast hsum
      _ = 1485 * ((N / 15015 : ℕ) + 1 : ℝ) := by push_cast; ring
  have hdiv : ((N / 15015 : ℕ) : ℝ) ≤ (N : ℝ) / 15015 := Nat.cast_div_le
  have hstep2 : 1485 * ((N / 15015 : ℕ) + 1 : ℝ) ≤ 1485 * ((N : ℝ) / 15015 + 1) := by
    nlinarith
  calc (((Icc 14 N).filter (fun n => n.Prime ∧ (n + 2).Prime)).card : ℝ)
      ≤ (S.card : ℝ) := by exact_mod_cast hcard
    _ ≤ 1485 * ((N : ℝ) / 15015 + 1) := le_trans hstep hstep2

end GoldbachCircleToolkit.TwinBound
