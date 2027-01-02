/-
Copyright (c) 2026 Goldbach Circle Toolkit Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 Unconditional Closure of Deshouillers-Iwaniec (1982)
Lemma 2.6 / (2.18) and Proposition 3 (all three estimates (1.25), (1.26), (1.27)).

Contents:
  - Section 1: Prime-power character scaling, ZMod castHom fiber cardinalities,
    and unit square-root counts modulo p^B (both odd primes p and p = 2).
  - Section 2: General stationary phase for mod-p^(K/2) invariant restricted
    Kloosterman sums (even K = 2*B via DICuspStationaryPhaseKit, odd K = 2*B + 1
    via cubic-zero expansion and QuadraticGaussEnergy.gauss_energy_linear_finite
    for odd p, and direct counting for p = 2).
  - Section 3: Complete prime-power Weil bound for quadratically-restricted
    Kloosterman sums restrictedKloosterman p k r g m n for ALL primes p
    (including p = 2), ALL exponents k >= 1, ALL 0 <= r < k, and ALL frequencies
    m, n : ZMod (p^k), unifying K = 1 (KloostermanWeilPrimeKit) and K >= 2
    (trivial-vs-invariance dichotomy + stationary phase).
  - Section 4: Unified Case A (p^k | modulusOne) and Case B (p^k | modulusTwo,
    not p^k | modulusOne) reduction closing all 8 branches of DIWeilBranchKit,
    unconditional DI Lemma 2.6 / (2.18), unconditional DI Proposition 3 (1.25),
    and the unified DI Proposition 3 (1.25) + (1.26) + (1.27) theorem.

Depends ONLY on Mathlib and GoldbachCircleToolkit modules
(zero external axioms; strictly [propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib
import GoldbachCircleToolkit.KloostermanWeilPrimeKit
import GoldbachCircleToolkit.DICuspStationaryPhaseKit
import GoldbachCircleToolkit.DIProposition3Estimate127Kit
import GoldbachCircleToolkit.ArithmeticDivisorConstantsKit

public section

open scoped BigOperators Classical
open Finset GoldbachCircleToolkit.DICuspKloosterman GoldbachCircleToolkit.DIProposition3
open GoldbachCircleToolkit.DIProposition3Estimate127 GoldbachCircleToolkit.KloostermanWeilPrime

namespace GoldbachCircleToolkit
namespace DIProposition3Complete

/-! ## Section 1: Prime-Power Character Scaling, Cast Fibers, and Unit Square-Root Counts -/

private lemma ringEquivCongr_val {a b : ℕ} (h : a = b) (x : ZMod a) :
    (ZMod.ringEquivCongr h x).val = x.val := by
  subst h; cases a <;> rfl

private lemma ringEquivCongr_symm_val {a b : ℕ} (h : a = b) (x : ZMod b) :
    ((ZMod.ringEquivCongr h).symm x).val = x.val := by
  subst h; cases a <;> rfl

private lemma ringEquivCongr_castHom {a b c : ℕ} (hab : a = b) (hbc : b ∣ c) (x : ZMod c) :
    (ZMod.ringEquivCongr hab).symm (ZMod.castHom hbc (ZMod b) x) =
      ZMod.castHom (hab ▸ hbc) (ZMod a) x := by
  subst hab; cases a <;> rfl

private lemma castHom_ringEquivCongr {a b c : ℕ} (hbc : b = c) (hac : a ∣ c) (x : ZMod b) :
    ZMod.castHom hac (ZMod a) (ZMod.ringEquivCongr hbc x) =
      ZMod.castHom (hbc ▸ hac) (ZMod a) x := by
  subst hbc; cases b <;> rfl

private lemma castHom_ringEquivCongr_symm {a b c : ℕ} (hbc : b = c) (hab : a ∣ b) (x : ZMod c) :
    ZMod.castHom hab (ZMod a) ((ZMod.ringEquivCongr hbc).symm x) =
      ZMod.castHom (hbc ▸ hab) (ZMod a) x := by
  subst hbc; cases b <;> rfl

private lemma castHom_comp_apply {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c) (x : ZMod c) :
    ZMod.castHom hab (ZMod a) (ZMod.castHom hbc (ZMod b) x) =
      ZMod.castHom (hab.trans hbc) (ZMod a) x := by
  rw [← RingHom.comp_apply, ZMod.castHom_comp]

private lemma zmod4_odd_sq_ne_add_one (a y : ZMod 4)
    (ha : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a ≠ 0) :
    y ^ 2 ≠ a ^ 2 + 1 := by
  revert a y ha; decide

private lemma zmod2_eq_one_of_ne_zero (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  revert x hx; decide

private lemma zmod2_two_ne_one : (2 : ZMod 2) ≠ 1 := by decide

/-- Additive character scaling: `stdAddChar (N := p^(j+K)) (p^j * t) = stdAddChar (N := p^K) t`. -/
private lemma stdAddChar_primePow_mul {p j K : ℕ} [Fact p.Prime]
    [NeZero (p ^ (j + K))] [NeZero (p ^ K)] (t : ℤ) :
    ZMod.stdAddChar (((p ^ j : ℕ) : ZMod (p ^ (j + K))) * (t : ZMod (p ^ (j + K)))) =
      ZMod.stdAddChar (t : ZMod (p ^ K)) := by
  have hp : p.Prime := Fact.out
  have hpj : ((p ^ j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero j hp.ne_zero)
  have hcast : (((p ^ j : ℕ) : ZMod (p ^ (j + K))) * (t : ZMod (p ^ (j + K)))) =
      ((((p ^ j : ℕ) : ℤ) * t : ℤ) : ZMod (p ^ (j + K))) := by
    push_cast; rfl
  rw [hcast, stdAddChar_intCast_eq_phase, stdAddChar_intCast_eq_phase]
  congr 1
  rw [pow_add, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  field_simp [hpj]

/-- Every element of `ZMod a` has exact fiber cardinality `b / a` under `ZMod.castHom hd (ZMod a)`. -/
private lemma card_zmod_castHom_fiber {a b : ℕ} [NeZero a] [NeZero b] (hd : a ∣ b) (v : ZMod a) :
    ((Finset.univ : Finset (ZMod b)).filter (fun x => ZMod.castHom hd (ZMod a) x = v)).card =
      b / a := by
  have ha_pos : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have hba : a * (b / a) = b := Nat.mul_div_cancel' hd
  have hcard : (Finset.range (b / a)).card = b / a := Finset.card_range _
  rw [← hcard]
  symm
  refine Finset.card_bij (fun t _ => ((v.val + a * t : ℕ) : ZMod b)) ?_ ?_ ?_
  · intro t _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val]
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : t₁ < b / a := Finset.mem_range.mp ht₁
    have h2 : t₂ < b / a := Finset.mem_range.mp ht₂
    have hvlt : v.val < a := ZMod.val_lt v
    have hlt1 : v.val + a * t₁ < b := by
      calc
        v.val + a * t₁ < a + a * t₁ := Nat.add_lt_add_right hvlt _
        _ = a * (t₁ + 1) := by ring
        _ ≤ a * (b / a) := Nat.mul_le_mul_left a h1
        _ = b := hba
    have hlt2 : v.val + a * t₂ < b := by
      calc
        v.val + a * t₂ < a + a * t₂ := Nat.add_lt_add_right hvlt _
        _ = a * (t₂ + 1) := by ring
        _ ≤ a * (b / a) := Nat.mul_le_mul_left a h2
        _ = b := hba
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    exact Nat.eq_of_mul_eq_mul_left ha_pos (Nat.add_left_cancel hval)
  · intro x hx
    have hxv : ZMod.castHom hd (ZMod a) x = v := (Finset.mem_filter.mp hx).2
    have hmod : Nat.mod x.val a = v.val := by
      have h1 : (x.val : ZMod a) = v := by
        rw [← map_natCast (ZMod.castHom hd (ZMod a)), ZMod.natCast_zmod_val]
        exact hxv
      have h2 := congrArg ZMod.val h1
      rwa [ZMod.val_natCast] at h2
    let t : ℕ := x.val / a
    have hxlt : x.val < b := ZMod.val_lt x
    have ht_lt : t < b / a := by
      apply (Nat.div_lt_iff_lt_mul ha_pos).mpr
      rwa [mul_comm, hba]
    refine ⟨t, Finset.mem_range.mpr ht_lt, ?_⟩
    have hdiv : v.val + a * t = x.val := by
      rw [← hmod]
      exact Nat.mod_add_div x.val a
    rw [hdiv, ZMod.natCast_zmod_val]

/-- An element of `ZMod (p^k)` (`k >= 1`) is a unit iff its reduction mod `p` is nonzero. -/
private lemma isUnit_zmod_primePow_iff {p k : ℕ} [Fact p.Prime] [NeZero (p ^ k)]
    (hk : 1 ≤ k) (x : ZMod (p ^ k)) :
    IsUnit x ↔ ¬ p ∣ x.val := by
  have hp : p.Prime := Fact.out
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)

/-- Lifting invariance of unit-ness between `p^K` and `p^k` (`1 <= K <= k`). -/
private lemma isUnit_zmod_primePow_castHom_iff {p K k : ℕ} [Fact p.Prime]
    [NeZero (p ^ K)] [NeZero (p ^ k)] (hK : 1 ≤ K) (hKk : K ≤ k) (x : ZMod (p ^ k)) :
    IsUnit (ZMod.castHom (Nat.pow_dvd_pow p hKk) (ZMod (p ^ K)) x) ↔ IsUnit x := by
  have hp : p.Prime := Fact.out
  rw [isUnit_zmod_primePow_iff hK, isUnit_zmod_primePow_iff (by omega : 1 ≤ k)]
  have hval : (ZMod.castHom (Nat.pow_dvd_pow p hKk) (ZMod (p ^ K)) x).val = Nat.mod x.val (p ^ K) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast]
    rfl
  rw [hval]
  have hpK : p ∣ p ^ K := dvd_pow_self p (by omega)
  have hmod_dvd : p ∣ Nat.mod x.val (p ^ K) ↔ p ∣ x.val := by
    have hEq := Nat.mod_add_div x.val (p ^ K)
    constructor
    · intro h
      rw [← hEq]
      exact dvd_add h (dvd_mul_of_dvd_left hpK _)
    · intro h
      have h1 : p ∣ Nat.mod x.val (p ^ K) + p ^ K * (x.val / p ^ K) := hEq.symm ▸ h
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hpK _)).mp h1
  rw [hmod_dvd]

/-- For an odd prime `p` and `B >= 1`, any `c : ZMod (p^B)` has at most `2` unit square roots. -/
private lemma card_zmod_unit_sq_eq_le_odd {p B : ℕ} [Fact p.Prime] [NeZero (p ^ B)]
    (hp2 : p ≠ 2) (hB : 1 ≤ B) (c : ZMod (p ^ B)) :
    ((Finset.univ : Finset ((ZMod (p ^ B))ˣ)).filter (fun r : (ZMod (p ^ B))ˣ => (r : ZMod (p ^ B)) ^ 2 = c)).card ≤ 2 := by
  have hp : p.Prime := Fact.out
  let S := (Finset.univ : Finset ((ZMod (p ^ B))ˣ)).filter (fun r : (ZMod (p ^ B))ˣ => (r : ZMod (p ^ B)) ^ 2 = c)
  change S.card ≤ 2
  rcases S.eq_empty_or_nonempty with hemp | ⟨r₀, hr₀⟩
  · rw [hemp, Finset.card_empty]; omega
  · have hr₀_sq : (r₀ : ZMod (p ^ B)) ^ 2 = c := (Finset.mem_filter.mp hr₀).2
    have hsub : S ⊆ {r₀, -r₀} := by
      intro r hr
      have hr_sq : (r : ZMod (p ^ B)) ^ 2 = c := (Finset.mem_filter.mp hr).2
      have hprod : ((r : ZMod (p ^ B)) - (r₀ : ZMod (p ^ B))) *
          ((r : ZMod (p ^ B)) + (r₀ : ZMod (p ^ B))) = 0 := by
        calc
          ((r : ZMod (p ^ B)) - (r₀ : ZMod (p ^ B))) *
              ((r : ZMod (p ^ B)) + (r₀ : ZMod (p ^ B)))
              = (r : ZMod (p ^ B)) ^ 2 - (r₀ : ZMod (p ^ B)) ^ 2 := by ring
          _ = 0 := by rw [hr_sq, hr₀_sq, sub_self]
      let F := ZMod.castHom (dvd_pow_self p (by omega : B ≠ 0)) (ZMod p)
      have h2r₀_ne : F (2 * (r₀ : ZMod (p ^ B))) ≠ 0 := by
        rw [map_mul, map_ofNat]
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h0
          have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
          have hle := Nat.le_of_dvd (by decide) hd
          have hge := hp.two_le
          omega
        have hr₀_ne : F (r₀ : ZMod (p ^ B)) ≠ 0 := by
          have hu : IsUnit (F (r₀ : ZMod (p ^ B))) := r₀.isUnit.map F
          exact hu.ne_zero
        exact mul_ne_zero h2ne hr₀_ne
      have hor : F ((r : ZMod (p ^ B)) - (r₀ : ZMod (p ^ B))) ≠ 0 ∨
          F ((r : ZMod (p ^ B)) + (r₀ : ZMod (p ^ B))) ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply h2r₀_ne
        have hsum : ((r : ZMod (p ^ B)) + (r₀ : ZMod (p ^ B))) -
            ((r : ZMod (p ^ B)) - (r₀ : ZMod (p ^ B))) = 2 * (r₀ : ZMod (p ^ B)) := by ring
        rw [← hsum, map_sub, hboth.2, hboth.1, sub_self]
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hor with h1 | h2
      · right
        have hu : IsUnit ((r : ZMod (p ^ B)) - (r₀ : ZMod (p ^ B))) := by
          rw [isUnit_zmod_primePow_iff hB]
          intro hpd
          apply h1
          rw [← ZMod.natCast_zmod_val ((r : ZMod (p ^ B)) - (r₀ : ZMod (p ^ B))), map_natCast,
            ZMod.natCast_eq_zero_iff]
          exact hpd
        have hadd0 : (r : ZMod (p ^ B)) + (r₀ : ZMod (p ^ B)) = 0 :=
          hu.mul_right_inj.mp (hprod.trans (mul_zero _).symm)
        apply Units.ext
        rw [Units.val_neg]
        exact eq_neg_of_add_eq_zero_left hadd0
      · left
        have hu : IsUnit ((r : ZMod (p ^ B)) + (r₀ : ZMod (p ^ B))) := by
          rw [isUnit_zmod_primePow_iff hB]
          intro hpd
          apply h2
          rw [← ZMod.natCast_zmod_val ((r : ZMod (p ^ B)) + (r₀ : ZMod (p ^ B))), map_natCast,
            ZMod.natCast_eq_zero_iff]
          exact hpd
        have hsub0 : (r : ZMod (p ^ B)) - (r₀ : ZMod (p ^ B)) = 0 :=
          hu.mul_left_inj.mp (hprod.trans (zero_mul _).symm)
        exact Units.ext (sub_eq_zero.mp hsub0)
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

/-- For `p = 2` and `B >= 1`, any `c : ZMod (2^B)` has at most `1` (`B=1`), `2` (`B=2`),
    or `4` (`B>=3`) unit square roots. -/
private lemma card_zmod_unit_sq_eq_le_two {B : ℕ} [NeZero (2 ^ B)]
    (hB : 1 ≤ B) (c : ZMod (2 ^ B)) :
    ((Finset.univ : Finset ((ZMod (2 ^ B))ˣ)).filter (fun r : (ZMod (2 ^ B))ˣ => (r : ZMod (2 ^ B)) ^ 2 = c)).card ≤
      if B = 1 then 1 else if B = 2 then 2 else 4 := by
  let S := (Finset.univ : Finset ((ZMod (2 ^ B))ˣ)).filter (fun r : (ZMod (2 ^ B))ˣ => (r : ZMod (2 ^ B)) ^ 2 = c)
  change S.card ≤ _
  by_cases hB1 : B = 1
  · subst hB1
    rw [ite_eq_left rfl]
    refine (Finset.card_le_univ S).trans ?_
    rw [ZMod.card_units_eq_totient]
    decide
  · rw [ite_eq_right hB1]
    by_cases hB2 : B = 2
    · subst hB2
      rw [ite_eq_left rfl]
      refine (Finset.card_le_univ S).trans ?_
      rw [ZMod.card_units_eq_totient]
      decide
    · rw [ite_eq_right hB2]
      have hB3 : 3 ≤ B := by omega
      rcases S.eq_empty_or_nonempty with hemp | ⟨r₀, hr₀⟩
      · rw [hemp, Finset.card_empty]; omega
      · have hr₀_sq : (r₀ : ZMod (2 ^ B)) ^ 2 = c := (Finset.mem_filter.mp hr₀).2
        let half : ZMod (2 ^ B) := ((2 ^ (B - 1) : ℕ) : ZMod (2 ^ B))
        let T : Finset (ZMod (2 ^ B)) := {(r₀ : ZMod (2 ^ B)), (r₀ : ZMod (2 ^ B)) + half,
          -(r₀ : ZMod (2 ^ B)), -(r₀ : ZMod (2 ^ B)) + half}
        have hT_card : T.card ≤ 4 := by
          refine (Finset.card_insert_le _ _).trans ?_
          have h3 : ({(r₀ : ZMod (2 ^ B)) + half, -(r₀ : ZMod (2 ^ B)),
              -(r₀ : ZMod (2 ^ B)) + half} : Finset (ZMod (2 ^ B))).card ≤ 3 := by
            refine (Finset.card_insert_le _ _).trans ?_
            have h2 := Finset.card_insert_le (-(r₀ : ZMod (2 ^ B)))
              ({-(r₀ : ZMod (2 ^ B)) + half} : Finset (ZMod (2 ^ B)))
            simp at h2; omega
          omega
        refine (Finset.card_le_card_of_injOn (fun r : (ZMod (2 ^ B))ˣ => (r : ZMod (2 ^ B)))
          ?_ (fun _ _ _ _ h => Units.ext h)).trans hT_card
        intro r hr
        have hr_sq : (r : ZMod (2 ^ B)) ^ 2 = c := (Finset.mem_filter.mp hr).2
        have hprod : ((r : ZMod (2 ^ B)) - (r₀ : ZMod (2 ^ B))) *
            ((r : ZMod (2 ^ B)) + (r₀ : ZMod (2 ^ B))) = 0 := by
          calc
            ((r : ZMod (2 ^ B)) - (r₀ : ZMod (2 ^ B))) *
                ((r : ZMod (2 ^ B)) + (r₀ : ZMod (2 ^ B)))
                = (r : ZMod (2 ^ B)) ^ 2 - (r₀ : ZMod (2 ^ B)) ^ 2 := by ring
            _ = 0 := by rw [hr_sq, hr₀_sq, sub_self]
        -- Work in `ℤ` with `a = (r.val : ℤ)`, `b = (r₀.val : ℤ)`.
        let a : ℤ := ((r : ZMod (2 ^ B)).val : ℤ)
        let b : ℤ := ((r₀ : ZMod (2 ^ B)).val : ℤ)
        have ha_odd : ¬ (2 : ℤ) ∣ a := by
          intro h2
          have h2n : 2 ∣ (r : ZMod (2 ^ B)).val := Int.natCast_dvd_natCast.mp h2
          exact (isUnit_zmod_primePow_iff (p := 2) (k := B) hB _).mp r.isUnit h2n
        have hb_odd : ¬ (2 : ℤ) ∣ b := by
          intro h2
          have h2n : 2 ∣ (r₀ : ZMod (2 ^ B)).val := Int.natCast_dvd_natCast.mp h2
          exact (isUnit_zmod_primePow_iff (p := 2) (k := B) hB _).mp r₀.isUnit h2n
        have hdvd_prod : ((2 ^ B : ℕ) : ℤ) ∣ (a - b) * (a + b) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simpa [a, b, ZMod.natCast_zmod_val] using hprod
        have hnot4 : ¬ ((4 : ℤ) ∣ a - b ∧ (4 : ℤ) ∣ a + b) := by
          rintro ⟨h1, h2⟩
          have hsum : (4 : ℤ) ∣ 2 * b := by
            have := dvd_sub h2 h1
            rwa [show a + b - (a - b) = 2 * b by ring] at this
          have h2b : (2 : ℤ) ∣ b := by
            rcases hsum with ⟨k, hk⟩
            exact ⟨k, by linarith⟩
          exact hb_odd h2b
        have hpow_split : ((2 ^ B : ℕ) : ℤ) = 2 * ((2 ^ (B - 1) : ℕ) : ℤ) := by
          have : 2 ^ B = 2 * 2 ^ (B - 1) := by
            rw [← pow_succ', show B - 1 + 1 = B by omega]
          exact_mod_cast this
        have hcop_half : ∀ u : ℤ, (2 : ℤ) ∣ u → ¬ (4 : ℤ) ∣ u →
            ∀ v : ℤ, ((2 ^ B : ℕ) : ℤ) ∣ u * v → ((2 ^ (B - 1) : ℕ) : ℤ) ∣ v := by
          intro u hu2 hu4 v huv
          rcases hu2 with ⟨q, rfl⟩
          have hq_odd : ¬ (2 : ℤ) ∣ q := by
            rintro ⟨m, rfl⟩; exact hu4 ⟨m, by ring⟩
          rw [hpow_split, mul_assoc] at huv
          have hcancel : ((2 ^ (B - 1) : ℕ) : ℤ) ∣ q * v :=
            (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp huv
          have hcop : IsCoprime ((2 ^ (B - 1) : ℕ) : ℤ) q := by
            have h2cop : IsCoprime (2 : ℤ) q :=
              (Int.prime_two.coprime_iff_not_dvd).mpr hq_odd
            simpa [Nat.cast_pow] using h2cop.pow_left (m := B - 1)
          exact hcop.dvd_of_dvd_mul_left hcancel
        have hab_even : (2 : ℤ) ∣ a - b ∧ (2 : ℤ) ∣ a + b := by
          have ha_n : ¬ 2 ∣ (r : ZMod (2 ^ B)).val :=
            (isUnit_zmod_primePow_iff (p := 2) (k := B) hB _).mp r.isUnit
          have hb_n : ¬ 2 ∣ (r₀ : ZMod (2 ^ B)).val :=
            (isUnit_zmod_primePow_iff (p := 2) (k := B) hB _).mp r₀.isUnit
          rcases Nat.even_or_odd (r : ZMod (2 ^ B)).val with ⟨ka, hka⟩ | ⟨ka, hka⟩
          · exact False.elim (ha_n ⟨ka, by omega⟩)
          · rcases Nat.even_or_odd (r₀ : ZMod (2 ^ B)).val with ⟨kb, hkb⟩ | ⟨kb, hkb⟩
            · exact False.elim (hb_n ⟨kb, by omega⟩)
            · have ha_eq : a = 2 * (ka : ℤ) + 1 := by dsimp only [a]; exact_mod_cast hka
              have hb_eq : b = 2 * (kb : ℤ) + 1 := by dsimp only [b]; exact_mod_cast hkb
              exact ⟨⟨(ka : ℤ) - (kb : ℤ), by linarith⟩, ⟨(ka : ℤ) + (kb : ℤ) + 1, by linarith⟩⟩
        have hdvd_half : ((2 ^ (B - 1) : ℕ) : ℤ) ∣ a - b ∨ ((2 ^ (B - 1) : ℕ) : ℤ) ∣ a + b := by
          by_cases h4a : (4 : ℤ) ∣ a - b
          · left
            have h4b : ¬ (4 : ℤ) ∣ a + b := fun h => hnot4 ⟨h4a, h⟩
            exact hcop_half (a + b) hab_even.2 h4b (a - b) (by rwa [mul_comm])
          · right
            exact hcop_half (a - b) hab_even.1 h4a (a + b) hdvd_prod
        have hmem_of_dvd : ∀ w : ZMod (2 ^ B), ((2 ^ (B - 1) : ℕ) : ℤ) ∣
            ((w.val : ℤ)) → w = 0 ∨ w = half := by
          intro w hw
          rcases hw with ⟨q, hq⟩
          have hq_nat : ∃ t : ℕ, w.val = 2 ^ (B - 1) * t := by
            have hnn : 0 ≤ q := by
              have hpos : (0 : ℤ) < ((2 ^ (B - 1) : ℕ) : ℤ) := by positivity
              nlinarith [Int.natCast_nonneg w.val]
            refine ⟨q.toNat, ?_⟩
            have hcast : ((2 ^ (B - 1) * q.toNat : ℕ) : ℤ) = (w.val : ℤ) := by
              rw [Nat.cast_mul, Int.toNat_of_nonneg hnn, ← hq]
            exact_mod_cast hcast.symm
          rcases hq_nat with ⟨t, ht⟩
          have hwlt : w.val < 2 ^ B := ZMod.val_lt w
          have htlt : t < 2 := by
            have : 2 ^ (B - 1) * t < 2 ^ (B - 1) * 2 := by
              rw [← ht, ← pow_succ, show B - 1 + 1 = B by omega]; exact hwlt
            exact Nat.lt_of_mul_lt_mul_left this
          have h01 : t = 0 ∨ t = 1 := by omega
          rcases h01 with rfl | rfl
          · left
            rw [← ZMod.natCast_zmod_val w, ht]; simp
          · right
            rw [← ZMod.natCast_zmod_val w, ht, mul_one]
        rcases hdvd_half with hsub_d | hadd_d
        · have hw : ((2 ^ (B - 1) : ℕ) : ℤ) ∣ (((r : ZMod (2 ^ B)) - (r₀ : ZMod (2 ^ B))).val : ℤ) := by
            have hmod : Int.ModEq ((2 ^ (B - 1) : ℕ) : ℤ)
                (((r : ZMod (2 ^ B)) - (r₀ : ZMod (2 ^ B))).val : ℤ) (a - b) := by
              rw [← ZMod.intCast_eq_intCast_iff]
              let Fh := ZMod.castHom (Nat.pow_dvd_pow 2 (by omega : B - 1 ≤ B)) (ZMod (2 ^ (B - 1)))
              have hval_F : ∀ z : ZMod (2 ^ B), ((z.val : ℤ) : ZMod (2 ^ (B - 1))) = Fh z := fun z => by
                rw [Int.cast_natCast, ← map_natCast Fh, ZMod.natCast_zmod_val]
              rw [hval_F, map_sub, Int.cast_sub, ← hval_F, ← hval_F]
            exact Int.dvd_iff_emod_eq_zero.mpr (by rw [hmod, Int.dvd_iff_emod_eq_zero.mp hsub_d])
          rcases hmem_of_dvd _ hw with h0 | hh
          · have hr_eq : (r : ZMod (2 ^ B)) = (r₀ : ZMod (2 ^ B)) := sub_eq_zero.mp h0
            simp [T, hr_eq]
          · have hr_eq : (r : ZMod (2 ^ B)) = (r₀ : ZMod (2 ^ B)) + half := by
              linear_combination hh
            simp [T, hr_eq]
        · have hw : ((2 ^ (B - 1) : ℕ) : ℤ) ∣ (((r : ZMod (2 ^ B)) + (r₀ : ZMod (2 ^ B))).val : ℤ) := by
            have hmod : Int.ModEq ((2 ^ (B - 1) : ℕ) : ℤ)
                (((r : ZMod (2 ^ B)) + (r₀ : ZMod (2 ^ B))).val : ℤ) (a + b) := by
              rw [← ZMod.intCast_eq_intCast_iff]
              let Fh := ZMod.castHom (Nat.pow_dvd_pow 2 (by omega : B - 1 ≤ B)) (ZMod (2 ^ (B - 1)))
              have hval_F : ∀ z : ZMod (2 ^ B), ((z.val : ℤ) : ZMod (2 ^ (B - 1))) = Fh z := fun z => by
                rw [Int.cast_natCast, ← map_natCast Fh, ZMod.natCast_zmod_val]
              rw [hval_F, map_add, Int.cast_add, ← hval_F, ← hval_F]
            exact Int.dvd_iff_emod_eq_zero.mpr (by rw [hmod, Int.dvd_iff_emod_eq_zero.mp hadd_d])
          rcases hmem_of_dvd _ hw with h0 | hh
          · have hr_eq : (r : ZMod (2 ^ B)) = -(r₀ : ZMod (2 ^ B)) := eq_neg_of_add_eq_zero_left h0
            simp [T, hr_eq]
          · have hr_eq : (r : ZMod (2 ^ B)) = -(r₀ : ZMod (2 ^ B)) + half := by
              linear_combination hh
            simp [T, hr_eq]

/-! ## Section 2: General Stationary Phase for `mod p^(K/2)` Invariant Restricted Sums -/

/-- Exact cubic-zero expansion of the Kloosterman phase (`t^3 = 0`), generalizing the quadratic
    `t^2 = 0` expansion `DICuspKloosterman.kloostermanPhase_add_squareZero` to odd prime-power
    exponents `K = 2*B + 1`. -/
theorem kloostermanPhase_add_cubeZero {d : ℕ} (u : (ZMod d)ˣ)
    (t m n : ZMod d) (ht : t ^ 3 = 0) :
    m * ((u : ZMod d) + t)⁻¹ + n * ((u : ZMod d) + t) =
      (m * (↑u⁻¹ : ZMod d) + n * (u : ZMod d)) +
        (n - m * (↑u⁻¹ : ZMod d) ^ 2) * t +
        (m * (↑u⁻¹ : ZMod d) ^ 3) * t ^ 2 := by
  have hmul : ((u : ZMod d) + t) *
      ((↑u⁻¹ : ZMod d) - (↑u⁻¹ : ZMod d) ^ 2 * t + (↑u⁻¹ : ZMod d) ^ 3 * t ^ 2) = 1 := by
    have hv : (u : ZMod d) * (↑u⁻¹ : ZMod d) = 1 := u.mul_inv
    calc
      ((u : ZMod d) + t) *
          ((↑u⁻¹ : ZMod d) - (↑u⁻¹ : ZMod d) ^ 2 * t + (↑u⁻¹ : ZMod d) ^ 3 * t ^ 2)
          = (u : ZMod d) * (↑u⁻¹ : ZMod d) +
            t * (↑u⁻¹ : ZMod d) * (1 - (u : ZMod d) * (↑u⁻¹ : ZMod d)) -
            t ^ 2 * (↑u⁻¹ : ZMod d) ^ 2 * (1 - (u : ZMod d) * (↑u⁻¹ : ZMod d)) +
            (↑u⁻¹ : ZMod d) ^ 3 * t ^ 3 := by ring
      _ = 1 := by rw [hv, ht]; ring
  rw [ZMod.inv_eq_of_mul_eq_one d _ _ hmul]
  ring

/-- Restricted Kloosterman sum over units `u : (ZMod (p^K))ˣ` whose restriction `W` depends
    only on `u mod p^(K/2)`. -/
noncomputable def modBRestrictedSum (p K : ℕ) [NeZero (p ^ K)] [NeZero (p ^ (K / 2))]
    (W : ZMod (p ^ (K / 2)) → Prop) (m n : ZMod (p ^ K)) : ℂ :=
  ∑ u ∈ (Finset.univ : Finset ((ZMod (p ^ K))ˣ)).filter (fun u : (ZMod (p ^ K))ˣ =>
      W (ZMod.castHom (Nat.pow_dvd_pow p (Nat.div_le_self K 2)) (ZMod (p ^ (K / 2)))
        (u : ZMod (p ^ K)))),
    ZMod.stdAddChar (m * (↑u⁻¹ : ZMod (p ^ K)) + n * (u : ZMod (p ^ K)))

/-- Helper: stationary-root count in `(ZMod (p^B))ˣ` for `F n * r^2 = F m` when `¬ (p ∣ m ∧ p ∣ n)`. -/
private lemma card_stationary_roots_le {p K B : ℕ} [Fact p.Prime] [NeZero (p ^ K)] [NeZero (p ^ B)]
    (hB : 1 ≤ B) (hBK : B ≤ K) {m n : ZMod (p ^ K)}
    (hprim : ¬ (p ∣ m.val ∧ p ∣ n.val)) :
    let F := ZMod.castHom (Nat.pow_dvd_pow p hBK) (ZMod (p ^ B))
    ((Finset.univ : Finset ((ZMod (p ^ B))ˣ)).filter (fun r : (ZMod (p ^ B))ˣ => F n * (r : ZMod (p ^ B)) ^ 2 = F m)).card ≤
      if p = 2 then (if B = 1 then 1 else if B = 2 then 2 else 4) else 2 := by
  dsimp only
  let F := ZMod.castHom (Nat.pow_dvd_pow p hBK) (ZMod (p ^ B))
  let R := (Finset.univ : Finset ((ZMod (p ^ B))ˣ)).filter (fun r : (ZMod (p ^ B))ˣ => F n * (r : ZMod (p ^ B)) ^ 2 = F m)
  change R.card ≤ _
  by_cases hn_u : IsUnit (F n)
  · rcases hn_u with ⟨un, hun⟩
    have hR_eq : R = (Finset.univ : Finset ((ZMod (p ^ B))ˣ)).filter
        (fun r : (ZMod (p ^ B))ˣ => (r : ZMod (p ^ B)) ^ 2 = (↑un⁻¹ : ZMod (p ^ B)) * F m) := by
      ext r
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        rw [← hun] at h
        calc
          (r : ZMod (p ^ B)) ^ 2 = ((↑un⁻¹ : ZMod (p ^ B)) * (un : ZMod (p ^ B))) *
              (r : ZMod (p ^ B)) ^ 2 := by rw [un.inv_mul, one_mul]
          _ = (↑un⁻¹ : ZMod (p ^ B)) * ((un : ZMod (p ^ B)) * (r : ZMod (p ^ B)) ^ 2) := by ring
          _ = (↑un⁻¹ : ZMod (p ^ B)) * F m := by rw [h]
      · intro h
        rw [← hun, h, ← mul_assoc, un.mul_inv, one_mul]
    rw [hR_eq]
    by_cases hp2 : p = 2
    · subst hp2
      rw [ite_eq_left rfl]
      exact card_zmod_unit_sq_eq_le_two hB _
    · rw [ite_eq_right hp2]
      exact card_zmod_unit_sq_eq_le_odd hp2 hB _
  · -- `F n` is not a unit, so `p ∣ n.val`; by `hprim`, `p ∤ m.val`, so `F m` IS a unit!
    -- Hence `F n * r^2 = F m` has ZERO solutions!
    have hn_dvd : p ∣ n.val := by
      by_contra hnd
      exact hn_u ((isUnit_zmod_primePow_castHom_iff hB hBK n).mpr
        ((isUnit_zmod_primePow_iff (by omega : 1 ≤ K) n).mpr hnd))
    have hm_ndvd : ¬ p ∣ m.val := fun hmd => hprim ⟨hmd, hn_dvd⟩
    have hm_u : IsUnit (F m) :=
      (isUnit_zmod_primePow_castHom_iff hB hBK m).mpr
        ((isUnit_zmod_primePow_iff (by omega : 1 ≤ K) m).mpr hm_ndvd)
    have hemp : R = ∅ := by
      ext r
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      apply hn_u
      have h1 : IsUnit (F n * (r : ZMod (p ^ B)) ^ 2) := h.symm ▸ hm_u
      exact isUnit_of_mul_isUnit_left h1
    rw [hemp, Finset.card_empty]
    split_ifs <;> omega

/-- Even prime-power stationary phase: `K = 2 * B` (`B >= 1`), primitive `(m, n)`. -/
theorem norm_modBRestrictedSum_le_even {p B : ℕ} [Fact p.Prime]
    [NeZero (p ^ (2 * B))] [NeZero (p ^ ((2 * B) / 2))]
    (hB : 1 ≤ B) (W : ZMod (p ^ ((2 * B) / 2)) → Prop) {m n : ZMod (p ^ (2 * B))}
    (hprim : ¬ (p ∣ m.val ∧ p ∣ n.val)) :
    ‖modBRestrictedSum p (2 * B) W m n‖ ≤
      ((2 * B + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ (2 * B) : ℕ) : ℝ) := by
  have hp : p.Prime := Fact.out
  have hdiv : (2 * B) / 2 = B := by omega
  have hpow : p ^ (2 * B) = p ^ B * p ^ B := by rw [← pow_add, two_mul]
  let _ : NeZero (p ^ B) := ⟨pow_ne_zero B hp.ne_zero⟩
  let _ : NeZero (p ^ B * p ^ B) := ⟨mul_ne_zero (pow_ne_zero B hp.ne_zero) (pow_ne_zero B hp.ne_zero)⟩
  -- Rewrite via `hdiv` and `hpow` to apply `restrictedKloosterman_square_eq_stationary`.
  suffices hgoal : ∀ (W' : ZMod (p ^ B) → Prop) (m' n' : ZMod (p ^ B * p ^ B)),
      ¬ (p ∣ m'.val ∧ p ∣ n'.val) →
      ‖∑ u ∈ (Finset.univ : Finset ((ZMod (p ^ B * p ^ B))ˣ)).filter (fun u : (ZMod (p ^ B * p ^ B))ˣ =>
          W' (ZMod.castHom (dvd_mul_right (p ^ B) (p ^ B)) (ZMod (p ^ B)) (u : ZMod (p ^ B * p ^ B)))),
        ZMod.stdAddChar (m' * (↑u⁻¹ : ZMod (p ^ B * p ^ B)) + n' * (u : ZMod (p ^ B * p ^ B)))‖ ≤
        ((2 * B + 1 : ℕ) : ℝ) * (p ^ B : ℝ) by
    have hsqrt : Real.sqrt ((p ^ (2 * B) : ℕ) : ℝ) = (p ^ B : ℝ) := by
      rw [Nat.cast_pow, show 2 * B = B * 2 by ring, pow_mul, Real.sqrt_sq (by positivity)]
    rw [hsqrt]
    let eK : ZMod (p ^ (2 * B)) ≃+* ZMod (p ^ B * p ^ B) := ZMod.ringEquivCongr hpow
    let eB : ZMod (p ^ ((2 * B) / 2)) ≃+* ZMod (p ^ B) := ZMod.ringEquivCongr (congrArg (p ^ ·) hdiv)
    let W' : ZMod (p ^ B) → Prop := fun x => W (eB.symm x)
    let m' : ZMod (p ^ B * p ^ B) := eK m
    let n' : ZMod (p ^ B * p ^ B) := eK n
    have hm'_val : m'.val = m.val := ringEquivCongr_val hpow m
    have hn'_val : n'.val = n.val := ringEquivCongr_val hpow n
    have hsum_eq : modBRestrictedSum p (2 * B) W m n =
        ∑ u ∈ (Finset.univ : Finset ((ZMod (p ^ B * p ^ B))ˣ)).filter (fun u : (ZMod (p ^ B * p ^ B))ˣ =>
            W' (ZMod.castHom (dvd_mul_right (p ^ B) (p ^ B)) (ZMod (p ^ B)) (u : ZMod (p ^ B * p ^ B)))),
          ZMod.stdAddChar (m' * (↑u⁻¹ : ZMod (p ^ B * p ^ B)) + n' * (u : ZMod (p ^ B * p ^ B))) := by
      unfold modBRestrictedSum
      refine Finset.sum_bij (fun u _ => Units.map eK.toMonoidHom u) ?_ ?_ ?_ ?_
      · intro u hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hW := (Finset.mem_filter.mp hu).2
        dsimp only [W']
        have hcomm : eB.symm (ZMod.castHom (dvd_mul_right (p ^ B) (p ^ B)) (ZMod (p ^ B))
            (eK (u : ZMod (p ^ (2 * B))))) =
            ZMod.castHom (Nat.pow_dvd_pow p (Nat.div_le_self (2 * B) 2))
              (ZMod (p ^ ((2 * B) / 2))) (u : ZMod (p ^ (2 * B))) := by
          dsimp only [eB, eK]
          rw [castHom_ringEquivCongr, ringEquivCongr_castHom]
        change W (eB.symm (ZMod.castHom (dvd_mul_right (p ^ B) (p ^ B)) (ZMod (p ^ B))
            (eK (u : ZMod (p ^ (2 * B))))))
        rw [hcomm]; exact hW
      · intro u₁ _ u₂ _ heq
        apply Units.ext
        exact eK.injective (congrArg Units.val heq)
      · intro v hv
        let u : (ZMod (p ^ (2 * B)))ˣ := Units.map eK.symm.toMonoidHom v
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hW := (Finset.mem_filter.mp hv).2
          dsimp only [W'] at hW
          have hcomm : ZMod.castHom (Nat.pow_dvd_pow p (Nat.div_le_self (2 * B) 2))
              (ZMod (p ^ ((2 * B) / 2))) (eK.symm (v : ZMod (p ^ B * p ^ B))) =
              eB.symm (ZMod.castHom (dvd_mul_right (p ^ B) (p ^ B)) (ZMod (p ^ B))
                (v : ZMod (p ^ B * p ^ B))) := by
            dsimp only [eB, eK]
            rw [ringEquivCongr_castHom, castHom_ringEquivCongr_symm]
          change W (ZMod.castHom (Nat.pow_dvd_pow p (Nat.div_le_self (2 * B) 2))
              (ZMod (p ^ ((2 * B) / 2))) (eK.symm (v : ZMod (p ^ B * p ^ B))))
          rw [hcomm]; exact hW
        · apply Units.ext; simp [u]
      · intro u _
        have hval_eq : (m * (↑u⁻¹ : ZMod (p ^ (2 * B))) + n * (u : ZMod (p ^ (2 * B)))).val =
            (m' * (↑(Units.map eK.toMonoidHom u)⁻¹ : ZMod (p ^ B * p ^ B)) +
              n' * ((Units.map eK.toMonoidHom u : (ZMod (p ^ B * p ^ B))ˣ) : ZMod (p ^ B * p ^ B))).val := by
          have hmap : eK (m * (↑u⁻¹ : ZMod (p ^ (2 * B))) + n * (u : ZMod (p ^ (2 * B)))) =
              m' * (↑(Units.map eK.toMonoidHom u)⁻¹ : ZMod (p ^ B * p ^ B)) +
              n' * ((Units.map eK.toMonoidHom u : (ZMod (p ^ B * p ^ B))ˣ) : ZMod (p ^ B * p ^ B)) := by
            simp [m', n']
          rw [← hmap]
          exact (ringEquivCongr_val hpow _).symm
        conv_lhs => rw [← ZMod.natCast_zmod_val (m * _ + n * _), ← Int.cast_natCast,
          stdAddChar_intCast_eq_phase]
        conv_rhs => rw [← ZMod.natCast_zmod_val (m' * _ + n' * _), ← Int.cast_natCast,
          stdAddChar_intCast_eq_phase]
        rw [hval_eq]; congr 1; congr 1; exact_mod_cast hpow
    rw [hsum_eq]
    exact hgoal W' m' n' (by rwa [hm'_val, hn'_val])
  -- Prove `hgoal` directly via `restrictedKloosterman_square_eq_stationary`!
  intro W' m' n' hprim'
  let a := p ^ B
  let F := ZMod.castHom (dvd_mul_right a a) (ZMod a)
  have hunit_iff : ∀ x : ZMod (a * a),
      IsUnit x ↔ IsUnit (((F x).val : ℕ) : ZMod (a * a)) := by
    intro x
    have heqF : F (((F x).val : ℕ) : ZMod (a * a)) = F x := by
      rw [map_natCast, ZMod.natCast_zmod_val]
    have h1 : ∀ y : ZMod (a * a), IsUnit y ↔ IsUnit (F y) := by
      intro y
      let e : ZMod (p ^ (2 * B)) ≃+* ZMod (a * a) := ZMod.ringEquivCongr hpow
      have hx := isUnit_zmod_primePow_castHom_iff (p := p) (K := B) (k := 2 * B) hB (by omega) (e.symm y)
      have hL : ZMod.castHom (Nat.pow_dvd_pow p (by omega : B ≤ 2 * B)) (ZMod (p ^ B)) (e.symm y) = F y :=
        castHom_ringEquivCongr_symm hpow (Nat.pow_dvd_pow p (by omega : B ≤ 2 * B)) y
      rw [hL] at hx
      rw [hx]
      constructor
      · intro hu; exact hu.map e.symm
      · intro hu; simpa using hu.map e
    rw [h1 x, h1 (((F x).val : ℕ) : ZMod (a * a)), heqF]
  have hrew : (∑ u ∈ (Finset.univ : Finset ((ZMod (a * a))ˣ)).filter (fun u : (ZMod (a * a))ˣ => W' (F (u : ZMod (a * a)))),
        ZMod.stdAddChar (m' * (↑u⁻¹ : ZMod (a * a)) + n' * (u : ZMod (a * a)))) =
      ∑ x : ZMod (a * a), if W' (F x) ∧ IsUnit (((F x).val : ℕ) : ZMod (a * a))
        then ZMod.stdAddChar (m' * x⁻¹ + n' * x) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun u _ => (u : ZMod (a * a))) ?_ ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2,
        (hunit_iff (u : ZMod (a * a))).mp u.isUnit⟩
    · intro u₁ _ u₂ _ h; exact Units.ext h
    · intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hW, hu⟩
      rcases (hunit_iff x).mpr hu with ⟨u, rfl⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩, rfl⟩
    · intro u _
      rw [ZMod.inv_eq_of_mul_eq_one (a * a) (u : ZMod (a * a)) (↑u⁻¹ : ZMod (a * a)) u.mul_inv]
  rw [hrew, restrictedKloosterman_square_eq_stationary W' m' n', norm_mul, Complex.norm_natCast]
  -- Bound the stationary sum by the number of stationary unit roots mod `p^B`!
  let R := (Finset.univ : Finset ((ZMod (p ^ B))ˣ)).filter
    (fun r : (ZMod (p ^ B))ˣ => F n' * (r : ZMod (p ^ B)) ^ 2 = F m')
  have hsum_le : ‖∑ r : ZMod a,
      if W' r ∧ IsUnit ((r.val : ℕ) : ZMod (a * a)) ∧ F n' * r ^ 2 = F m'
        then ZMod.stdAddChar (m' * (r.val : ZMod (a * a))⁻¹ + n' * (r.val : ZMod (a * a)))
        else 0‖ ≤ (R.card : ℝ) := by
    rw [← Finset.sum_filter]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_stdAddChar, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_le : ((Finset.univ : Finset (ZMod a)).filter
        (fun r => W' r ∧ IsUnit ((r.val : ℕ) : ZMod (a * a)) ∧ F n' * r ^ 2 = F m')).card ≤ R.card := by
      refine Finset.card_le_card_of_injOn (fun r =>
          if hu : IsUnit r then hu.unit else 1) ?_ ?_
      · intro r hr
        rcases (Finset.mem_filter.mp hr).2 with ⟨_, hu_aa, hstat⟩
        have hu_r : IsUnit r := by
          have := hu_aa.map F
          rwa [map_natCast, ZMod.natCast_zmod_val] at this
        simp only [dite_eq_left hu_r]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hstat⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        have hu₁ : IsUnit r₁ := by
          have := (Finset.mem_filter.mp hr₁).2.2.1.map F
          rwa [map_natCast, ZMod.natCast_zmod_val] at this
        have hu₂ : IsUnit r₂ := by
          have := (Finset.mem_filter.mp hr₂).2.2.1.map F
          rwa [map_natCast, ZMod.natCast_zmod_val] at this
        simp only [dite_eq_left hu₁, dite_eq_left hu₂] at heq
        have hv := congrArg Units.val heq
        simpa using hv
    exact_mod_cast hcard_le
  -- Bound `R.card <= 2 * B + 1` using `card_stationary_roots_le`!
  have hR_le : R.card ≤ 2 * B + 1 := by
    let eK : ZMod (p ^ (2 * B)) ≃+* ZMod (a * a) := ZMod.ringEquivCongr hpow
    have hprim_e : ¬ (p ∣ (eK.symm m').val ∧ p ∣ (eK.symm n').val) := by
      have hm_v : (eK.symm m').val = m'.val := ringEquivCongr_symm_val hpow m'
      have hn_v : (eK.symm n').val = n'.val := ringEquivCongr_symm_val hpow n'
      rwa [hm_v, hn_v]
    have hFm : ZMod.castHom (Nat.pow_dvd_pow p (by omega : B ≤ 2 * B)) (ZMod (p ^ B)) (eK.symm m') = F m' :=
      castHom_ringEquivCongr_symm hpow (Nat.pow_dvd_pow p (by omega : B ≤ 2 * B)) m'
    have hFn : ZMod.castHom (Nat.pow_dvd_pow p (by omega : B ≤ 2 * B)) (ZMod (p ^ B)) (eK.symm n') = F n' :=
      castHom_ringEquivCongr_symm hpow (Nat.pow_dvd_pow p (by omega : B ≤ 2 * B)) n'
    have hbd := card_stationary_roots_le (p := p) (K := 2 * B) (B := B) hB (by omega) hprim_e
    dsimp only at hbd
    rw [hFm, hFn] at hbd
    refine hbd.trans ?_
    by_cases hp2 : p = 2
    · rw [ite_eq_left hp2]
      by_cases hB1 : B = 1
      · rw [ite_eq_left hB1]; omega
      · rw [ite_eq_right hB1]
        by_cases hB2 : B = 2
        · rw [ite_eq_left hB2]; omega
        · rw [ite_eq_right hB2]; omega
    · rw [ite_eq_right hp2]; omega
  calc
    (a : ℝ) * ‖∑ r : ZMod a, _‖ ≤ (a : ℝ) * (R.card : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
    _ ≤ (a : ℝ) * ((2 * B + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hR_le) (Nat.cast_nonneg _)
    _ = ((2 * B + 1 : ℕ) : ℝ) * (p ^ B : ℝ) := by dsimp [a]; push_cast; ring

/-- Odd prime-power stationary phase: `K = 2 * B + 1` (`B >= 1`), primitive `(m, n)`. -/
theorem norm_modBRestrictedSum_le_odd {p B : ℕ} [Fact p.Prime]
    [NeZero (p ^ (2 * B + 1))] [NeZero (p ^ ((2 * B + 1) / 2))]
    (hB : 1 ≤ B) (W : ZMod (p ^ ((2 * B + 1) / 2)) → Prop) {m n : ZMod (p ^ (2 * B + 1))}
    (hprim : ¬ (p ∣ m.val ∧ p ∣ n.val)) :
    ‖modBRestrictedSum p (2 * B + 1) W m n‖ ≤
      ((2 * B + 2 : ℕ) : ℝ) * Real.sqrt ((p ^ (2 * B + 1) : ℕ) : ℝ) := by
  have hp : p.Prime := Fact.out
  have hdiv : (2 * B + 1) / 2 = B := by omega
  let _ : NeZero (p ^ B) := ⟨pow_ne_zero B hp.ne_zero⟩
  let _ : NeZero (p ^ (B + 1)) := ⟨pow_ne_zero (B + 1) hp.ne_zero⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let K : ℕ := 2 * B + 1
  let eB : ZMod (p ^ ((2 * B + 1) / 2)) ≃+* ZMod (p ^ B) := ZMod.ringEquivCongr (congrArg (p ^ ·) hdiv)
  let W' : ZMod (p ^ B) → Prop := fun x => W (eB.symm x)
  let F_B : ZMod (p ^ K) →+* ZMod (p ^ B) := ZMod.castHom (Nat.pow_dvd_pow p (by omega : B ≤ K)) (ZMod (p ^ B))
  let F_p : ZMod (p ^ K) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : K ≠ 0)) (ZMod p)
  -- Express `modBRestrictedSum` as a sum over `ZMod (p^B) × ZMod p × ZMod (p^B)` via
  -- `(r, z, t) ↦ r.val + p^B * z.val + p^(B+1) * t.val`.
  let liftRZ (r : ZMod (p ^ B)) (z : ZMod p) : ZMod (p ^ K) :=
    (r.val : ZMod (p ^ K)) + ((p ^ B : ℕ) : ZMod (p ^ K)) * (z.val : ZMod (p ^ K))
  let shiftT : ZMod (p ^ B) →+ ZMod (p ^ K) :=
    ZMod.lift (p ^ B) ⟨(AddMonoidHom.mulLeft (((p ^ (B + 1) : ℕ) : ZMod (p ^ K)))).comp
      (Int.castAddHom (ZMod (p ^ K))), by
      change (((p ^ (B + 1) : ℕ) : ZMod (p ^ K)) * (((p ^ B : ℕ) : ℤ) : ZMod (p ^ K))) = 0
      rw [Int.cast_natCast, ← Nat.cast_mul, ← pow_add, show B + 1 + B = K by omega, ZMod.natCast_self]⟩
  have hshiftT_int : ∀ z : ℤ, shiftT (z : ZMod (p ^ B)) =
      ((p ^ (B + 1) : ℕ) : ZMod (p ^ K)) * (z : ZMod (p ^ K)) := fun z => by simp [shiftT]
  have hshiftT_val : ∀ t : ZMod (p ^ B), shiftT t =
      ((p ^ (B + 1) : ℕ) : ZMod (p ^ K)) * (t.val : ZMod (p ^ K)) := fun t => by
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hshiftT_int t.val
  have hshiftT_sq : ∀ t : ZMod (p ^ B), (shiftT t) ^ 2 = 0 := by
    intro t
    rw [hshiftT_val, mul_pow, ← Nat.cast_pow, ← pow_mul]
    have hdvd : p ^ K ∣ p ^ ((B + 1) * 2) := Nat.pow_dvd_pow p (by omega)
    rw [show (((p ^ ((B + 1) * 2) : ℕ) : ZMod (p ^ K))) = 0 from (ZMod.natCast_eq_zero_iff _ _).mpr hdvd,
      zero_mul]
  have hFB_lift : ∀ r z t, F_B (liftRZ r z + shiftT t) = r := by
    intro r z t
    dsimp only [liftRZ]
    rw [hshiftT_val]
    simp only [map_add, map_mul, map_natCast]
    have h1 : ((p ^ B : ℕ) : ZMod (p ^ B)) = 0 := ZMod.natCast_self _
    have h2 : ((p ^ (B + 1) : ℕ) : ZMod (p ^ B)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p (by omega))
    rw [h1, h2, zero_mul, zero_mul, add_zero, add_zero, ZMod.natCast_zmod_val]
  -- Bijection `(ZMod (p^B) × ZMod p) × ZMod (p^B) ≃ ZMod (p^K)`.
  have hdecomp : ∀ f : ZMod (p ^ K) → ℂ,
      ∑ x : ZMod (p ^ K), f x =
        ∑ r : ZMod (p ^ B), ∑ z : ZMod p, ∑ t : ZMod (p ^ B), f (liftRZ r z + shiftT t) := by
    intro f
    have hbij : ∑ x : ZMod (p ^ K), f x =
        ∑ rzt : ZMod (p ^ B) × ZMod p × ZMod (p ^ B), f (liftRZ rzt.1 rzt.2.1 + shiftT rzt.2.2) := by
      symm
      refine Finset.sum_bij (fun rzt _ => liftRZ rzt.1 rzt.2.1 + shiftT rzt.2.2) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · rintro ⟨r₁, z₁, t₁⟩ _ ⟨r₂, z₂, t₂⟩ _ heq
        have hlt : ∀ (r : ZMod (p ^ B)) (z : ZMod p) (t : ZMod (p ^ B)),
            r.val + p ^ B * z.val + p ^ (B + 1) * t.val < p ^ K := by
          intro r z t
          have hr : r.val < p ^ B := ZMod.val_lt r
          have hz : z.val < p := ZMod.val_lt z
          have ht : t.val < p ^ B := ZMod.val_lt t
          have h1 : r.val + p ^ B * z.val < p ^ (B + 1) := by
            calc
              r.val + p ^ B * z.val < p ^ B + p ^ B * z.val := Nat.add_lt_add_right hr _
              _ = p ^ B * (z.val + 1) := by ring
              _ ≤ p ^ B * p := Nat.mul_le_mul_left _ hz
              _ = p ^ (B + 1) := (pow_succ p B).symm
          calc
            r.val + p ^ B * z.val + p ^ (B + 1) * t.val
                < p ^ (B + 1) + p ^ (B + 1) * t.val := Nat.add_lt_add_right h1 _
            _ = p ^ (B + 1) * (t.val + 1) := by ring
            _ ≤ p ^ (B + 1) * p ^ B := Nat.mul_le_mul_left _ ht
            _ = p ^ K := by rw [← pow_add]; congr 1; omega
        have hnat : ∀ (r : ZMod (p ^ B)) (z : ZMod p) (t : ZMod (p ^ B)),
            liftRZ r z + shiftT t = ((r.val + p ^ B * z.val + p ^ (B + 1) * t.val : ℕ) : ZMod (p ^ K)) := by
          intro r z t; dsimp only [liftRZ]; rw [hshiftT_val]; push_cast; ring
        rw [hnat, hnat] at heq
        have hval := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (hlt r₁ z₁ t₁), ZMod.val_natCast_of_lt (hlt r₂ z₂ t₂)] at hval
        have hpB : 0 < p ^ B := pow_pos hp.pos B
        have hpB1 : 0 < p ^ (B + 1) := pow_pos hp.pos (B + 1)
        have h1lt : r₁.val + p ^ B * z₁.val < p ^ (B + 1) := by
          have hr := ZMod.val_lt r₁; have hz := ZMod.val_lt z₁
          calc
            r₁.val + p ^ B * z₁.val < p ^ B + p ^ B * z₁.val := Nat.add_lt_add_right hr _
            _ = p ^ B * (z₁.val + 1) := by ring
            _ ≤ p ^ B * p := Nat.mul_le_mul_left _ hz
            _ = p ^ (B + 1) := (pow_succ p B).symm
        have h2lt : r₂.val + p ^ B * z₂.val < p ^ (B + 1) := by
          have hr := ZMod.val_lt r₂; have hz := ZMod.val_lt z₂
          calc
            r₂.val + p ^ B * z₂.val < p ^ B + p ^ B * z₂.val := Nat.add_lt_add_right hr _
            _ = p ^ B * (z₂.val + 1) := by ring
            _ ≤ p ^ B * p := Nat.mul_le_mul_left _ hz
            _ = p ^ (B + 1) := (pow_succ p B).symm
        have ht_eq : t₁.val = t₂.val := by
          have hd1 := congrArg (· / p ^ (B + 1)) hval
          rw [Nat.add_mul_div_left _ _ hpB1, Nat.add_mul_div_left _ _ hpB1,
            Nat.div_eq_of_lt h1lt, Nat.div_eq_of_lt h2lt, zero_add, zero_add] at hd1
          exact hd1
        have hrz_eq : r₁.val + p ^ B * z₁.val = r₂.val + p ^ B * z₂.val := by
          rw [ht_eq] at hval; exact Nat.add_right_cancel hval
        have hz_eq : z₁.val = z₂.val := by
          have hd2 := congrArg (· / p ^ B) hrz_eq
          rw [Nat.add_mul_div_left _ _ hpB, Nat.add_mul_div_left _ _ hpB,
            Nat.div_eq_of_lt (ZMod.val_lt r₁), Nat.div_eq_of_lt (ZMod.val_lt r₂),
            zero_add, zero_add] at hd2
          exact hd2
        have hr_eq : r₁.val = r₂.val := by
          rw [hz_eq] at hrz_eq; exact Nat.add_right_cancel hrz_eq
        exact Prod.ext (ZMod.val_injective _ hr_eq)
          (Prod.ext (ZMod.val_injective _ hz_eq) (ZMod.val_injective _ ht_eq))
      · intro x _
        let r : ZMod (p ^ B) := (Nat.mod x.val (p ^ B) : ZMod (p ^ B))
        let q1 : ℕ := x.val / p ^ B
        let z : ZMod p := (Nat.mod q1 p : ZMod p)
        let t : ZMod (p ^ B) := (q1 / p : ZMod (p ^ B))
        have hr_v : r.val = Nat.mod x.val (p ^ B) :=
          ZMod.val_natCast_of_lt (Nat.mod_lt _ (pow_pos hp.pos B))
        have hz_v : z.val = Nat.mod q1 p := ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos)
        have hq1_lt : q1 < p ^ (B + 1) := by
          apply (Nat.div_lt_iff_lt_mul (pow_pos hp.pos B)).mpr
          have hmul : p ^ (B + 1) * p ^ B = p ^ K := by rw [← pow_add]; congr 1; omega
          rw [hmul]; exact ZMod.val_lt x
        have ht_lt : q1 / p < p ^ B := by
          apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
          rwa [← pow_succ]
        have ht_v : t.val = q1 / p := ZMod.val_natCast_of_lt ht_lt
        refine ⟨(r, z, t), Finset.mem_univ _, ?_⟩
        dsimp only [liftRZ]
        rw [hshiftT_val, hr_v, hz_v, ht_v]
        have hsum_nat : Nat.mod x.val (p ^ B) + p ^ B * Nat.mod q1 p + p ^ (B + 1) * (q1 / p) = x.val := by
          have h1 : Nat.mod q1 p + p * (q1 / p) = q1 := Nat.mod_add_div q1 p
          have h2 : Nat.mod x.val (p ^ B) + p ^ B * q1 = x.val := Nat.mod_add_div x.val (p ^ B)
          have hpow1 : p ^ (B + 1) = p ^ B * p := pow_succ p B
          calc
            Nat.mod x.val (p ^ B) + p ^ B * Nat.mod q1 p + p ^ (B + 1) * (q1 / p)
                = Nat.mod x.val (p ^ B) + p ^ B * (Nat.mod q1 p + p * (q1 / p)) := by
                  rw [hpow1]; ring
            _ = Nat.mod x.val (p ^ B) + p ^ B * q1 := by rw [h1]
            _ = x.val := h2
        have hcast : ((Nat.mod x.val (p ^ B) : ZMod (p ^ K)) +
            ((p ^ B : ℕ) : ZMod (p ^ K)) * (Nat.mod q1 p : ZMod (p ^ K)) +
            ((p ^ (B + 1) : ℕ) : ZMod (p ^ K)) * ((q1 / p : ℕ) : ZMod (p ^ K))) =
            ((Nat.mod x.val (p ^ B) + p ^ B * Nat.mod q1 p + p ^ (B + 1) * (q1 / p) : ℕ) : ZMod (p ^ K)) := by
          push_cast; ring
        rw [hcast, hsum_nat, ZMod.natCast_zmod_val]
      · intro _ _; rfl
    rw [hbij, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type]
  -- Rewrite `modBRestrictedSum` using `hdecomp`.
  have hsum_all : modBRestrictedSum p K W m n =
      ∑ r : ZMod (p ^ B), ∑ z : ZMod p, ∑ t : ZMod (p ^ B),
        if W' r ∧ IsUnit r then
          ZMod.stdAddChar (m * (liftRZ r z + shiftT t)⁻¹ + n * (liftRZ r z + shiftT t))
        else 0 := by
    have h1 : modBRestrictedSum p K W m n =
        ∑ x : ZMod (p ^ K), if W' (F_B x) ∧ IsUnit (F_B x) then
          ZMod.stdAddChar (m * x⁻¹ + n * x) else 0 := by
      unfold modBRestrictedSum
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun u _ => (u : ZMod (p ^ K))) ?_ ?_ ?_ ?_
      · intro u hu
        have hW := (Finset.mem_filter.mp hu).2
        have hcomm : eB.symm (F_B (u : ZMod (p ^ K))) =
            ZMod.castHom (Nat.pow_dvd_pow p (Nat.div_le_self K 2)) (ZMod (p ^ (K / 2)))
              (u : ZMod (p ^ K)) := by
          dsimp only [eB, F_B]
          exact ringEquivCongr_castHom (congrArg (p ^ ·) hdiv) (Nat.pow_dvd_pow p (by omega : B ≤ K)) _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [W', hcomm] using hW,
          (isUnit_zmod_primePow_castHom_iff hB (by omega : B ≤ K) _).mpr u.isUnit⟩
      · intro u₁ _ u₂ _ h; exact Units.ext h
      · intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨hW, huF⟩
        rcases (isUnit_zmod_primePow_castHom_iff hB (by omega : B ≤ K) x).mp huF with ⟨u, rfl⟩
        have hcomm : ZMod.castHom (Nat.pow_dvd_pow p (Nat.div_le_self K 2)) (ZMod (p ^ (K / 2)))
            (u : ZMod (p ^ K)) = eB.symm (F_B (u : ZMod (p ^ K))) := by
          dsimp only [eB, F_B]
          exact (ringEquivCongr_castHom (congrArg (p ^ ·) hdiv) (Nat.pow_dvd_pow p (by omega : B ≤ K)) _).symm
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [W', hcomm] using hW⟩, rfl⟩
      · intro u _
        rw [ZMod.inv_eq_of_mul_eq_one (p ^ K) (u : ZMod (p ^ K)) (↑u⁻¹ : ZMod (p ^ K)) u.mul_inv]
    rw [h1, hdecomp]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun z _ =>
      Finset.sum_congr rfl fun t _ => by rw [hFB_lift]
  -- Evaluate the inner `t`-sum for each `(r, z)`: cancels unless `F_B n * r^2 = F_B m`!
  have hinner_t : ∀ r : ZMod (p ^ B), IsUnit r → ∀ z : ZMod p,
      (∑ t : ZMod (p ^ B),
        ZMod.stdAddChar (m * (liftRZ r z + shiftT t)⁻¹ + n * (liftRZ r z + shiftT t))) =
      if F_B n * r ^ 2 = F_B m then
        ((p ^ B : ℕ) : ℂ) * ZMod.stdAddChar (m * (liftRZ r z)⁻¹ + n * liftRZ r z)
      else 0 := by
    intro r hr z
    have hlrz_u : IsUnit (liftRZ r z) := by
      rw [← isUnit_zmod_primePow_castHom_iff (K := B) (k := K) hB (by omega)]
      have h0 : F_B (liftRZ r z) = r := by
        simpa [map_zero, add_zero] using hFB_lift r z 0
      rwa [show ZMod.castHom (Nat.pow_dvd_pow p (by omega : B ≤ K)) (ZMod (p ^ B)) (liftRZ r z) = r from h0]
    rcases hlrz_u with ⟨u, hu⟩
    have hFu : F_B (u : ZMod (p ^ K)) = r := by
      rw [hu]; simpa [map_zero, add_zero] using hFB_lift r z 0
    have hlin_rel : F_B (n - m * (↑u⁻¹ : ZMod (p ^ K)) ^ 2) * r ^ 2 = F_B n * r ^ 2 - F_B m := by
      have hu1 : F_B (↑u⁻¹ : ZMod (p ^ K)) * r = 1 := by
        rw [← hFu, ← map_mul, u.inv_mul, map_one]
      rw [map_sub, map_mul, map_pow, sub_mul, mul_assoc, ← mul_pow, hu1, one_pow, mul_one]
    by_cases hstat : F_B n * r ^ 2 = F_B m
    · rw [ite_eq_left hstat]
      have hL0 : F_B (n - m * (↑u⁻¹ : ZMod (p ^ K)) ^ 2) = 0 := by
        apply (hr.pow 2).mul_left_inj.mp
        rw [hlin_rel, hstat, sub_self, zero_mul]
      have hmul0 : ∀ t : ZMod (p ^ B), (n - m * (↑u⁻¹ : ZMod (p ^ K)) ^ 2) * shiftT t = 0 := by
        intro t
        let L := n - m * (↑u⁻¹ : ZMod (p ^ K)) ^ 2
        have hLdvd : p ^ B ∣ L.val := by
          rw [← ZMod.natCast_eq_zero_iff]
          rw [← map_natCast F_B, ZMod.natCast_zmod_val]
          exact hL0
        rcases hLdvd with ⟨q, hq⟩
        change L * shiftT t = 0
        rw [← ZMod.natCast_zmod_val L, hq, hshiftT_val, Nat.cast_mul]
        have hzero : ((p ^ B : ℕ) : ZMod (p ^ K)) * ((p ^ (B + 1) : ℕ) : ZMod (p ^ K)) = 0 := by
          rw [← Nat.cast_mul, ← pow_add, show B + (B + 1) = K by omega, ZMod.natCast_self]
        calc
          ((p ^ B : ℕ) : ZMod (p ^ K)) * (q : ZMod (p ^ K)) *
              (((p ^ (B + 1) : ℕ) : ZMod (p ^ K)) * (t.val : ZMod (p ^ K)))
              = (((p ^ B : ℕ) : ZMod (p ^ K)) * ((p ^ (B + 1) : ℕ) : ZMod (p ^ K))) *
                ((q : ZMod (p ^ K)) * (t.val : ZMod (p ^ K))) := by ring
          _ = 0 := by rw [hzero, zero_mul]
      have hterm : ∀ t : ZMod (p ^ B),
          ZMod.stdAddChar (m * (liftRZ r z + shiftT t)⁻¹ + n * (liftRZ r z + shiftT t)) =
          ZMod.stdAddChar (m * (liftRZ r z)⁻¹ + n * liftRZ r z) := by
        intro t
        rw [← hu, kloostermanPhase_add_squareZero u (shiftT t) m n (hshiftT_sq t),
          hmul0 t, add_zero, ZMod.inv_eq_of_mul_eq_one (p ^ K) (u : ZMod (p ^ K)) (↑u⁻¹ : ZMod (p ^ K)) u.mul_inv]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    · rw [ite_eq_right hstat, ← hu]
      apply sum_kloostermanPhase_eq_zero_of_nonstationary shiftT u m n hshiftT_sq
      refine ⟨1, ?_⟩
      have hshift1 : shiftT 1 = ((p ^ (B + 1) : ℕ) : ZMod (p ^ K)) := by
        simpa only [Int.cast_one, mul_one] using hshiftT_int 1
      rw [hshift1]
      intro hzero
      let L := n - m * (↑u⁻¹ : ZMod (p ^ K)) ^ 2
      have hLdvd : p ^ B ∣ L.val := by
        have h1 : p ^ K ∣ L.val * p ^ (B + 1) := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
          exact hzero
        have hKdiv : p ^ B * p ^ (B + 1) ∣ p ^ K := by
          rw [← pow_add]; exact Nat.pow_dvd_pow p (by omega)
        exact (mul_dvd_mul_iff_right (pow_ne_zero (B + 1) hp.ne_zero)).mp (hKdiv.trans h1)
      have hL0 : F_B L = 0 := by
        rw [← ZMod.natCast_zmod_val L, map_natCast, ZMod.natCast_eq_zero_iff]
        exact hLdvd
      apply hstat
      have hsub0 : F_B n * r ^ 2 - F_B m = 0 := by rw [← hlin_rel, hL0, zero_mul]
      exact sub_eq_zero.mp hsub0
  -- Bound the `z`-sum for each stationary unit `r`: `<= sqrt p` if `p` odd, `<= 2` if `p = 2`!
  have hz_bound : ∀ r : (ZMod (p ^ B))ˣ, F_B n * (r : ZMod (p ^ B)) ^ 2 = F_B m →
      ‖∑ z : ZMod p, ZMod.stdAddChar
          (m * (liftRZ (r : ZMod (p ^ B)) z)⁻¹ + n * liftRZ (r : ZMod (p ^ B)) z)‖ ≤
        if p = 2 then 2 else Real.sqrt (p : ℝ) := by
    intro r hstat
    by_cases hp2 : p = 2
    · rw [ite_eq_left hp2]
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_stdAddChar, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      exact_mod_cast hp2.le
    · rw [ite_eq_right hp2]
      -- For odd `p`, apply `kloostermanPhase_add_cubeZero` and `QuadraticGaussEnergy.gauss_energy_linear_finite`!
      let x₀ : ZMod (p ^ K) := ((r : ZMod (p ^ B)).val : ZMod (p ^ K))
      have hx₀_F : F_B x₀ = (r : ZMod (p ^ B)) := by
        dsimp only [x₀]; rw [map_natCast, ZMod.natCast_zmod_val]
      have hx₀_u : IsUnit x₀ :=
        (isUnit_zmod_primePow_castHom_iff (K := B) (k := K) hB (by omega) x₀).mp (hx₀_F.symm ▸ r.isUnit)
      rcases hx₀_u with ⟨u₀, hu₀⟩
      have hcube : ∀ z : ZMod p, (((p ^ B : ℕ) : ZMod (p ^ K)) * (z.val : ZMod (p ^ K))) ^ 3 = 0 := by
        intro z
        rw [mul_pow, ← Nat.cast_pow, ← pow_mul]
        have hdvd : p ^ K ∣ p ^ (B * 3) := Nat.pow_dvd_pow p (by omega)
        rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_mul]
      have hL0 : F_B (n - m * (↑u₀⁻¹ : ZMod (p ^ K)) ^ 2) = 0 := by
        have hu1 : F_B (↑u₀⁻¹ : ZMod (p ^ K)) * (r : ZMod (p ^ B)) = 1 := by
          rw [← hx₀_F, ← hu₀, ← map_mul, u₀.inv_mul, map_one]
        have hrel : F_B (n - m * (↑u₀⁻¹ : ZMod (p ^ K)) ^ 2) * (r : ZMod (p ^ B)) ^ 2 =
            F_B n * (r : ZMod (p ^ B)) ^ 2 - F_B m := by
          rw [map_sub, map_mul, map_pow, sub_mul, mul_assoc, ← mul_pow, hu1, one_pow, mul_one]
        apply (r.isUnit.pow 2).mul_left_inj.mp
        rw [hrel, hstat, sub_self, zero_mul]
      let L := n - m * (↑u₀⁻¹ : ZMod (p ^ K)) ^ 2
      have hLdvd : p ^ B ∣ L.val := by
        rw [← ZMod.natCast_eq_zero_iff, ← map_natCast F_B, ZMod.natCast_zmod_val]; exact hL0
      let b_z : ZMod p := ((L.val / p ^ B : ℕ) : ZMod p)
      let a_z : ZMod p := F_p (m * (↑u₀⁻¹ : ZMod (p ^ K)) ^ 3)
      have hphase_z : ∀ z : ZMod p,
          ZMod.stdAddChar (m * (liftRZ (r : ZMod (p ^ B)) z)⁻¹ + n * liftRZ (r : ZMod (p ^ B)) z) =
          ZMod.stdAddChar (m * (↑u₀⁻¹ : ZMod (p ^ K)) + n * (u₀ : ZMod (p ^ K))) *
            ZMod.stdAddChar (a_z * z ^ 2 + b_z * z) := by
        intro z
        have hlrz : liftRZ (r : ZMod (p ^ B)) z = (u₀ : ZMod (p ^ K)) +
            ((p ^ B : ℕ) : ZMod (p ^ K)) * (z.val : ZMod (p ^ K)) := by
          dsimp only [liftRZ]; rw [hu₀]
        rw [hlrz, kloostermanPhase_add_cubeZero u₀ _ m n (hcube z),
          add_assoc, AddChar.map_add_eq_mul]
        congr 1
        have hL_eq : L = ((p ^ B : ℕ) : ZMod (p ^ K)) * ((L.val / p ^ B : ℕ) : ZMod (p ^ K)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val L, ← Nat.mul_div_cancel' hLdvd]
          rw [Nat.cast_mul]
        set cN : ℕ := (m * (↑u₀⁻¹ : ZMod (p ^ K)) ^ 3).val * z.val ^ 2 + (L.val / p ^ B) * z.val
        have hquad : L * (((p ^ B : ℕ) : ZMod (p ^ K)) * (z.val : ZMod (p ^ K))) +
            m * (↑u₀⁻¹ : ZMod (p ^ K)) ^ 3 *
              (((p ^ B : ℕ) : ZMod (p ^ K)) * (z.val : ZMod (p ^ K))) ^ 2 =
            ((p ^ (2 * B) : ℕ) : ZMod (p ^ K)) * (cN : ZMod (p ^ K)) := by
          have hp2B : ((p ^ B : ℕ) : ZMod (p ^ K)) * ((p ^ B : ℕ) : ZMod (p ^ K)) =
              ((p ^ (2 * B) : ℕ) : ZMod (p ^ K)) := by
            rw [← Nat.cast_mul, ← pow_add, two_mul]
          have hcN : (cN : ZMod (p ^ K)) =
              ((m * (↑u₀⁻¹ : ZMod (p ^ K)) ^ 3).val : ZMod (p ^ K)) * (z.val : ZMod (p ^ K)) ^ 2 +
                ((L.val / p ^ B : ℕ) : ZMod (p ^ K)) * (z.val : ZMod (p ^ K)) := by
            dsimp only [cN]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
          rw [hcN, ← hp2B, mul_pow]
          conv_lhs => rw [hL_eq, ← ZMod.natCast_zmod_val (m * (↑u₀⁻¹ : ZMod (p ^ K)) ^ 3)]
          ring
        rw [show n - m * (↑u₀⁻¹ : ZMod (p ^ K)) ^ 2 = L from rfl, hquad]
        have hsc' : ZMod.stdAddChar (((p ^ (2 * B) : ℕ) : ZMod (p ^ K)) * (cN : ZMod (p ^ K))) =
            ZMod.stdAddChar (cN : ZMod p) := by
          have h1 : ZMod.stdAddChar (((p ^ (2 * B) : ℕ) : ZMod (p ^ K)) * (cN : ZMod (p ^ K))) =
              phase ((cN : ℝ) / (p : ℝ)) := by
            have hcast : ((p ^ (2 * B) : ℕ) : ZMod (p ^ K)) * (cN : ZMod (p ^ K)) =
                ((((p ^ (2 * B) * cN : ℕ) : ℤ)) : ZMod (p ^ K)) := by
              rw [Int.cast_natCast, Nat.cast_mul]
            rw [hcast, stdAddChar_intCast_eq_phase]
            congr 1
            have hp2B_ne : ((p ^ (2 * B) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
            have hKp : (p ^ K : ℕ) = p ^ (2 * B) * p := by dsimp [K]; rw [pow_succ]
            rw [hKp, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul]
            field_simp [hp2B_ne]
          have h2 : ZMod.stdAddChar (cN : ZMod p) = phase ((cN : ℝ) / (p : ℝ)) := by
            simpa only [Int.cast_natCast] using stdAddChar_intCast_eq_phase (q := p) (cN : ℤ)
          exact h1.trans h2.symm
        rw [hsc']
        congr 1
        dsimp only [cN, a_z, b_z]
        push_cast
        have hFp_val : F_p (m * (↑u₀⁻¹ : ZMod (p ^ K)) ^ 3) =
            ((m * (↑u₀⁻¹ : ZMod (p ^ K)) ^ 3).val : ZMod p) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (m * (↑u₀⁻¹ : ZMod (p ^ K)) ^ 3), map_natCast]
        rw [hFp_val, ZMod.natCast_zmod_val]
      simp_rw [hphase_z]
      rw [← Finset.mul_sum, norm_mul, norm_stdAddChar, one_mul]
      -- Verify `a_z ≠ 0` (since `m` MUST be a unit whenever `F_B n * r^2 = F_B m` and `hprim` holds!).
      have ha_ne : a_z ≠ 0 := by
        have hm_u : IsUnit m := by
          by_contra hmnu
          have hmdvd : p ∣ m.val := by
            by_contra hnd; exact hmnu ((isUnit_zmod_primePow_iff (by omega : 1 ≤ K) m).mpr hnd)
          have hndvd : ¬ p ∣ n.val := fun hnd => hprim ⟨hmdvd, hnd⟩
          have hnu : IsUnit (F_B n) :=
            (isUnit_zmod_primePow_castHom_iff hB (by omega : B ≤ K) n).mpr
              ((isUnit_zmod_primePow_iff (by omega : 1 ≤ K) n).mpr hndvd)
          have hFm_u : IsUnit (F_B m) := hstat ▸ hnu.mul (r.isUnit.pow 2)
          exact hmnu ((isUnit_zmod_primePow_castHom_iff hB (by omega : B ≤ K) m).mp hFm_u)
        have hu_prod : IsUnit (m * (↑u₀⁻¹ : ZMod (p ^ K)) ^ 3) := hm_u.mul (u₀⁻¹.isUnit.pow 3)
        exact (hu_prod.map F_p).ne_zero
      have htwo : (2 : ZMod p) ≠ 0 := by
        intro h0
        have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
        have hle := Nat.le_of_dvd (by decide) hd
        have hge := hp.two_le
        omega
      have hchi_ne : (ZMod.stdAddChar (N := p)) ≠ 0 := by
        intro h0
        have h1 : ZMod.stdAddChar (1 : ZMod p) = ZMod.stdAddChar (0 : ZMod p) := by
          rw [h0]; simp
        exact one_ne_zero (ZMod.injective_stdAddChar h1)
      have hgauss := QuadraticGaussEnergy.gauss_energy_linear_finite
        (K := ZMod p) (ZMod.stdAddChar (N := p)) a_z b_z ha_ne htwo hchi_ne
      rw [ZMod.card] at hgauss
      have hnorm_sq : ‖∑ z : ZMod p, ZMod.stdAddChar (a_z * z ^ 2 + b_z * z)‖ ^ 2 = (p : ℝ) := by
        change ‖QuadraticGaussEnergy.qsum (ZMod.stdAddChar (N := p)) a_z b_z‖ ^ 2 = (p : ℝ)
        rw [← Complex.normSq_eq_norm_sq, hgauss]
      calc
        ‖∑ z : ZMod p, ZMod.stdAddChar (a_z * z ^ 2 + b_z * z)‖
            = Real.sqrt (‖∑ z : ZMod p, ZMod.stdAddChar (a_z * z ^ 2 + b_z * z)‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
        _ = Real.sqrt (p : ℝ) := by rw [hnorm_sq]
        _ ≤ Real.sqrt (p : ℝ) := le_rfl
  -- Assemble the outer sum over stationary units `r`!
  let R := (Finset.univ : Finset ((ZMod (p ^ B))ˣ)).filter
    (fun r : (ZMod (p ^ B))ˣ => F_B n * (r : ZMod (p ^ B)) ^ 2 = F_B m)
  rw [hsum_all]
  have houter_le : ‖∑ r : ZMod (p ^ B), ∑ z : ZMod p, ∑ t : ZMod (p ^ B),
        if W' r ∧ IsUnit r then
          ZMod.stdAddChar (m * (liftRZ r z + shiftT t)⁻¹ + n * (liftRZ r z + shiftT t))
        else 0‖ ≤
      (R.card : ℝ) * ((p ^ B : ℕ) : ℝ) * (if p = 2 then 2 else Real.sqrt (p : ℝ)) := by
    have hrewrite : (∑ r : ZMod (p ^ B), ∑ z : ZMod p, ∑ t : ZMod (p ^ B),
          if W' r ∧ IsUnit r then
            ZMod.stdAddChar (m * (liftRZ r z + shiftT t)⁻¹ + n * (liftRZ r z + shiftT t))
          else 0) =
        ∑ r ∈ R.filter (fun r : (ZMod (p ^ B))ˣ => W' (r : ZMod (p ^ B))),
          ((p ^ B : ℕ) : ℂ) * ∑ z : ZMod p,
            ZMod.stdAddChar (m * (liftRZ (r : ZMod (p ^ B)) z)⁻¹ + n * liftRZ (r : ZMod (p ^ B)) z) := by
      have h1 : ∀ r : ZMod (p ^ B),
          (∑ z : ZMod p, ∑ t : ZMod (p ^ B),
            if W' r ∧ IsUnit r then
              ZMod.stdAddChar (m * (liftRZ r z + shiftT t)⁻¹ + n * (liftRZ r z + shiftT t))
            else 0) =
          if W' r ∧ IsUnit r ∧ F_B n * r ^ 2 = F_B m then
            ((p ^ B : ℕ) : ℂ) * ∑ z : ZMod p, ZMod.stdAddChar (m * (liftRZ r z)⁻¹ + n * liftRZ r z)
          else 0 := by
        intro r
        by_cases hWr : W' r ∧ IsUnit r
        · simp only [hWr, ite_true, true_and]
          simp_rw [hinner_t r hWr.2]
          by_cases hstat : F_B n * r ^ 2 = F_B m
          · simp only [hstat, ite_true, Finset.mul_sum]
          · simp only [hstat, ite_false, Finset.sum_const_zero]
        · have hnot : ¬ (W' r ∧ IsUnit r ∧ F_B n * r ^ 2 = F_B m) := fun h => hWr ⟨h.1, h.2.1⟩
          simp [hWr, hnot]
      simp_rw [h1, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun r _ => (r : ZMod (p ^ B))) ?_ ?_ ?_ ?_
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrR, hW⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW, r.isUnit, (Finset.mem_filter.mp hrR).2⟩
      · intro r₁ _ r₂ _ h; exact Units.ext h
      · intro r hr
        rcases (Finset.mem_filter.mp hr).2 with ⟨hW, hu, hstat⟩
        rcases hu with ⟨u, rfl⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstat⟩, hW⟩, rfl⟩
      · intro _ _; rfl
    rw [hrewrite]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ r ∈ R.filter (fun r : (ZMod (p ^ B))ˣ => W' (r : ZMod (p ^ B))),
          ‖((p ^ B : ℕ) : ℂ) * ∑ z : ZMod p,
            ZMod.stdAddChar (m * (liftRZ (r : ZMod (p ^ B)) z)⁻¹ + n * liftRZ (r : ZMod (p ^ B)) z)‖
          ≤ ∑ _r ∈ R.filter (fun r : (ZMod (p ^ B))ˣ => W' (r : ZMod (p ^ B))),
            (((p ^ B : ℕ) : ℝ) * (if p = 2 then 2 else Real.sqrt (p : ℝ))) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hz_bound r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2)
          (Nat.cast_nonneg _)
      _ = ((R.filter (fun r : (ZMod (p ^ B))ˣ => W' (r : ZMod (p ^ B)))).card : ℝ) *
            (((p ^ B : ℕ) : ℝ) * (if p = 2 then 2 else Real.sqrt (p : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R.card : ℝ) * ((p ^ B : ℕ) : ℝ) * (if p = 2 then 2 else Real.sqrt (p : ℝ)) := by
        rw [mul_assoc]
        have hcle : ((R.filter (fun r : (ZMod (p ^ B))ˣ => W' (r : ZMod (p ^ B)))).card : ℝ) ≤ (R.card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
        have hnn : 0 ≤ ((p ^ B : ℕ) : ℝ) * (if p = 2 then 2 else Real.sqrt (p : ℝ)) := by
          split_ifs <;> positivity
        exact mul_le_mul_of_nonneg_right hcle hnn
  have hsqrt_split : Real.sqrt ((p ^ K : ℕ) : ℝ) = ((p ^ B : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
    have hKeq : p ^ K = (p ^ B) ^ 2 * p := by
      dsimp [K]; rw [← pow_mul, mul_comm, pow_succ]
    rw [hKeq, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_pow,
      Real.sqrt_sq (Nat.cast_nonneg _)]
  have hR_bd := card_stationary_roots_le (p := p) (K := K) (B := B) hB (by omega) hprim
  refine houter_le.trans ?_
  rw [hsqrt_split]
  by_cases hp2 : p = 2
  · subst hp2
    rw [ite_eq_left rfl] at hR_bd ⊢
    have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt (2 : ℝ) := by
      have := Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
      rwa [Real.sqrt_one] at this
    by_cases hB1 : B = 1
    · subst hB1
      rw [ite_eq_left rfl] at hR_bd
      have hR1 : (R.card : ℝ) ≤ 1 := by exact_mod_cast hR_bd
      push_cast
      nlinarith
    · rw [ite_eq_right hB1] at hR_bd
      by_cases hB2 : B = 2
      · subst hB2
        rw [ite_eq_left rfl] at hR_bd
        have hR2 : (R.card : ℝ) ≤ 2 := by exact_mod_cast hR_bd
        push_cast
        nlinarith
      · rw [ite_eq_right hB2] at hR_bd
        have hB3 : 3 ≤ B := by omega
        have hR4 : (R.card : ℝ) ≤ 4 := by exact_mod_cast hR_bd
        have h2B2 : (8 : ℝ) ≤ ((2 * B + 2 : ℕ) : ℝ) := by exact_mod_cast (show 8 ≤ 2 * B + 2 by omega)
        have hpB_nn : (0 : ℝ) ≤ ((2 ^ B : ℕ) : ℝ) := Nat.cast_nonneg _
        have hle8 : (R.card : ℝ) * 2 ≤ ((2 * B + 2 : ℕ) : ℝ) * Real.sqrt (2 : ℝ) := by
          nlinarith
        calc
          (R.card : ℝ) * ((2 ^ B : ℕ) : ℝ) * 2 = ((2 ^ B : ℕ) : ℝ) * ((R.card : ℝ) * 2) := by ring
          _ ≤ ((2 ^ B : ℕ) : ℝ) * (((2 * B + 2 : ℕ) : ℝ) * Real.sqrt (2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hle8 hpB_nn
          _ = ((2 * B + 2 : ℕ) : ℝ) * (((2 ^ B : ℕ) : ℝ) * Real.sqrt (2 : ℝ)) := by ring
  · rw [ite_eq_right hp2] at hR_bd ⊢
    have hR2 : (R.card : ℝ) ≤ 2 := by exact_mod_cast hR_bd
    have h2le : (2 : ℝ) ≤ ((2 * B + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2 * B + 2 by omega)
    have hnn : (0 : ℝ) ≤ ((p ^ B : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by positivity
    calc
      (R.card : ℝ) * ((p ^ B : ℕ) : ℝ) * Real.sqrt (p : ℝ)
          = (R.card : ℝ) * (((p ^ B : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by ring
      _ ≤ ((2 * B + 2 : ℕ) : ℝ) * (((p ^ B : ℕ) : ℝ) * Real.sqrt (p : ℝ)) :=
        mul_le_mul_of_nonneg_right (hR2.trans h2le) hnn

/-- Unified stationary-phase bound for ALL `K >= 2` (even or odd) and ALL primes `p`. -/
theorem norm_modBRestrictedSum_le {p K : ℕ} [Fact p.Prime]
    [NeZero (p ^ K)] [NeZero (p ^ (K / 2))]
    (hK : 2 ≤ K) (W : ZMod (p ^ (K / 2)) → Prop) {m n : ZMod (p ^ K)}
    (hprim : ¬ (p ∣ m.val ∧ p ∣ n.val)) :
    ‖modBRestrictedSum p K W m n‖ ≤
      ((K + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ K : ℕ) : ℝ) := by
  have hp : p.Prime := Fact.out
  rcases Nat.even_or_odd K with ⟨B, hB⟩ | ⟨B, hB⟩
  · have hKeq : K = 2 * B := by omega
    subst hKeq
    exact norm_modBRestrictedSum_le_even (by omega : 1 ≤ B) W hprim
  · subst hB
    exact norm_modBRestrictedSum_le_odd (by omega : 1 ≤ B) W hprim

/-! ## Section 3: Complete Prime-Power Bound for `restrictedKloosterman p k r g m n` -/

/-- Quadratically-restricted prime-power Kloosterman sum `S_{p,k,r,g}(m, n)`. -/
noncomputable def restrictedKloosterman (p k r : ℕ) [NeZero (p ^ k)] [NeZero (p ^ r)]
    (hr : r ≤ k) (g m n : ZMod (p ^ k)) : ℂ :=
  ∑ u ∈ (Finset.univ : Finset ((ZMod (p ^ k))ˣ)).filter (fun u : (ZMod (p ^ k))ˣ =>
      let F := ZMod.castHom (Nat.pow_dvd_pow p hr) (ZMod (p ^ r))
      F (u : ZMod (p ^ k)) * (F (u : ZMod (p ^ k)) + F g) = 1),
    ZMod.stdAddChar (m * (↑u⁻¹ : ZMod (p ^ k)) + n * (u : ZMod (p ^ k)))

/-- At `r = 0`, `restrictedKloosterman` is the ordinary complete Kloosterman sum `kloostermanSum n m`. -/
theorem restrictedKloosterman_zero_eq_kloostermanSum {p k : ℕ} [NeZero (p ^ k)]
    (g m n : ZMod (p ^ k)) :
    restrictedKloosterman p k 0 (Nat.zero_le k) g m n = kloostermanSum n m := by
  unfold restrictedKloosterman kloostermanSum
  have hfilt : (Finset.univ : Finset ((ZMod (p ^ k))ˣ)).filter (fun u : (ZMod (p ^ k))ˣ =>
      let F := ZMod.castHom (Nat.pow_dvd_pow p (Nat.zero_le k)) (ZMod (p ^ 0))
      F (u : ZMod (p ^ k)) * (F (u : ZMod (p ^ k)) + F g) = 1) = Finset.univ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (ZMod.ringEquivCongr (pow_zero p)).injective (Subsingleton.elim _ _)
  rw [hfilt]
  refine Finset.sum_congr rfl fun u _ => by rw [add_comm]

/-- Helper: `p ^ r ∣ x ^ 2 ↔ p ^ ((r + 1) / 2) ∣ x` for prime `p`. -/
private lemma prime_pow_dvd_sq_iff {p : ℕ} (hp : p.Prime) :
    ∀ (r x : ℕ), p ^ r ∣ x ^ 2 ↔ p ^ ((r + 1) / 2) ∣ x := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro x
    match r with
    | 0 => simp
    | 1 =>
      simp only [pow_one, show (1 + 1) / 2 = 1 by decide, sq]
      exact ⟨fun h => (hp.dvd_mul.mp h).elim id id, fun h => dvd_mul_of_dvd_left h x⟩
    | r + 2 =>
      rw [show (r + 2 + 1) / 2 = (r + 1) / 2 + 1 by omega]
      by_cases hx : p ∣ x
      · rcases hx with ⟨y, rfl⟩
        have h1 : p ^ (r + 2) = p ^ 2 * p ^ r := by rw [pow_add, mul_comm]
        have h2 : (p * y) ^ 2 = p ^ 2 * y ^ 2 := mul_pow p y 2
        have h3 : p ^ ((r + 1) / 2 + 1) = p * p ^ ((r + 1) / 2) := by rw [pow_succ, mul_comm]
        rw [h1, h2, h3, mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero),
          mul_dvd_mul_iff_left hp.ne_zero]
        exact ih r (by omega) y
      · constructor
        · intro h
          have hp2 : p ∣ x ^ 2 := (dvd_pow_self p (by omega : r + 2 ≠ 0)).trans h
          exact False.elim (hx ((hp.dvd_mul.mp (by simpa [sq] using hp2)).elim id id))
        · intro h
          exact False.elim (hx ((dvd_pow_self p (by omega : (r + 1) / 2 + 1 ≠ 0)).trans h))

/-- **Two-way dichotomy** for `u(u + g) = 1 (mod p^r)` (`K >= 2`, `0 <= r < K`, `B = K / 2`):
    EITHER at most `2 * p^B` unit solutions exist in `ZMod (p^K)`,
    OR the predicate `u(u + g) = 1 (mod p^r)` depends ONLY on `u mod p^B`! -/
private lemma restrictedKloosterman_dichotomy {p K r : ℕ} [Fact p.Prime]
    [NeZero (p ^ K)] [NeZero (p ^ r)] [NeZero (p ^ (K / 2))]
    (hK : 2 ≤ K) (hr : r < K) (g : ZMod (p ^ K)) :
    let F_r := ZMod.castHom (Nat.pow_dvd_pow p hr.le) (ZMod (p ^ r))
    let F_B := ZMod.castHom (Nat.pow_dvd_pow p (Nat.div_le_self K 2)) (ZMod (p ^ (K / 2)))
    ((Finset.univ : Finset ((ZMod (p ^ K))ˣ)).filter (fun u : (ZMod (p ^ K))ˣ =>
        F_r (u : ZMod (p ^ K)) * (F_r (u : ZMod (p ^ K)) + F_r g) = 1)).card ≤ 2 * p ^ (K / 2) ∨
      ∀ u v : (ZMod (p ^ K))ˣ, F_B (u : ZMod (p ^ K)) = F_B (v : ZMod (p ^ K)) →
        (F_r (u : ZMod (p ^ K)) * (F_r (u : ZMod (p ^ K)) + F_r g) = 1 ↔
          F_r (v : ZMod (p ^ K)) * (F_r (v : ZMod (p ^ K)) + F_r g) = 1) := by
  dsimp only
  have hp : p.Prime := Fact.out
  let B : ℕ := K / 2
  have hB : 1 ≤ B := by omega
  let F_r := ZMod.castHom (Nat.pow_dvd_pow p hr.le) (ZMod (p ^ r))
  let F_B := ZMod.castHom (Nat.pow_dvd_pow p (Nat.div_le_self K 2)) (ZMod (p ^ B))
  let S := (Finset.univ : Finset ((ZMod (p ^ K))ˣ)).filter (fun u : (ZMod (p ^ K))ˣ =>
      F_r (u : ZMod (p ^ K)) * (F_r (u : ZMod (p ^ K)) + F_r g) = 1)
  change S.card ≤ 2 * p ^ B ∨ _
  -- Easy case: `r <= B`, so `F_r` factors through `F_B`!
  by_cases hrB : r ≤ B
  · right
    intro u v huv
    let F_Br := ZMod.castHom (Nat.pow_dvd_pow p hrB) (ZMod (p ^ r))
    have hfac : ∀ x : ZMod (p ^ K), F_r x = F_Br (F_B x) := fun x =>
      (castHom_comp_apply (Nat.pow_dvd_pow p hrB) (Nat.pow_dvd_pow p (Nat.div_le_self K 2)) x).symm
    change F_r (u : ZMod (p ^ K)) * (F_r (u : ZMod (p ^ K)) + F_r g) = 1 ↔
      F_r (v : ZMod (p ^ K)) * (F_r (v : ZMod (p ^ K)) + F_r g) = 1
    rw [hfac (u : ZMod (p ^ K)), hfac (v : ZMod (p ^ K)), huv]
  -- Now `B < r < K`!
  have hr_gt : B < r := Nat.lt_of_not_ge hrB
  have hr1 : 1 ≤ r := by omega
  by_cases hp2 : p = 2
  · -- Case `p = 2`, `B < r < K`:
    subst hp2
    by_cases hg_even : 2 ∣ g.val
    · rcases hg_even with ⟨g₀, hg₀⟩
      by_cases hrB1 : r = B + 1
      · -- `r = B + 1`: `(u + 2^B t)(u + 2^B t + 2 g₀) - u(u + 2 g₀) = 2^(B+1) t(u + g₀) + 2^(2B) t^2 = 0 (mod 2^r)`!
        right
        intro u v huv
        have hdiff_mod : ∀ a b : ZMod (2 ^ K), F_B a = F_B b →
            F_r a * (F_r a + F_r g) = F_r b * (F_r b + F_r g) := by
          intro a b hab
          have hdvd : 2 ^ B ∣ (a - b).val := by
            rw [← ZMod.natCast_eq_zero_iff, ← map_natCast F_B, ZMod.natCast_zmod_val, map_sub,
              hab, sub_self]
          rcases hdvd with ⟨t, ht⟩
          have ha_eq : F_r a = F_r b + ((2 ^ B : ℕ) : ZMod (2 ^ r)) * (t : ZMod (2 ^ r)) := by
            have h1 : a = b + (((a - b).val : ℕ) : ZMod (2 ^ K)) := by
              rw [ZMod.natCast_zmod_val]; ring
            conv_lhs => rw [h1, ht, Nat.cast_mul]
            simp only [map_add, map_mul, map_natCast]
          have hg_eq : F_r g = 2 * (g₀ : ZMod (2 ^ r)) := by
            rw [← ZMod.natCast_zmod_val g, hg₀, map_natCast, Nat.cast_mul, Nat.cast_ofNat]
          rw [ha_eq, hg_eq]
          have h2B1 : (2 : ZMod (2 ^ r)) * ((2 ^ B : ℕ) : ZMod (2 ^ r)) = 0 := by
            rw [show (2 : ZMod (2 ^ r)) = ((2 : ℕ) : ZMod (2 ^ r)) from rfl, ← Nat.cast_mul,
              ← pow_succ', show B + 1 = r by omega, ZMod.natCast_self]
          have h2B2 : ((2 ^ B : ℕ) : ZMod (2 ^ r)) ^ 2 = 0 := by
            rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
            exact Nat.pow_dvd_pow 2 (by omega)
          calc
            (F_r b + ((2 ^ B : ℕ) : ZMod (2 ^ r)) * (t : ZMod (2 ^ r))) *
                (F_r b + ((2 ^ B : ℕ) : ZMod (2 ^ r)) * (t : ZMod (2 ^ r)) + 2 * (g₀ : ZMod (2 ^ r)))
                = F_r b * (F_r b + 2 * (g₀ : ZMod (2 ^ r))) +
                  (2 * ((2 ^ B : ℕ) : ZMod (2 ^ r))) * ((t : ZMod (2 ^ r)) * (F_r b + (g₀ : ZMod (2 ^ r)))) +
                  ((2 ^ B : ℕ) : ZMod (2 ^ r)) ^ 2 * (t : ZMod (2 ^ r)) ^ 2 := by ring
            _ = F_r b * (F_r b + 2 * (g₀ : ZMod (2 ^ r))) := by rw [h2B1, h2B2]; ring
        rw [hdiff_mod (u : ZMod (2 ^ K)) (v : ZMod (2 ^ K)) huv]
      · -- `r >= B + 2`: at most 4 solutions mod `2^r`, lifting to `<= 4 * 2^(K - r) <= 2 * 2^B`!
        left
        have hrB2 : B + 2 ≤ r := by omega
        have hr3 : 3 ≤ r := by omega
        let R_r := (Finset.univ : Finset (ZMod (2 ^ r))).filter (fun v => v * (v + F_r g) = 1)
        have hR_card : R_r.card ≤ 4 := by
          have hmap : ∀ v ∈ R_r, (v + (g₀ : ZMod (2 ^ r))) ^ 2 = (g₀ : ZMod (2 ^ r)) ^ 2 + 1 := by
            intro v hv
            have h1 : v * (v + F_r g) = 1 := (Finset.mem_filter.mp hv).2
            have hg_eq : F_r g = 2 * (g₀ : ZMod (2 ^ r)) := by
              rw [← ZMod.natCast_zmod_val g, hg₀, map_natCast, Nat.cast_mul, Nat.cast_ofNat]
            rw [hg_eq] at h1
            linear_combination h1
          by_cases hg₀_even : 2 ∣ g₀
          · -- `g₀^2 + 1` is odd, so every `v + g₀` is a unit in `(ZMod (2^r))ˣ`!
            have hodd_rhs : IsUnit ((g₀ : ZMod (2 ^ r)) ^ 2 + 1) := by
              rw [isUnit_zmod_primePow_iff (p := 2) (k := r) hr1]
              intro h2
              have h0 : (((g₀ : ZMod (2 ^ r)) ^ 2 + 1).val : ZMod 2) = 0 :=
                (ZMod.natCast_eq_zero_iff _ 2).mpr h2
              have h1 : ZMod.castHom (dvd_pow_self 2 (by omega : r ≠ 0)) (ZMod 2)
                  ((g₀ : ZMod (2 ^ r)) ^ 2 + 1) = 0 := by
                rw [← ZMod.natCast_zmod_val ((g₀ : ZMod (2 ^ r)) ^ 2 + 1), map_natCast]; exact h0
              rw [map_add, map_pow, map_natCast, map_one,
                (ZMod.natCast_eq_zero_iff g₀ 2).mpr hg₀_even] at h1
              norm_num at h1
            let U := (Finset.univ : Finset ((ZMod (2 ^ r))ˣ)).filter
              (fun w : (ZMod (2 ^ r))ˣ => (w : ZMod (2 ^ r)) ^ 2 = (g₀ : ZMod (2 ^ r)) ^ 2 + 1)
            have hU_le : U.card ≤ 4 := by
              have h := card_zmod_unit_sq_eq_le_two hr1 ((g₀ : ZMod (2 ^ r)) ^ 2 + 1)
              rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h
              exact h
            refine (Finset.card_le_card_of_injOn (fun v =>
                if hu : IsUnit (v + (g₀ : ZMod (2 ^ r))) then hu.unit else 1) ?_ ?_).trans hU_le
            · intro v hv
              have hsq := hmap v hv
              have hu : IsUnit (v + (g₀ : ZMod (2 ^ r))) :=
                isUnit_of_mul_isUnit_left (by rw [← sq, hsq]; exact hodd_rhs)
              simp only [dite_eq_left hu]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hsq⟩
            · intro v₁ hv₁ v₂ hv₂ heq
              have hu₁ : IsUnit (v₁ + (g₀ : ZMod (2 ^ r))) :=
                isUnit_of_mul_isUnit_left (by rw [← sq, hmap v₁ hv₁]; exact hodd_rhs)
              have hu₂ : IsUnit (v₂ + (g₀ : ZMod (2 ^ r))) :=
                isUnit_of_mul_isUnit_left (by rw [← sq, hmap v₂ hv₂]; exact hodd_rhs)
              simp only [dite_eq_left hu₁, dite_eq_left hu₂] at heq
              have hval' : v₁ + (g₀ : ZMod (2 ^ r)) = v₂ + (g₀ : ZMod (2 ^ r)) := by
                simpa using congrArg Units.val heq
              exact add_right_cancel hval'
          · -- `g₀` is odd, so `g₀^2 + 1 ≡ 2 (mod 4)`, ZERO squares mod `2^r` (`r >= 3`)!
            have hemp : R_r = ∅ := by
              ext v
              simp only [Finset.notMem_empty, iff_false]
              intro hv
              have hsq := hmap v hv
              have hmod4 := congrArg (ZMod.castHom (Nat.pow_dvd_pow 2 (by omega : 2 ≤ r)) (ZMod 4)) hsq
              simp only [map_pow, map_add, map_natCast, map_one] at hmod4
              have ha_odd : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (g₀ : ZMod 4) ≠ 0 := by
                rw [map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
                exact hg₀_even
              exact zmod4_odd_sq_ne_add_one (g₀ : ZMod 4)
                (ZMod.castHom (Nat.pow_dvd_pow 2 (by omega : 2 ≤ r)) (ZMod 4) v + (g₀ : ZMod 4))
                ha_odd hmod4
            rw [hemp, Finset.card_empty]; omega
        -- Count lifts from `R_r` to `S`: each `v ∈ R_r` has `2^(K - r)` lifts in `ZMod (2^K)`!
        have hS_le : S.card ≤ R_r.card * 2 ^ (K - r) := by
          have hsub : S.image (fun u : (ZMod (2 ^ K))ˣ => (u : ZMod (2 ^ K))) ⊆
              R_r.biUnion (fun v => (Finset.univ : Finset (ZMod (2 ^ K))).filter (fun x => F_r x = v)) := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
            exact Finset.mem_biUnion.mpr ⟨F_r (u : ZMod (2 ^ K)),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          calc
            S.card = (S.image (fun u : (ZMod (2 ^ K))ˣ => (u : ZMod (2 ^ K)))).card :=
              (Finset.card_image_of_injective S Units.val_injective).symm
            _ ≤ (R_r.biUnion (fun v => (Finset.univ : Finset (ZMod (2 ^ K))).filter (fun x => F_r x = v))).card :=
              Finset.card_le_card hsub
            _ ≤ ∑ v ∈ R_r, ((Finset.univ : Finset (ZMod (2 ^ K))).filter (fun x => F_r x = v)).card :=
              Finset.card_biUnion_le
            _ = ∑ _v ∈ R_r, 2 ^ (K - r) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [card_zmod_castHom_fiber (Nat.pow_dvd_pow 2 hr.le) v, Nat.pow_div hr.le (by decide)]
            _ = R_r.card * 2 ^ (K - r) := by rw [Finset.sum_const, smul_eq_mul]
        calc
          S.card ≤ R_r.card * 2 ^ (K - r) := hS_le
          _ ≤ 4 * 2 ^ (K - r) := Nat.mul_le_mul_right _ hR_card
          _ = 2 * 2 ^ (K - r + 1) := by rw [pow_succ']; ring
          _ ≤ 2 * 2 ^ B := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega))
    · -- `g.val` is odd: `u` is odd ⇒ `u + g` is even ⇒ `u(u + g)` is even ≠ `1 (mod 2^r)`!
      left
      have hemp : S = ∅ := by
        ext u
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h1
        have hmod2 := congrArg (ZMod.castHom (dvd_pow_self 2 (by omega : r ≠ 0)) (ZMod 2)) h1
        simp only [map_mul, map_add, map_one] at hmod2
        have hu1 : ZMod.castHom (dvd_pow_self 2 (by omega : r ≠ 0)) (ZMod 2) (F_r (u : ZMod (2 ^ K))) = 1 := by
          have hu_ndvd : ¬ 2 ∣ (u : ZMod (2 ^ K)).val := (isUnit_zmod_primePow_iff (p := 2) (k := K) (by omega) _).mp u.isUnit
          have hcast : ZMod.castHom (dvd_pow_self 2 (by omega : r ≠ 0)) (ZMod 2) (F_r (u : ZMod (2 ^ K))) =
              ((u : ZMod (2 ^ K)).val : ZMod 2) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ K)), map_natCast, map_natCast]
          rw [hcast]
          have hne : ((u : ZMod (2 ^ K)).val : ZMod 2) ≠ 0 := by
            rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact hu_ndvd
          exact zmod2_eq_one_of_ne_zero _ hne
        have hg1 : ZMod.castHom (dvd_pow_self 2 (by omega : r ≠ 0)) (ZMod 2) (F_r g) = 1 := by
          have hcast : ZMod.castHom (dvd_pow_self 2 (by omega : r ≠ 0)) (ZMod 2) (F_r g) = (g.val : ZMod 2) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val g, map_natCast, map_natCast]
          rw [hcast]
          have hne : (g.val : ZMod 2) ≠ 0 := by
            rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact hg_even
          exact zmod2_eq_one_of_ne_zero _ hne
        rw [hu1, hg1, one_mul, show (1 : ZMod 2) + 1 = 2 by ring] at hmod2
        exact zmod2_two_ne_one hmod2
      rw [hemp, Finset.card_empty]; omega
  · -- Case `p` ODD (`p ≠ 2`), `B < r < K`:
    have h2_unit_r : IsUnit (2 : ZMod (p ^ r)) := by
      change IsUnit ((2 : ℕ) : ZMod (p ^ r))
      rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp hr1]
      intro h; have := Nat.le_of_dvd (by decide) h; have := hp.two_le; omega
    have h2_unit_K : IsUnit (2 : ZMod (p ^ K)) := by
      change IsUnit ((2 : ℕ) : ZMod (p ^ K))
      rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)]
      intro h; have := Nat.le_of_dvd (by decide) h; have := hp.two_le; omega
    have h4_unit_r : IsUnit (4 : ZMod (p ^ r)) := by
      rw [show (4 : ZMod (p ^ r)) = 2 * 2 by ring]; exact h2_unit_r.mul h2_unit_r
    -- Complete the square in `ZMod (p^r)`: `x(x+g) = 1 ↔ (2x + g)^2 = g^2 + 4`.
    have hsq_iff : ∀ x : ZMod (p ^ r), x * (x + F_r g) = 1 ↔ (2 * x + F_r g) ^ 2 = (F_r g) ^ 2 + 4 := by
      intro x
      have hid : (2 * x + F_r g) ^ 2 - ((F_r g) ^ 2 + 4) = 4 * (x * (x + F_r g) - 1) := by ring
      constructor
      · intro h; rw [← sub_eq_zero, hid, h, sub_self, mul_zero]
      · intro h
        rw [← sub_eq_zero] at h ⊢
        rw [hid] at h
        exact h4_unit_r.mul_right_inj.mp (h.trans (mul_zero _).symm)
    let Δ : ℕ := g.val ^ 2 + 4
    have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
    let t : ℕ := Δ.factorization p
    have hpt_dvd : p ^ t ∣ Δ := Nat.ordProj_dvd Δ p
    have hpt_max : ¬ p ^ (t + 1) ∣ Δ := by
      intro h
      have hle := (hp.pow_dvd_iff_le_factorization hΔ_pos.ne').mp h
      omega
    have hΔ_cast : (Δ : ZMod (p ^ r)) = (F_r g) ^ 2 + 4 := by
      dsimp only [Δ]
      conv_rhs => rw [← ZMod.natCast_zmod_val g, map_natCast]
      simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    by_cases hrt : r ≤ t
    · -- `p^r ∣ Δ`: `(2x + g)^2 = 0 (mod p^r) ↔ p^((r+1)/2) ∣ (2x + g)`, and `(r+1)/2 <= B`!
      right
      have hΔ0 : (F_r g) ^ 2 + 4 = 0 := by
        rw [← hΔ_cast, ZMod.natCast_eq_zero_iff]
        exact (Nat.pow_dvd_pow p hrt).trans hpt_dvd
      have hdiv_iff : ∀ u : ZMod (p ^ K),
          F_r u * (F_r u + F_r g) = 1 ↔ p ^ ((r + 1) / 2) ∣ (2 * u + g).val := by
        intro u
        rw [hsq_iff, hΔ0]
        have h1 : (2 * F_r u + F_r g) ^ 2 = 0 ↔ p ^ r ∣ (2 * u + g).val ^ 2 := by
          have hcast : 2 * F_r u + F_r g = ((2 * u + g).val : ZMod (p ^ r)) := by
            rw [← map_natCast F_r, ZMod.natCast_zmod_val, map_add, map_mul, map_ofNat]
          rw [hcast, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
        rw [h1, prime_pow_dvd_sq_iff hp r]
      intro u v huv
      rw [hdiv_iff, hdiv_iff]
      have hle_B : (r + 1) / 2 ≤ B := by omega
      have hsame : ZMod.castHom (Nat.pow_dvd_pow p (le_trans hle_B (Nat.div_le_self K 2)))
          (ZMod (p ^ ((r + 1) / 2))) (2 * (u : ZMod (p ^ K)) + g) =
          ZMod.castHom (Nat.pow_dvd_pow p (le_trans hle_B (Nat.div_le_self K 2)))
          (ZMod (p ^ ((r + 1) / 2))) (2 * (v : ZMod (p ^ K)) + g) := by
        let F1 := ZMod.castHom (Nat.pow_dvd_pow p hle_B) (ZMod (p ^ ((r + 1) / 2)))
        have hfac : ∀ x : ZMod (p ^ K),
            ZMod.castHom (Nat.pow_dvd_pow p (le_trans hle_B (Nat.div_le_self K 2)))
              (ZMod (p ^ ((r + 1) / 2))) x = F1 (F_B x) := fun x =>
          (castHom_comp_apply (Nat.pow_dvd_pow p hle_B) (Nat.pow_dvd_pow p (Nat.div_le_self K 2)) x).symm
        have huv' : F_B (u : ZMod (p ^ K)) = F_B (v : ZMod (p ^ K)) := huv
        rw [hfac, hfac, map_add, map_mul, map_add, map_mul, huv']
        simp only [map_add, map_mul]
      have hiff : ∀ x : ZMod (p ^ K),
          p ^ ((r + 1) / 2) ∣ x.val ↔
            ZMod.castHom (Nat.pow_dvd_pow p (le_trans hle_B (Nat.div_le_self K 2)))
              (ZMod (p ^ ((r + 1) / 2))) x = 0 := fun x => by
        let F2 := ZMod.castHom (Nat.pow_dvd_pow p (le_trans hle_B (Nat.div_le_self K 2)))
          (ZMod (p ^ ((r + 1) / 2)))
        change _ ↔ F2 x = 0
        rw [← ZMod.natCast_eq_zero_iff, ← map_natCast F2, ZMod.natCast_zmod_val]
      rw [hiff, hiff, hsame]
    · -- `t < r`:
      have htr : t < r := Nat.lt_of_not_ge hrt
      rcases Nat.even_or_odd t with ⟨e, he⟩ | ⟨e, he⟩
      · -- `t = 2 * e`:
        have hte : t = 2 * e := by omega
        by_cases hreB : r - e ≤ B
        · -- `r - e <= B`: `u ≡ v (mod p^B)` preserves `u(u+g) = 1 (mod p^r)`!
          right
          have hstep : ∀ a b : ZMod (p ^ K), F_B a = F_B b →
              F_r a * (F_r a + F_r g) = 1 → F_r b * (F_r b + F_r g) = 1 := by
            intro a b hab ha
            rw [hsq_iff] at ha ⊢
            -- First show `p^e ∣ (2*a + g).val`!
            have hpe_a : p ^ e ∣ (2 * a + g).val := by
              have h1 : (((2 * a + g).val ^ 2 : ℕ) : ZMod (p ^ r)) = (Δ : ZMod (p ^ r)) := by
                have hc : 2 * F_r a + F_r g = ((2 * a + g).val : ZMod (p ^ r)) := by
                  rw [← map_natCast F_r, ZMod.natCast_zmod_val, map_add, map_mul, map_ofNat]
                rw [Nat.cast_pow, ← hc, ha, hΔ_cast]
              have h2 := congrArg (ZMod.castHom (Nat.pow_dvd_pow p (by omega : 2 * e ≤ r))
                (ZMod (p ^ (2 * e)))) h1
              simp only [map_natCast] at h2
              rw [(ZMod.natCast_eq_zero_iff Δ (p ^ (2 * e))).mpr (hte ▸ hpt_dvd)] at h2
              have h2e : p ^ (2 * e) ∣ (2 * a + g).val ^ 2 :=
                (ZMod.natCast_eq_zero_iff _ _).mp h2
              have := (prime_pow_dvd_sq_iff hp (2 * e) _).mp h2e
              rwa [show (2 * e + 1) / 2 = e by omega] at this
            have hdiff_dvd : p ^ B ∣ (b - a).val := by
              rw [← ZMod.natCast_eq_zero_iff, ← map_natCast F_B, ZMod.natCast_zmod_val, map_sub,
                hab, sub_self]
            rcases hdiff_dvd with ⟨z, hz⟩
            have hb_eq : 2 * F_r b + F_r g = (2 * F_r a + F_r g) +
                2 * (((p ^ B : ℕ) : ZMod (p ^ r)) * (z : ZMod (p ^ r))) := by
              have h1 : b = a + (((b - a).val : ℕ) : ZMod (p ^ K)) := by
                rw [ZMod.natCast_zmod_val]; ring
              conv_lhs => rw [h1, hz, Nat.cast_mul]
              simp only [map_add, map_mul, map_natCast]
              ring
            rw [hb_eq]
            have hterm1 : (2 * F_r a + F_r g) * ((p ^ B : ℕ) : ZMod (p ^ r)) = 0 := by
              have hc : 2 * F_r a + F_r g = ((2 * a + g).val : ZMod (p ^ r)) := by
                rw [← map_natCast F_r, ZMod.natCast_zmod_val, map_add, map_mul, map_ofNat]
              rcases hpe_a with ⟨q, hq⟩
              rw [hc, hq, Nat.cast_mul, mul_assoc, mul_comm (q : ZMod (p ^ r)), ← mul_assoc,
                ← Nat.cast_mul, ← pow_add,
                (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p (by omega : r ≤ e + B)), zero_mul]
            have hterm2 : ((p ^ B : ℕ) : ZMod (p ^ r)) ^ 2 = 0 := by
              rw [← Nat.cast_pow, ← pow_mul,
                (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p (by omega : r ≤ B * 2))]
            calc
              (2 * F_r a + F_r g + 2 * (((p ^ B : ℕ) : ZMod (p ^ r)) * (z : ZMod (p ^ r)))) ^ 2
                  = (2 * F_r a + F_r g) ^ 2 +
                    4 * (z : ZMod (p ^ r)) * ((2 * F_r a + F_r g) * ((p ^ B : ℕ) : ZMod (p ^ r))) +
                    4 * (z : ZMod (p ^ r)) ^ 2 * ((p ^ B : ℕ) : ZMod (p ^ r)) ^ 2 := by ring
              _ = (F_r g) ^ 2 + 4 := by rw [ha, hterm1, hterm2]; ring
          intro u v huv
          exact ⟨hstep _ _ huv, hstep _ _ huv.symm⟩
        · -- `r - e > B` (so `r - e >= B + 1`, `K - (r - e) <= B`): at most `2 * p^B` solutions!
          left
          have hre_gt : B + 1 ≤ r - e := by omega
          let Δ₀ : ℕ := Δ / p ^ (2 * e)
          have hΔ_eq : Δ = p ^ (2 * e) * Δ₀ := (Nat.mul_div_cancel' (hte ▸ hpt_dvd)).symm
          have hΔ₀_ndvd : ¬ p ∣ Δ₀ := by
            intro h
            apply hpt_max
            rcases h with ⟨q, hq⟩
            refine ⟨q, ?_⟩
            rw [hΔ_eq, hq, hte, pow_succ]
            ring
          let m_r : ℕ := r - 2 * e
          have hm_r : 1 ≤ m_r := by omega
          let _ : NeZero (p ^ m_r) := ⟨pow_ne_zero m_r hp.ne_zero⟩
          let _ : NeZero (p ^ (K - e)) := ⟨pow_ne_zero (K - e) hp.ne_zero⟩
          -- Map each `u ∈ S` to `w = (2u + g).val / p^e : ZMod (p^(K - e))`!
          have hpe_all : ∀ u ∈ S, p ^ e ∣ (2 * (u : ZMod (p ^ K)) + g).val := by
            intro u hu
            have ha := (hsq_iff (F_r (u : ZMod (p ^ K)))).mp (Finset.mem_filter.mp hu).2
            have h1 : (((2 * (u : ZMod (p ^ K)) + g).val ^ 2 : ℕ) : ZMod (p ^ r)) = (Δ : ZMod (p ^ r)) := by
              have hc : 2 * F_r (u : ZMod (p ^ K)) + F_r g = ((2 * (u : ZMod (p ^ K)) + g).val : ZMod (p ^ r)) := by
                rw [← map_natCast F_r, ZMod.natCast_zmod_val, map_add, map_mul, map_ofNat]
              rw [Nat.cast_pow, ← hc, ha, hΔ_cast]
            have h2 := congrArg (ZMod.castHom (Nat.pow_dvd_pow p (by omega : 2 * e ≤ r)) (ZMod (p ^ (2 * e)))) h1
            simp only [map_natCast] at h2
            rw [(ZMod.natCast_eq_zero_iff Δ (p ^ (2 * e))).mpr (hte ▸ hpt_dvd)] at h2
            have hd2e : p ^ (2 * e) ∣ (2 * (u : ZMod (p ^ K)) + g).val ^ 2 :=
              (ZMod.natCast_eq_zero_iff _ _).mp h2
            have := (prime_pow_dvd_sq_iff hp (2 * e) _).mp hd2e
            rwa [show (2 * e + 1) / 2 = e by omega] at this
          -- Show `w mod p^(m_r)` satisfies `w^2 = Δ₀` in `ZMod (p^m_r)` (hence is a unit!).
          let U_m := (Finset.univ : Finset ((ZMod (p ^ m_r))ˣ)).filter
            (fun w : (ZMod (p ^ m_r))ˣ => (w : ZMod (p ^ m_r)) ^ 2 = (Δ₀ : ZMod (p ^ m_r)))
          have hU_card : U_m.card ≤ 2 := card_zmod_unit_sq_eq_le_odd hp2 hm_r (Δ₀ : ZMod (p ^ m_r))
          let F_m := ZMod.castHom (Nat.pow_dvd_pow p (by omega : m_r ≤ K - e)) (ZMod (p ^ m_r))
          let phi : (ZMod (p ^ K))ˣ → ZMod (p ^ (K - e)) :=
            fun u => (((2 * (u : ZMod (p ^ K)) + g).val / p ^ e : ℕ) : ZMod (p ^ (K - e)))
          have hphi_inj : Set.InjOn phi (S : Set (ZMod (p ^ K))ˣ) := by
            intro u₁ hu₁ u₂ hu₂ heq
            have hlt1 : (2 * (u₁ : ZMod (p ^ K)) + g).val / p ^ e < p ^ (K - e) := by
              apply (Nat.div_lt_iff_lt_mul (pow_pos hp.pos e)).mpr
              rw [← pow_add, Nat.sub_add_cancel (by omega : e ≤ K)]
              exact ZMod.val_lt _
            have hlt2 : (2 * (u₂ : ZMod (p ^ K)) + g).val / p ^ e < p ^ (K - e) := by
              apply (Nat.div_lt_iff_lt_mul (pow_pos hp.pos e)).mpr
              rw [← pow_add, Nat.sub_add_cancel (by omega : e ≤ K)]
              exact ZMod.val_lt _
            have hval := congrArg ZMod.val heq
            dsimp only [phi] at hval
            rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
            have hveq : (2 * (u₁ : ZMod (p ^ K)) + g).val = (2 * (u₂ : ZMod (p ^ K)) + g).val := by
              rw [← Nat.mul_div_cancel' (hpe_all u₁ hu₁), ← Nat.mul_div_cancel' (hpe_all u₂ hu₂), hval]
            have hzeq : 2 * (u₁ : ZMod (p ^ K)) + g = 2 * (u₂ : ZMod (p ^ K)) + g :=
              ZMod.val_injective _ hveq
            exact Units.ext (h2_unit_K.mul_right_inj.mp (add_right_cancel hzeq))
          have hphi_mem : ∀ u ∈ S,
              F_m (phi u) ∈ U_m.image (fun w : (ZMod (p ^ m_r))ˣ => (w : ZMod (p ^ m_r))) := by
            intro u hu
            have ha := (hsq_iff (F_r (u : ZMod (p ^ K)))).mp (Finset.mem_filter.mp hu).2
            let q := (2 * (u : ZMod (p ^ K)) + g).val / p ^ e
            have hq_mul : p ^ e * q = (2 * (u : ZMod (p ^ K)) + g).val :=
              Nat.mul_div_cancel' (hpe_all u hu)
            have hsq_r : ((p ^ (2 * e) * q ^ 2 : ℕ) : ZMod (p ^ r)) = ((p ^ (2 * e) * Δ₀ : ℕ) : ZMod (p ^ r)) := by
              have h1 : (p ^ (2 * e) * q ^ 2 : ℕ) = (2 * (u : ZMod (p ^ K)) + g).val ^ 2 := by
                rw [← hq_mul, mul_pow, ← pow_mul, mul_comm e 2]
              rw [h1, ← hΔ_eq, Nat.cast_pow]
              have hc : 2 * F_r (u : ZMod (p ^ K)) + F_r g = ((2 * (u : ZMod (p ^ K)) + g).val : ZMod (p ^ r)) := by
                rw [← map_natCast F_r, ZMod.natCast_zmod_val, map_add, map_mul, map_ofNat]
              rw [← hc, ha, hΔ_cast]
            have hsq_mr : (q : ZMod (p ^ m_r)) ^ 2 = (Δ₀ : ZMod (p ^ m_r)) := by
              rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
              have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hsq_r
              have hsub : ((p ^ r : ℕ) : ℤ) ∣ ((p ^ (2 * e) * q ^ 2 : ℕ) : ℤ) - ((p ^ (2 * e) * Δ₀ : ℕ) : ℤ) :=
                Int.modEq_iff_dvd.mp (by exact_mod_cast hmod.symm)
              have hrmul : ((p ^ r : ℕ) : ℤ) = ((p ^ (2 * e) : ℕ) : ℤ) * ((p ^ m_r : ℕ) : ℤ) := by
                rw [← Nat.cast_mul, ← pow_add, show 2 * e + m_r = r by omega]
              have hdiff : ((p ^ (2 * e) * q ^ 2 : ℕ) : ℤ) - ((p ^ (2 * e) * Δ₀ : ℕ) : ℤ) =
                  ((p ^ (2 * e) : ℕ) : ℤ) * (((q ^ 2 : ℕ) : ℤ) - (Δ₀ : ℤ)) := by push_cast; ring
              rw [hrmul, hdiff] at hsub
              have hcancel := (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr (pow_ne_zero (2 * e) hp.ne_zero))).mp hsub
              exact (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hcancel)).symm
            have hFm_q : F_m (phi u) = (q : ZMod (p ^ m_r)) := by
              dsimp only [phi, F_m]; rw [map_natCast]
            have hq_u : IsUnit (q : ZMod (p ^ m_r)) := by
              have hΔ_u : IsUnit (Δ₀ : ZMod (p ^ m_r)) :=
                (ZMod.isUnit_natCast_iff_not_dvd_pow hp hm_r).mpr hΔ₀_ndvd
              exact isUnit_of_mul_isUnit_left (by rw [← sq, hsq_mr]; exact hΔ_u)
            rcases hq_u with ⟨w, hw⟩
            refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [hw]; exact hsq_mr
            · rw [hw, hFm_q]
          have hS_le : S.card ≤ U_m.card * p ^ (K - e - m_r) := by
            let imgU := U_m.image (fun w : (ZMod (p ^ m_r))ˣ => (w : ZMod (p ^ m_r)))
            have hsub : S.image phi ⊆ imgU.biUnion (fun v =>
                (Finset.univ : Finset (ZMod (p ^ (K - e)))).filter (fun x => F_m x = v)) := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
              exact Finset.mem_biUnion.mpr ⟨F_m (phi u), hphi_mem u hu,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
            calc
              S.card = (S.image phi).card := (Finset.card_image_of_injOn hphi_inj).symm
              _ ≤ (imgU.biUnion (fun v =>
                  (Finset.univ : Finset (ZMod (p ^ (K - e)))).filter (fun x => F_m x = v))).card :=
                Finset.card_le_card hsub
              _ ≤ ∑ v ∈ imgU, ((Finset.univ : Finset (ZMod (p ^ (K - e)))).filter (fun x => F_m x = v)).card :=
                Finset.card_biUnion_le
              _ = ∑ _v ∈ imgU, p ^ (K - e - m_r) := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [card_zmod_castHom_fiber (Nat.pow_dvd_pow p (by omega : m_r ≤ K - e)) v,
                  Nat.pow_div (by omega : m_r ≤ K - e) hp.pos]
              _ = imgU.card * p ^ (K - e - m_r) := by rw [Finset.sum_const, smul_eq_mul]
              _ = U_m.card * p ^ (K - e - m_r) := by
                rw [Finset.card_image_of_injective _ Units.val_injective]
          calc
            S.card ≤ U_m.card * p ^ (K - e - m_r) := hS_le
            _ ≤ 2 * p ^ (K - e - m_r) := Nat.mul_le_mul_right _ hU_card
            _ ≤ 2 * p ^ B := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos (by omega))
      · -- `t = 2 * e + 1` is ODD and `t < r`: ZERO solutions (`v_p((2u+g)^2)` is even, cannot equal `t`)!
        left
        have hemp : S = ∅ := by
          ext u
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hu
          have ha := (hsq_iff (F_r (u : ZMod (p ^ K)))).mp hu
          have h1 : (((2 * (u : ZMod (p ^ K)) + g).val ^ 2 : ℕ) : ZMod (p ^ r)) = (Δ : ZMod (p ^ r)) := by
            have hc : 2 * F_r (u : ZMod (p ^ K)) + F_r g = ((2 * (u : ZMod (p ^ K)) + g).val : ZMod (p ^ r)) := by
              rw [← map_natCast F_r, ZMod.natCast_zmod_val, map_add, map_mul, map_ofNat]
            rw [Nat.cast_pow, ← hc, ha, hΔ_cast]
          -- Reduce mod `p^t` to get `p^t ∣ x^2`, so `p^(e+1) ∣ x`, so `p^(2e+2) = p^(t+1) ∣ x^2`, so `p^(t+1) ∣ Δ`, contradiction!
          have h2 := congrArg (ZMod.castHom (Nat.pow_dvd_pow p htr.le) (ZMod (p ^ t))) h1
          simp only [map_natCast] at h2
          rw [(ZMod.natCast_eq_zero_iff Δ (p ^ t)).mpr hpt_dvd] at h2
          have hdt : p ^ t ∣ (2 * (u : ZMod (p ^ K)) + g).val ^ 2 := (ZMod.natCast_eq_zero_iff _ _).mp h2
          have hde1 : p ^ (e + 1) ∣ (2 * (u : ZMod (p ^ K)) + g).val := by
            have := (prime_pow_dvd_sq_iff hp t _).mp hdt
            rwa [show (t + 1) / 2 = e + 1 by omega] at this
          have hdt1_sq : p ^ (t + 1) ∣ (2 * (u : ZMod (p ^ K)) + g).val ^ 2 := by
            rw [show t + 1 = (e + 1) * 2 by omega, pow_mul]
            exact pow_dvd_pow_of_dvd hde1 2
          have h3 := congrArg (ZMod.castHom (Nat.pow_dvd_pow p (by omega : t + 1 ≤ r)) (ZMod (p ^ (t + 1)))) h1
          simp only [map_natCast] at h3
          rw [(ZMod.natCast_eq_zero_iff _ (p ^ (t + 1))).mpr hdt1_sq] at h3
          exact hpt_max ((ZMod.natCast_eq_zero_iff Δ (p ^ (t + 1))).mp h3.symm)
        rw [hemp, Finset.card_empty]; omega

/-- Primitive prime-power Weil bound for `restrictedKloosterman p K r g m n` (`1 <= K`, `0 <= r < K`,
    `¬ (p ∣ m ∧ p ∣ n)`): `‖S‖ <= (K + 1) * sqrt(p^K)`. -/
theorem norm_restrictedKloosterman_primitive_le {p K r : ℕ} [Fact p.Prime]
    [NeZero (p ^ K)] [NeZero (p ^ r)]
    (hK : 1 ≤ K) (hr : r < K) (g m n : ZMod (p ^ K))
    (hprim : ¬ (p ∣ m.val ∧ p ∣ n.val)) :
    ‖restrictedKloosterman p K r hr.le g m n‖ ≤
      ((K + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ K : ℕ) : ℝ) := by
  have hp : p.Prime := Fact.out
  by_cases hK1 : K = 1
  · -- Base case `K = 1`: `r = 0`, apply `KloostermanWeilPrimeKit.kloostermanSum_weil_bound_prime`!
    subst hK1
    have hr0 : r = 0 := by omega
    subst hr0
    rw [restrictedKloosterman_zero_eq_kloostermanSum]
    -- Transfer `ZMod (p^1)` to `ZMod p`!
    let e : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
    have hkeq : kloostermanSum n m = kloostermanSum (e n) (e m) := by
      unfold kloostermanSum
      refine Finset.sum_bij (fun u _ => Units.map e.toMonoidHom u) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ _ u₂ _ h; exact Units.ext (e.injective (congrArg Units.val h))
      · intro v _
        exact ⟨Units.map e.symm.toMonoidHom v, Finset.mem_univ _, by apply Units.ext; simp⟩
      · intro u _
        have hmap : e (n * (u : ZMod (p ^ 1)) + m * (↑u⁻¹ : ZMod (p ^ 1))) =
            e n * ((Units.map e.toMonoidHom u : (ZMod p)ˣ) : ZMod p) +
              e m * (↑(Units.map e.toMonoidHom u)⁻¹ : ZMod p) := by
          simp
        have hval : (n * (u : ZMod (p ^ 1)) + m * (↑u⁻¹ : ZMod (p ^ 1))).val =
            (e n * ((Units.map e.toMonoidHom u : (ZMod p)ˣ) : ZMod p) +
              e m * (↑(Units.map e.toMonoidHom u)⁻¹ : ZMod p)).val := by
          rw [← hmap]; exact (ringEquivCongr_val (pow_one p) _).symm
        conv_lhs => rw [← ZMod.natCast_zmod_val (n * _ + m * _), ← Int.cast_natCast,
          stdAddChar_intCast_eq_phase]
        conv_rhs => rw [← ZMod.natCast_zmod_val (e n * _ + e m * _), ← Int.cast_natCast,
          stdAddChar_intCast_eq_phase]
        rw [hval]; congr 1; congr 1; exact_mod_cast pow_one p
    rw [hkeq]
    have hpow1R : ((p ^ 1 : ℕ) : ℝ) = (p : ℝ) := by simp
    rw [hpow1R]
    have h2 : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2]
    have hsqrt1 : 1 ≤ Real.sqrt (p : ℝ) := by
      have := Real.sqrt_le_sqrt (by exact_mod_cast hp.one_lt.le : (1 : ℝ) ≤ (p : ℝ))
      rwa [Real.sqrt_one] at this
    by_cases hm0 : e m = 0
    · by_cases hn0 : e n = 0
      · exfalso
        apply hprim
        have hmv : (e m).val = m.val := ringEquivCongr_val (pow_one p) m
        have hnv : (e n).val = n.val := ringEquivCongr_val (pow_one p) n
        have hm_z : m.val = 0 := by rw [← hmv, hm0]; simp
        have hn_z : n.val = 0 := by rw [← hnv, hn0]; simp
        exact ⟨hm_z ▸ dvd_zero p, hn_z ▸ dvd_zero p⟩
      · rw [hm0, kloostermanSum_zero_right_prime hn0, norm_neg, norm_one]; linarith
    · by_cases hn0 : e n = 0
      · rw [hn0, kloostermanSum_zero_left_prime hm0, norm_neg, norm_one]; linarith
      · exact kloostermanSum_weil_bound_prime hn0 hm0
  · -- Case `K >= 2`: apply `restrictedKloosterman_dichotomy`!
    have hK2 : 2 ≤ K := by omega
    let _ : NeZero (p ^ (K / 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    rcases restrictedKloosterman_dichotomy hK2 hr g with hcard | hinv
    · -- Trivial branch: at most `2 * p^(K/2)` terms!
      unfold restrictedKloosterman
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_stdAddChar, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hpow_le : (p : ℝ) ^ (K / 2) ≤ Real.sqrt ((p ^ K : ℕ) : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (K / 2)), ← pow_mul, Nat.cast_pow]
        exact Real.sqrt_le_sqrt (pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega))
      have h2le : (2 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ K + 1 by omega)
      calc
        _ ≤ 2 * (p : ℝ) ^ (K / 2) := by exact_mod_cast hcard
        _ ≤ 2 * Real.sqrt ((p ^ K : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
        _ ≤ ((K + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ K : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h2le (Real.sqrt_nonneg _)
    · -- Invariance branch: equals `modBRestrictedSum p K W m n`!
      let F_r := ZMod.castHom (Nat.pow_dvd_pow p hr.le) (ZMod (p ^ r))
      let F_B := ZMod.castHom (Nat.pow_dvd_pow p (Nat.div_le_self K 2)) (ZMod (p ^ (K / 2)))
      let W : ZMod (p ^ (K / 2)) → Prop := fun y =>
        ∃ u : (ZMod (p ^ K))ˣ, F_B (u : ZMod (p ^ K)) = y ∧
          F_r (u : ZMod (p ^ K)) * (F_r (u : ZMod (p ^ K)) + F_r g) = 1
      have heq : restrictedKloosterman p K r hr.le g m n = modBRestrictedSum p K W m n := by
        unfold restrictedKloosterman modBRestrictedSum
        congr 1
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, W]
        constructor
        · intro h; exact ⟨u, rfl, h⟩
        · rintro ⟨v, hv, hvr⟩; exact (hinv u v hv.symm).mpr hvr
      rw [heq]
      exact norm_modBRestrictedSum_le hK2 W hprim

/-- **Full prime-power Weil bound for `restrictedKloosterman p k r g m n`**:
    For ALL primes `p`, ALL `k >= 1`, ALL `0 <= r < k`, and ALL `g, m, n : ZMod (p^k)`,
    `‖restrictedKloosterman p k r hr.le g m n‖ <= cuspWeilMajorant m.val n.val (p^k)`. -/
theorem norm_restrictedKloosterman_le_cuspWeilMajorant {p k r : ℕ} [Fact p.Prime]
    [NeZero (p ^ k)] [NeZero (p ^ r)]
    (hk : 1 ≤ k) (hr : r < k) (g m n : ZMod (p ^ k)) :
    ‖restrictedKloosterman p k r hr.le g m n‖ ≤ cuspWeilMajorant m.val n.val (p ^ k) := by
  have hp : p.Prime := Fact.out
  let d := Nat.gcd (Nat.gcd m.val n.val) (p ^ k)
  have hd_dvd : d ∣ p ^ k := Nat.gcd_dvd_right _ _
  obtain ⟨j, hjk, hdj⟩ := (Nat.dvd_prime_pow hp).mp hd_dvd
  have hcard_pk : (p ^ k).divisors.card = k + 1 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]
  have hmaj : cuspWeilMajorant m.val n.val (p ^ k) =
      Real.sqrt ((p ^ j : ℕ) : ℝ) * Real.sqrt ((p ^ k : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    unfold cuspWeilMajorant
    change Real.sqrt (d : ℝ) * Real.sqrt ((p ^ k : ℕ) : ℝ) * ((p ^ k).divisors.card : ℝ) = _
    rw [hdj, hcard_pk]
  rw [hmaj]
  by_cases hsub : k - j ≤ r
  · -- Trivial cardinality bound via `PrimePowerSquareRoots.card_zmod_monic_quadratic_le`!
    let F_r := ZMod.castHom (Nat.pow_dvd_pow p hr.le) (ZMod (p ^ r))
    let S := (Finset.univ : Finset ((ZMod (p ^ k))ˣ)).filter (fun u : (ZMod (p ^ k))ˣ =>
        F_r (u : ZMod (p ^ k)) * (F_r (u : ZMod (p ^ k)) + F_r g) = 1)
    let R_r := (Finset.univ : Finset (ZMod (p ^ r))).filter (fun v => v * (v + F_r g) = 1)
    have hR_le : R_r.card ≤ 2 * p ^ (r / 2) :=
      PrimePowerSquareRoots.card_zmod_monic_quadratic_le (F_r g)
    have hS_le : S.card ≤ R_r.card * p ^ (k - r) := by
      have hsub_s : S.image (fun u : (ZMod (p ^ k))ˣ => (u : ZMod (p ^ k))) ⊆
          R_r.biUnion (fun v => (Finset.univ : Finset (ZMod (p ^ k))).filter (fun x => F_r x = v)) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨F_r (u : ZMod (p ^ k)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      calc
        S.card = (S.image (fun u : (ZMod (p ^ k))ˣ => (u : ZMod (p ^ k)))).card :=
          (Finset.card_image_of_injective S Units.val_injective).symm
        _ ≤ (R_r.biUnion (fun v => (Finset.univ : Finset (ZMod (p ^ k))).filter (fun x => F_r x = v))).card :=
          Finset.card_le_card hsub_s
        _ ≤ ∑ v ∈ R_r, ((Finset.univ : Finset (ZMod (p ^ k))).filter (fun x => F_r x = v)).card :=
          Finset.card_biUnion_le
        _ = ∑ _v ∈ R_r, p ^ (k - r) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [card_zmod_castHom_fiber (Nat.pow_dvd_pow p hr.le) v, Nat.pow_div hr.le hp.pos]
        _ = R_r.card * p ^ (k - r) := by rw [Finset.sum_const, smul_eq_mul]
    have hpow_le : ((p ^ (r / 2) * p ^ (k - r) : ℕ) : ℝ) ≤
        Real.sqrt ((p ^ j : ℕ) : ℝ) * Real.sqrt ((p ^ k : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, ← pow_add, ← pow_add,
        ← Real.sqrt_sq (Nat.cast_nonneg _), ← Nat.cast_pow, ← pow_mul]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.pow_le_pow_right hp.pos (by omega))
    have h2le : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 1 by omega)
    unfold restrictedKloosterman
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_stdAddChar, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hSR : (S.card : ℝ) ≤ 2 * ((p ^ (r / 2) * p ^ (k - r) : ℕ) : ℝ) := by
      have hnat : S.card ≤ 2 * (p ^ (r / 2) * p ^ (k - r)) :=
        hS_le.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hR_le)
      exact_mod_cast hnat
    calc
      (S.card : ℝ) ≤ 2 * ((p ^ (r / 2) * p ^ (k - r) : ℕ) : ℝ) := hSR
      _ ≤ 2 * (Real.sqrt ((p ^ j : ℕ) : ℝ) * Real.sqrt ((p ^ k : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      _ ≤ ((k + 1 : ℕ) : ℝ) * (Real.sqrt ((p ^ j : ℕ) : ℝ) * Real.sqrt ((p ^ k : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right h2le (by positivity)
      _ = Real.sqrt ((p ^ j : ℕ) : ℝ) * Real.sqrt ((p ^ k : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by ring
  · -- Reduction by `p^j`: `r < K := k - j`, factor out `p^j` and invoke the primitive bound!
    let K : ℕ := k - j
    have hrK : r < K := Nat.lt_of_not_ge hsub
    have hK1 : 1 ≤ K := by omega
    let _ : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
    have hm_dvd : p ^ j ∣ m.val := by
      have h1 : d ∣ m.val := (Nat.gcd_dvd_left (Nat.gcd m.val n.val) (p ^ k)).trans (Nat.gcd_dvd_left m.val n.val)
      rwa [hdj] at h1
    have hn_dvd : p ^ j ∣ n.val := by
      have h1 : d ∣ n.val := (Nat.gcd_dvd_left (Nat.gcd m.val n.val) (p ^ k)).trans (Nat.gcd_dvd_right m.val n.val)
      rwa [hdj] at h1
    let m' : ZMod (p ^ K) := ((m.val / p ^ j : ℕ) : ZMod (p ^ K))
    let n' : ZMod (p ^ K) := ((n.val / p ^ j : ℕ) : ZMod (p ^ K))
    let F_K := ZMod.castHom (Nat.pow_dvd_pow p (by omega : K ≤ k)) (ZMod (p ^ K))
    let g' : ZMod (p ^ K) := F_K g
    have hm'_val : m'.val = m.val / p ^ j := by
      apply ZMod.val_natCast_of_lt
      apply (Nat.div_lt_iff_lt_mul (pow_pos hp.pos j)).mpr
      rw [← pow_add, show K + j = k by omega]; exact ZMod.val_lt m
    have hn'_val : n'.val = n.val / p ^ j := by
      apply ZMod.val_natCast_of_lt
      apply (Nat.div_lt_iff_lt_mul (pow_pos hp.pos j)).mpr
      rw [← pow_add, show K + j = k by omega]; exact ZMod.val_lt n
    have hprim' : ¬ (p ∣ m'.val ∧ p ∣ n'.val) := by
      rintro ⟨hpm, hpn⟩
      rw [hm'_val] at hpm; rw [hn'_val] at hpn
      have h1 : p ^ (j + 1) ∣ m.val := by
        rw [pow_succ, ← Nat.mul_div_cancel' hm_dvd]; exact Nat.mul_dvd_mul_left _ hpm
      have h2 : p ^ (j + 1) ∣ n.val := by
        rw [pow_succ, ← Nat.mul_div_cancel' hn_dvd]; exact Nat.mul_dvd_mul_left _ hpn
      have h3 : p ^ (j + 1) ∣ d := Nat.dvd_gcd (Nat.dvd_gcd h1 h2) (Nat.pow_dvd_pow p (by omega))
      rw [hdj] at h3
      have hle := Nat.le_of_dvd (pow_pos hp.pos j) h3
      have hlt := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self j)
      exact Nat.not_lt.mpr hle hlt
    -- Show `restrictedKloosterman p k r g m n = p^j * restrictedKloosterman p K r g' m' n'`.
    have hfactor : restrictedKloosterman p k r hr.le g m n =
        ((p ^ j : ℕ) : ℂ) * restrictedKloosterman p K r hrK.le g' m' n' := by
      unfold restrictedKloosterman
      let F_r_k := ZMod.castHom (Nat.pow_dvd_pow p hr.le) (ZMod (p ^ r))
      let F_r_K := ZMod.castHom (Nat.pow_dvd_pow p hrK.le) (ZMod (p ^ r))
      let π : (ZMod (p ^ k))ˣ → (ZMod (p ^ K))ˣ := Units.map F_K.toMonoidHom
      let Sk := (Finset.univ : Finset ((ZMod (p ^ k))ˣ)).filter (fun u : (ZMod (p ^ k))ˣ =>
          F_r_k (u : ZMod (p ^ k)) * (F_r_k (u : ZMod (p ^ k)) + F_r_k g) = 1)
      let SK := (Finset.univ : Finset ((ZMod (p ^ K))ˣ)).filter (fun v : (ZMod (p ^ K))ˣ =>
          F_r_K (v : ZMod (p ^ K)) * (F_r_K (v : ZMod (p ^ K)) + F_r_K g') = 1)
      have hF_comp : ∀ x : ZMod (p ^ k), F_r_k x = F_r_K (F_K x) := fun x =>
        (castHom_comp_apply (Nat.pow_dvd_pow p hrK.le) (Nat.pow_dvd_pow p (by omega : K ≤ k)) x).symm
      have hmaps : ∀ u ∈ Sk, π u ∈ SK := by
        intro u hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 := (Finset.mem_filter.mp hu).2
        simpa [π, g', hF_comp] using h1
      have hphase : ∀ u : (ZMod (p ^ k))ˣ,
          ZMod.stdAddChar (m * (↑u⁻¹ : ZMod (p ^ k)) + n * (u : ZMod (p ^ k))) =
          ZMod.stdAddChar (m' * (↑(π u)⁻¹ : ZMod (p ^ K)) + n' * ((π u : (ZMod (p ^ K))ˣ) : ZMod (p ^ K))) := by
        intro u
        have hm_eq : m = ((p ^ j : ℕ) : ZMod (p ^ k)) * ((m.val / p ^ j : ℕ) : ZMod (p ^ k)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val m, ← Nat.mul_div_cancel' hm_dvd]
          push_cast; rfl
        have hn_eq : n = ((p ^ j : ℕ) : ZMod (p ^ k)) * ((n.val / p ^ j : ℕ) : ZMod (p ^ k)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val n, ← Nat.mul_div_cancel' hn_dvd]
          push_cast; rfl
        let t : ℤ := (((m.val / p ^ j) * (↑u⁻¹ : ZMod (p ^ k)).val + (n.val / p ^ j) * (u : ZMod (p ^ k)).val : ℕ) : ℤ)
        have hLHS : m * (↑u⁻¹ : ZMod (p ^ k)) + n * (u : ZMod (p ^ k)) =
            ((((p ^ j : ℕ) : ℤ) * t : ℤ) : ZMod (p ^ k)) := by
          rw [hm_eq, hn_eq]
          conv_lhs => rw [← ZMod.natCast_zmod_val (↑u⁻¹ : ZMod (p ^ k)),
            ← ZMod.natCast_zmod_val (u : ZMod (p ^ k))]
          dsimp only [t]
          rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
          ring
        have hRHS : m' * (↑(π u)⁻¹ : ZMod (p ^ K)) + n' * ((π u : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) =
            (t : ZMod (p ^ K)) := by
          have h1 : ((π u : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) = ((u : ZMod (p ^ k)).val : ZMod (p ^ K)) := by
            change F_K (u : ZMod (p ^ k)) = _
            conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ k)), map_natCast]
          have h2 : (↑(π u)⁻¹ : ZMod (p ^ K)) = ((↑u⁻¹ : ZMod (p ^ k)).val : ZMod (p ^ K)) := by
            change F_K (↑u⁻¹ : ZMod (p ^ k)) = _
            conv_lhs => rw [← ZMod.natCast_zmod_val (↑u⁻¹ : ZMod (p ^ k)), map_natCast]
          rw [h1, h2]; dsimp only [m', n', t]
          rw [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
        rw [hLHS, hRHS, stdAddChar_intCast_eq_phase, stdAddChar_intCast_eq_phase]
        congr 1
        have hpj_ne : ((p ^ j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero j hp.ne_zero)
        have hkj : p ^ k = p ^ j * p ^ K := by rw [← pow_add]; congr 1; omega
        rw [hkj, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        field_simp [hpj_ne]
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hconst : ∑ u ∈ Sk.filter (fun u => π u = v),
          ZMod.stdAddChar (m * (↑u⁻¹ : ZMod (p ^ k)) + n * (u : ZMod (p ^ k))) =
          ((Sk.filter (fun u => π u = v)).card : ℂ) *
            ZMod.stdAddChar (m' * (↑v⁻¹ : ZMod (p ^ K)) + n' * (v : ZMod (p ^ K))) := by
        have hcon : ∀ u ∈ Sk.filter (fun u => π u = v),
            ZMod.stdAddChar (m * (↑u⁻¹ : ZMod (p ^ k)) + n * (u : ZMod (p ^ k))) =
            ZMod.stdAddChar (m' * (↑v⁻¹ : ZMod (p ^ K)) + n' * (v : ZMod (p ^ K))) := by
          intro u hu; rw [hphase u, (Finset.mem_filter.mp hu).2]
        rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      congr 1
      -- Show the fiber `Sk.filter (fun u => π u = v)` has exact cardinality `p^j`!
      have hfib_card : (Sk.filter (fun u => π u = v)).card = p ^ j := by
        have hfib_eq : (Sk.filter (fun u => π u = v)).image (fun u : (ZMod (p ^ k))ˣ => (u : ZMod (p ^ k))) =
            (Finset.univ : Finset (ZMod (p ^ k))).filter (fun x => F_K x = (v : ZMod (p ^ K))) := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨u, ⟨_, rfl⟩, rfl⟩; rfl
          · intro hx
            have hxu : IsUnit x :=
              (isUnit_zmod_primePow_castHom_iff hK1 (by omega : K ≤ k) x).mp (hx.symm ▸ v.isUnit)
            rcases hxu with ⟨u, rfl⟩
            refine ⟨u, ⟨?_, Units.ext hx⟩, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hv_prop := (Finset.mem_filter.mp hv).2
            dsimp only [g'] at hv_prop
            rw [hF_comp (u : ZMod (p ^ k)), hF_comp g, hx]
            exact hv_prop
        rw [← Finset.card_image_of_injective _ Units.val_injective, hfib_eq,
          card_zmod_castHom_fiber (Nat.pow_dvd_pow p (by omega : K ≤ k)),
          Nat.pow_div (by omega : K ≤ k) hp.pos]
        congr 1; omega
      rw [hfib_card]
    rw [hfactor, norm_mul, Complex.norm_natCast]
    have hbd := norm_restrictedKloosterman_primitive_le hK1 hrK g' m' n' hprim'
    have hsqrt_j : ((p ^ j : ℕ) : ℝ) * Real.sqrt ((p ^ K : ℕ) : ℝ) =
        Real.sqrt ((p ^ j : ℕ) : ℝ) * Real.sqrt ((p ^ k : ℕ) : ℝ) := by
      have hk_eq : p ^ k = p ^ j * p ^ K := by rw [← pow_add]; congr 1; omega
      rw [hk_eq, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc,
        Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have hKle : ((K + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show K + 1 ≤ k + 1 by omega)
    calc
      ((p ^ j : ℕ) : ℝ) * ‖restrictedKloosterman p K r hrK.le g' m' n'‖
          ≤ ((p ^ j : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ K : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg _)
      _ = (((p ^ j : ℕ) : ℝ) * Real.sqrt ((p ^ K : ℕ) : ℝ)) * ((K + 1 : ℕ) : ℝ) := by ring
      _ = Real.sqrt ((p ^ j : ℕ) : ℝ) * Real.sqrt ((p ^ k : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) := by
        rw [hsqrt_j]
      _ ≤ Real.sqrt ((p ^ j : ℕ) : ℝ) * Real.sqrt ((p ^ k : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hKle (by positivity)

/-! ## Section 4: Unified Case A + Case B Reduction and Complete Closure of DI Lemma 2.6 & Prop. 3 -/

/-- Every prime power dividing `P.modulusC` divides either `P.modulusOne` or `P.modulusTwo`. -/
private lemma primePow_dvd_modulusOne_or_modulusTwo (P : CuspParameters) {p k : ℕ}
    [Fact p.Prime] (hd : p ^ k ∣ P.modulusC) :
    p ^ k ∣ P.modulusOne ∨ p ^ k ∣ P.modulusTwo := by
  have hp : p.Prime := Fact.out
  have hC_pos : P.modulusC ≠ 0 := P.modulusC_pos.ne'
  have hq_eq : P.q = P.w * P.qOverW := (Nat.mul_div_cancel' P.hwq).symm
  have hC_mul : P.modulusC * P.gcdWQ = P.γ * (P.w * P.qOverW) := by
    rw [← hq_eq]
    exact Nat.div_mul_cancel ((Nat.gcd_dvd_left P.w P.qOverW).trans (P.hwq.trans (dvd_mul_left P.q P.γ)))
  have hleC : k ≤ P.modulusC.factorization p := (hp.pow_dvd_iff_le_factorization hC_pos).mp hd
  have hfac_C : P.modulusC.factorization p + P.gcdWQ.factorization p =
      P.γ.factorization p + (P.w.factorization p + P.qOverW.factorization p) := by
    have h1 := congrArg (fun n => n.factorization p) hC_mul
    rw [Nat.factorization_mul hC_pos P.gcdWQ_pos.ne',
      Nat.factorization_mul P.hγ.ne' (mul_ne_zero P.hw.ne' P.qOverW_pos.ne'),
      Nat.factorization_mul P.hw.ne' P.qOverW_pos.ne'] at h1
    simpa using h1
  have hfac_g : P.gcdWQ.factorization p = min (P.w.factorization p) (P.qOverW.factorization p) := by
    dsimp [CuspParameters.gcdWQ]
    rw [Nat.factorization_gcd P.hw.ne' P.qOverW_pos.ne']
    rfl
  by_cases hwq : P.w.factorization p ≤ P.qOverW.factorization p
  · left
    rw [hp.pow_dvd_iff_le_factorization P.modulusOne_pos.ne']
    have h1 : P.modulusOne.factorization p = P.γ.factorization p + P.qOverW.factorization p := by
      dsimp [CuspParameters.modulusOne]
      rw [Nat.factorization_mul P.hγ.ne' P.qOverW_pos.ne']; rfl
    rw [hfac_g, min_eq_left hwq] at hfac_C
    omega
  · right
    have hqw : P.qOverW.factorization p < P.w.factorization p := Nat.lt_of_not_ge hwq
    have hpw : p ∣ P.w := (hp.dvd_iff_one_le_factorization P.hw.ne').mpr (by omega)
    have hpndvd_cg : ¬ p ∣ P.cuspGcd := fun h =>
      hp.not_dvd_one (P.cuspGcd_coprime_w.gcd_eq_one ▸ Nat.dvd_gcd h hpw)
    have hcg0 : P.cuspGcd.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hpndvd_cg
    have hγ_eq : P.γ.factorization p = P.reducedGamma.factorization p := by
      have h1 := congrArg (fun n => n.factorization p) P.gamma_eq_cuspGcd_mul_reducedGamma
      rw [Nat.factorization_mul P.cuspGcd_pos.ne' P.reducedGamma_pos.ne'] at h1
      simp only [Finsupp.add_apply, hcg0, zero_add] at h1
      exact h1
    rw [hp.pow_dvd_iff_le_factorization P.modulusTwo_pos.ne']
    have h2 : P.modulusTwo.factorization p = P.reducedGamma.factorization p + P.w.factorization p := by
      rw [P.modulusTwo_eq_reducedGamma_mul_w, Nat.factorization_mul P.reducedGamma_pos.ne' P.hw.ne']; rfl
    rw [hfac_g, min_eq_right hqw.le] at hfac_C
    omega

/-- **Case A reduction** (`p^k ∣ P.modulusOne`, `¬ p^k ∣ P.gcdWQ`):
    `localCuspSum P (p^k) m n` equals `restrictedKloosterman p k r g m n` for `r < k`! -/
private theorem localCuspSum_eq_restrictedKloosterman_caseA
    (P : CuspParameters) {p k : ℕ} [Fact p.Prime] [NeZero (p ^ k)]
    (hk : 1 ≤ k) (hOne : p ^ k ∣ P.modulusOne) (hng : ¬ p ^ k ∣ P.gcdWQ) (m n : ZMod (p ^ k)) :
    ∃ (r : ℕ) (hr : r < k) (g : ZMod (p ^ k)),
      let _ : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
      localCuspSum P (p ^ k) m n = restrictedKloosterman p k r hr.le g m n := by
  have hp : p.Prime := Fact.out
  by_cases hpw : ¬ p ∣ P.w
  · -- Subcase A0: `p ∤ w` ⇒ ordinary Kloosterman sum (`r = 0`)!
    have hcop : P.w.Coprime (p ^ k) := (hp.coprime_iff_not_dvd.mpr hpw).symm.pow_right k
    refine ⟨0, by omega, 0, ?_⟩
    dsimp only
    rw [localCuspSum_eq_kloostermanSum_of_coprime_w P hOne hcop,
      restrictedKloosterman_zero_eq_kloostermanSum]
  · -- `p ∣ w`: hence `p ∤ u` and `p ∤ cuspGcd`!
    push Not at hpw
    have hp_ndvd_cg : ¬ p ∣ P.cuspGcd := fun h =>
      hp.not_dvd_one (P.cuspGcd_coprime_w.gcd_eq_one ▸ Nat.dvd_gcd h hpw)
    have hcg_cop : P.cuspGcd.Coprime (p ^ k) :=
      (hp.coprime_iff_not_dvd.mpr hp_ndvd_cg).symm.pow_right k
    have hpu_cop : IsCoprime P.u ((p ^ k : ℕ) : ℤ) := by
      have hpw_int : (p : ℤ) ∣ (P.w : ℤ) := Int.natCast_dvd_natCast.mpr hpw
      have h1 : IsCoprime P.u (p : ℤ) := IsCoprime.of_isCoprime_of_dvd_right P.huw hpw_int
      simpa [Nat.cast_pow] using h1.pow_right (n := k)
    have hU_cop : IsCoprime P.reducedU ((p ^ k : ℕ) : ℤ) :=
      IsCoprime.of_isCoprime_of_dvd_left hpu_cop ⟨(P.cuspGcd : ℤ), by rw [mul_comm]; exact P.reducedU_factorization⟩
    have hU_unit : IsUnit (P.reducedU : ZMod (p ^ k)) :=
      (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr hU_cop.symm
    have hcg_unit : IsUnit (P.cuspGcd : ZMod (p ^ k)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcg_cop
    -- Write `gcd P.gcdWQ (p^k) = p^r` with `r < k`!
    obtain ⟨r, hrk, hgcd_r⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right P.gcdWQ (p ^ k))
    have hr_lt : r < k := by
      by_contra hge
      have hreq : r = k := by omega
      apply hng
      rw [← hreq, ← hgcd_r]
      exact Nat.gcd_dvd_left P.gcdWQ (p ^ k)
    let _ : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    let g : ZMod (p ^ k) := (P.reducedGamma : ZMod (p ^ k)) * (P.reducedU : ZMod (p ^ k))⁻¹
    refine ⟨r, hr_lt, g, ?_⟩
    dsimp only
    rw [localCuspSum_eq_restrictedKloosterman_of_dvd_modulusOne P hOne]
    unfold restrictedKloosterman
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let F := ZMod.castHom (Nat.pow_dvd_pow p hr_lt.le) (ZMod (p ^ r))
    have hU_g : (P.reducedU : ZMod (p ^ k)) * g = (P.reducedGamma : ZMod (p ^ k)) := by
      dsimp only [g]
      calc
        (P.reducedU : ZMod (p ^ k)) * ((P.reducedGamma : ZMod (p ^ k)) * (P.reducedU : ZMod (p ^ k))⁻¹)
            = (P.reducedGamma : ZMod (p ^ k)) * ((P.reducedU : ZMod (p ^ k)) * (P.reducedU : ZMod (p ^ k))⁻¹) := by ring
        _ = (P.reducedGamma : ZMod (p ^ k)) := by rw [ZMod.mul_inv_of_unit _ hU_unit, mul_one]
    have hlin : (P.γ : ZMod (p ^ k)) + (P.u : ZMod (p ^ k)) * (u : ZMod (p ^ k)) =
        (P.cuspGcd : ZMod (p ^ k)) * ((P.reducedU : ZMod (p ^ k)) * ((u : ZMod (p ^ k)) + g)) := by
      have h := congrArg (fun z : ℤ => (z : ZMod (p ^ k))) (P.reducedCuspLinear_factorization (u : ZMod (p ^ k)).val)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, CuspParameters.reducedCuspLinear,
        ZMod.natCast_zmod_val] at h
      rw [h, ← hU_g]; ring
    have huc : (P.u : ZMod (p ^ k)) = (P.cuspGcd : ZMod (p ^ k)) * (P.reducedU : ZMod (p ^ k)) := by
      simpa only [Int.cast_mul, Int.cast_natCast] using
        congrArg (fun z : ℤ => (z : ZMod (p ^ k))) P.reducedU_factorization
    -- Show Condition (3) ↔ `F u * (F u + F g) = 1`!
    have hcond3 : Int.ModEq (Nat.gcd P.gcdWQ (p ^ k) : ℤ)
        (((u : ZMod (p ^ k)).val : ℤ) * ((P.γ : ℤ) + P.u * ((u : ZMod (p ^ k)).val : ℤ))) P.u ↔
        F (u : ZMod (p ^ k)) * (F (u : ZMod (p ^ k)) + F g) = 1 := by
      rw [hgcd_r, ← ZMod.intCast_eq_intCast_iff]
      have hcast_eq : ∀ z : ZMod (p ^ k), F z = ((z.val : ℕ) : ZMod (p ^ r)) := fun z => by
        conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
      have h1 : ((((u : ZMod (p ^ k)).val : ℤ) * ((P.γ : ℤ) + P.u * ((u : ZMod (p ^ k)).val : ℤ)) : ℤ) : ZMod (p ^ r)) =
          F ((u : ZMod (p ^ k)) * ((P.γ : ZMod (p ^ k)) + (P.u : ZMod (p ^ k)) * (u : ZMod (p ^ k)))) := by
        simp only [map_mul, map_add, map_natCast, map_intCast, Int.cast_mul, Int.cast_add,
          Int.cast_natCast]
        rw [hcast_eq (u : ZMod (p ^ k))]
      have h2 : (P.u : ZMod (p ^ r)) = F (P.u : ZMod (p ^ k)) := by simp [F]
      rw [h1, h2, hlin, huc]
      simp only [map_mul, map_add]
      have hunit_F : IsUnit (F (P.cuspGcd : ZMod (p ^ k)) * F (P.reducedU : ZMod (p ^ k))) :=
        (hcg_unit.map F).mul (hU_unit.map F)
      calc
        F (u : ZMod (p ^ k)) * (F (P.cuspGcd : ZMod (p ^ k)) *
            (F (P.reducedU : ZMod (p ^ k)) * (F (u : ZMod (p ^ k)) + F g))) =
          F (P.cuspGcd : ZMod (p ^ k)) * F (P.reducedU : ZMod (p ^ k))
            ↔ (F (u : ZMod (p ^ k)) * (F (u : ZMod (p ^ k)) + F g)) *
              (F (P.cuspGcd : ZMod (p ^ k)) * F (P.reducedU : ZMod (p ^ k))) =
              1 * (F (P.cuspGcd : ZMod (p ^ k)) * F (P.reducedU : ZMod (p ^ k))) := by
              rw [one_mul]; constructor <;> intro h <;> linear_combination h
        _ ↔ _ := hunit_F.mul_left_inj
    -- Show Condition (1) always holds, and Condition (2) follows from Condition (3)!
    unfold CuspParameters.localDeltaAdmissible
    rw [Nat.gcd_eq_right hOne, hcond3]
    constructor
    · rintro ⟨_, _, h3⟩; exact h3
    · intro h3
      refine ⟨ZMod.val_coe_unit_coprime u, ?_, h3⟩
      -- Prove `IsCoprime (P.γ + P.u * u.val) (gcd P.w (p^k))`:
      -- Since `gcd P.w (p^k)` divides `p^k`, it suffices that `(P.γ + P.u * u.val : ZMod (p^k))` is a unit!
      have hwg : Nat.gcd P.w (p ^ k) ∣ p ^ k := Nat.gcd_dvd_right _ _
      have hu_add_g : IsUnit ((u : ZMod (p ^ k)) + g) := by
        by_cases hr0 : r = 0
        · -- `r = 0` means `p ∤ gcdWQ`; since `p ∣ w`, `p ∤ qOverW`, so `p^k ∣ γ`, so `p ∣ g`!
          have hp_ndvd_q : ¬ p ∣ P.qOverW := fun h => by
            have hpg : p ∣ P.gcdWQ := Nat.dvd_gcd hpw h
            have hpd : p ∣ Nat.gcd P.gcdWQ (p ^ k) := Nat.dvd_gcd hpg (dvd_pow_self p (by omega))
            rw [hgcd_r, hr0, pow_zero] at hpd
            exact hp.not_dvd_one hpd
          have hpk_γ : p ^ k ∣ P.γ :=
            ((hp.coprime_iff_not_dvd.mpr hp_ndvd_q).symm.pow_right k).symm.dvd_of_dvd_mul_right hOne
          have hpk_rg : p ^ k ∣ P.reducedGamma :=
            hcg_cop.symm.dvd_of_dvd_mul_left (P.gamma_eq_cuspGcd_mul_reducedGamma ▸ hpk_γ)
          have hg0 : g = 0 := by
            dsimp only [g]
            rw [(ZMod.natCast_eq_zero_iff _ _).mpr hpk_rg, zero_mul]
          rw [hg0, add_zero]; exact u.isUnit
        · -- `r >= 1`: `F u * (F u + F g) = 1` implies `F (u + g)` is a unit mod `p^r`, hence `u + g` is a unit mod `p^k`!
          have hr1 : 1 ≤ r := by omega
          have hF_u : IsUnit (F ((u : ZMod (p ^ k)) + g)) := by
            rw [map_add]
            exact ⟨⟨F (u : ZMod (p ^ k)) + F g, F (u : ZMod (p ^ k)), by rwa [mul_comm], h3⟩, rfl⟩
          exact (isUnit_zmod_primePow_castHom_iff hr1 hr_lt.le ((u : ZMod (p ^ k)) + g)).mp hF_u
      have htot_unit : IsUnit ((P.γ : ZMod (p ^ k)) + (P.u : ZMod (p ^ k)) * (u : ZMod (p ^ k))) := by
        rw [hlin]; exact hcg_unit.mul (hU_unit.mul hu_add_g)
      have hcop_pk : IsCoprime ((P.γ : ℤ) + P.u * ((u : ZMod (p ^ k)).val : ℤ)) ((p ^ k : ℕ) : ℤ) := by
        rw [isCoprime_comm, ← ZMod.isUnit_intCast_iff_isCoprime]
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using htot_unit
      exact IsCoprime.of_isCoprime_of_dvd_right hcop_pk (Int.natCast_dvd_natCast.mpr hwg)

/-- **Case B reduction** (`p^k ∣ P.modulusTwo`, `¬ p^k ∣ P.modulusOne`):
    `localCuspSum P (p^k) m n = stdAddChar ((m - n) * g) * restrictedKloosterman p k r (-g) m n`
    for `r < k`! -/
private theorem localCuspSum_eq_restrictedKloosterman_caseB
    (P : CuspParameters) {p k : ℕ} [Fact p.Prime] [NeZero (p ^ k)]
    (_hk : 1 ≤ k) (hTwo : p ^ k ∣ P.modulusTwo) (hnOne : ¬ p ^ k ∣ P.modulusOne) (m n : ZMod (p ^ k)) :
    ∃ (r : ℕ) (hr : r < k) (g : ZMod (p ^ k)),
      let _ : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
      localCuspSum P (p ^ k) m n =
        ZMod.stdAddChar ((m - n) * g) * restrictedKloosterman p k r hr.le (-g) m n := by
  have hp : p.Prime := Fact.out
  -- Deduce `v_p(w) > v_p(qOverW) = v_p(gcdWQ)`, so `p ∣ w`, `p ∤ cuspGcd`, `v_p(γ') = v_p(γ)`,
  -- and `v_p(modulusOne) = v_p(γ') + v_p(gcdWQ) < k`.
  have hv_Two : k ≤ P.modulusTwo.factorization p := (hp.pow_dvd_iff_le_factorization P.modulusTwo_pos.ne').mp hTwo
  have hv_One : P.modulusOne.factorization p < k := by
    by_contra hge
    exact hnOne ((hp.pow_dvd_iff_le_factorization P.modulusOne_pos.ne').mpr (Nat.le_of_not_lt hge))
  have hfac_One : P.modulusOne.factorization p = P.γ.factorization p + P.qOverW.factorization p := by
    dsimp [CuspParameters.modulusOne]
    rw [Nat.factorization_mul P.hγ.ne' P.qOverW_pos.ne']; rfl
  have hfac_Two : P.modulusTwo.factorization p = P.reducedGamma.factorization p + P.w.factorization p := by
    rw [P.modulusTwo_eq_reducedGamma_mul_w, Nat.factorization_mul P.reducedGamma_pos.ne' P.hw.ne']; rfl
  have hfac_γ : P.γ.factorization p = P.cuspGcd.factorization p + P.reducedGamma.factorization p := by
    have h1 := congrArg (fun n => n.factorization p) P.gamma_eq_cuspGcd_mul_reducedGamma
    rw [Nat.factorization_mul P.cuspGcd_pos.ne' P.reducedGamma_pos.ne'] at h1; simpa using h1
  have hqw_lt : P.qOverW.factorization p < P.w.factorization p := by omega
  have hpw : p ∣ P.w := (hp.dvd_iff_one_le_factorization P.hw.ne').mpr (by omega)
  have hp_ndvd_cg : ¬ p ∣ P.cuspGcd := fun h =>
    hp.not_dvd_one (P.cuspGcd_coprime_w.gcd_eq_one ▸ Nat.dvd_gcd h hpw)
  have hcg0 : P.cuspGcd.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_ndvd_cg
  have hcg_cop : P.cuspGcd.Coprime (p ^ k) :=
    (hp.coprime_iff_not_dvd.mpr hp_ndvd_cg).symm.pow_right k
  have hcg_unit : IsUnit (P.cuspGcd : ZMod (p ^ k)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcg_cop
  have hU_unit : IsUnit (P.reducedU : ZMod (p ^ k)) := by
    simpa [map_intCast] using P.reducedU_isUnit_modulusTwo.map (ZMod.castHom hTwo (ZMod (p ^ k)))
  let v_γ : ℕ := P.reducedGamma.factorization p
  let r : ℕ := P.qOverW.factorization p
  let v_1 : ℕ := P.modulusOne.factorization p
  have hv1_eq : v_1 = v_γ + r := by omega
  have hr_lt : r < k := by omega
  have hgcd_One : Nat.gcd P.modulusOne (p ^ k) = p ^ v_1 := by
    obtain ⟨a, hak, ha⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right P.modulusOne (p ^ k))
    have ha_eq : a = v_1 := by
      have h1 := congrArg (fun n => n.factorization p) ha
      rw [Nat.factorization_gcd P.modulusOne_pos.ne' (pow_ne_zero k hp.ne_zero),
        Nat.factorization_pow, Finsupp.inf_apply, Finsupp.smul_apply,
        Nat.Prime.factorization_self hp, smul_eq_mul, mul_one] at h1
      have h2 : (p ^ a).factorization p = a := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self hp,
          smul_eq_mul, mul_one]
      rw [h2] at h1
      exact (min_eq_left hv_One.le ▸ h1).symm
    rw [ha, ha_eq]
  have hgcd_g : Nat.gcd P.gcdWQ (p ^ k) = p ^ r := by
    have hvg : P.gcdWQ.factorization p = r := by
      dsimp [CuspParameters.gcdWQ]
      rw [Nat.factorization_gcd P.hw.ne' P.qOverW_pos.ne']
      exact min_eq_right hqw_lt.le
    obtain ⟨a, hak, ha⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right P.gcdWQ (p ^ k))
    have ha_eq : a = r := by
      have h1 := congrArg (fun n => n.factorization p) ha
      rw [Nat.factorization_gcd P.gcdWQ_pos.ne' (pow_ne_zero k hp.ne_zero),
        Nat.factorization_pow, Finsupp.inf_apply, Finsupp.smul_apply,
        Nat.Prime.factorization_self hp, smul_eq_mul, mul_one, hvg] at h1
      have h2 : (p ^ a).factorization p = a := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self hp,
          smul_eq_mul, mul_one]
      rw [h2] at h1
      exact (min_eq_left hr_lt.le ▸ h1).symm
    rw [ha, ha_eq]
  let _ : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let _ : NeZero (p ^ v_1) := ⟨pow_ne_zero v_1 hp.ne_zero⟩
  let g : ZMod (p ^ k) := (P.reducedGamma : ZMod (p ^ k)) * (P.reducedU : ZMod (p ^ k))⁻¹
  refine ⟨r, hr_lt, g, ?_⟩
  let F_r := ZMod.castHom (Nat.pow_dvd_pow p hr_lt.le) (ZMod (p ^ r))
  let F_1 := ZMod.castHom (Nat.pow_dvd_pow p hv_One.le) (ZMod (p ^ v_1))
  have hU_g : (P.reducedU : ZMod (p ^ k)) * g = (P.reducedGamma : ZMod (p ^ k)) := by
    dsimp only [g]
    calc
      (P.reducedU : ZMod (p ^ k)) * ((P.reducedGamma : ZMod (p ^ k)) * (P.reducedU : ZMod (p ^ k))⁻¹)
          = (P.reducedGamma : ZMod (p ^ k)) * ((P.reducedU : ZMod (p ^ k)) * (P.reducedU : ZMod (p ^ k))⁻¹) := by ring
      _ = (P.reducedGamma : ZMod (p ^ k)) := by rw [ZMod.mul_inv_of_unit _ hU_unit, mul_one]
  -- Exact equivalence of all 5 local cusp conditions with `(x - g)*(δ + g) = 1` AND `F_r(δ+g)*(F_r(δ+g) - F_r g) = 1`!
  have hcond_iff : ∀ δ x : ZMod (p ^ k),
      (P.localDeltaAdmissible (p ^ k) δ.val ∧ P.localAlphaSpec (p ^ k) δ.val x.val) ↔
        (x - g) * (δ + g) = 1 ∧ F_r (δ + g) * (F_r (δ + g) + F_r (-g)) = 1 := by
    intro δ x
    have hdet : Int.ModEq ((p ^ k : ℕ) : ℤ)
        ((P.reducedU * x.val - P.reducedGamma) * P.reducedCuspLinear δ.val) (P.reducedU ^ 2) ↔
        (x - g) * (δ + g) = 1 := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_natCast,
        CuspParameters.reducedCuspLinear, ZMod.natCast_zmod_val]
      have hprod : ((P.reducedU : ZMod (p ^ k)) * x - (P.reducedGamma : ZMod (p ^ k))) *
          ((P.reducedGamma : ZMod (p ^ k)) + (P.reducedU : ZMod (p ^ k)) * δ) =
          ((x - g) * (δ + g)) * (P.reducedU : ZMod (p ^ k)) ^ 2 := by
        rw [← hU_g]; ring
      rw [hprod]
      calc
        ((x - g) * (δ + g)) * (P.reducedU : ZMod (p ^ k)) ^ 2 = (P.reducedU : ZMod (p ^ k)) ^ 2
            ↔ ((x - g) * (δ + g)) * (P.reducedU : ZMod (p ^ k)) ^ 2 =
              1 * (P.reducedU : ZMod (p ^ k)) ^ 2 := by rw [one_mul]
        _ ↔ _ := (hU_unit.pow 2).mul_left_inj
    have hlin : (P.γ : ZMod (p ^ k)) + (P.u : ZMod (p ^ k)) * δ =
        (P.cuspGcd : ZMod (p ^ k)) * ((P.reducedU : ZMod (p ^ k)) * (δ + g)) := by
      have h := congrArg (fun z : ℤ => (z : ZMod (p ^ k))) (P.reducedCuspLinear_factorization δ.val)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, CuspParameters.reducedCuspLinear,
        ZMod.natCast_zmod_val] at h
      rw [h, ← hU_g]; ring
    have huc : (P.u : ZMod (p ^ k)) = (P.cuspGcd : ZMod (p ^ k)) * (P.reducedU : ZMod (p ^ k)) := by
      simpa only [Int.cast_mul, Int.cast_natCast] using
        congrArg (fun z : ℤ => (z : ZMod (p ^ k))) P.reducedU_factorization
    have hrel3 : Int.ModEq ((p ^ r : ℕ) : ℤ) ((δ.val : ℤ) * ((P.γ : ℤ) + P.u * (δ.val : ℤ))) P.u ↔
        F_r (δ + g) * (F_r (δ + g) + F_r (-g)) = 1 := by
      rw [← ZMod.intCast_eq_intCast_iff]
      have hcast_eq : ∀ z : ZMod (p ^ k), F_r z = ((z.val : ℕ) : ZMod (p ^ r)) := fun z => by
        conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
      have h1 : (((δ.val : ℤ) * ((P.γ : ℤ) + P.u * (δ.val : ℤ)) : ℤ) : ZMod (p ^ r)) =
          F_r (δ * ((P.γ : ZMod (p ^ k)) + (P.u : ZMod (p ^ k)) * δ)) := by
        simp only [map_mul, map_add, map_natCast, map_intCast, Int.cast_mul, Int.cast_add,
          Int.cast_natCast]
        rw [hcast_eq δ]
      have h2 : (P.u : ZMod (p ^ r)) = F_r (P.u : ZMod (p ^ k)) := by simp [F_r]
      rw [h1, h2, hlin, huc]
      simp only [map_mul, map_add, map_neg]
      have hunit_F : IsUnit (F_r (P.cuspGcd : ZMod (p ^ k)) * F_r (P.reducedU : ZMod (p ^ k))) :=
        (hcg_unit.map F_r).mul (hU_unit.map F_r)
      have hsimp : (F_r δ + F_r g) * (F_r δ + F_r g + -F_r g) = F_r δ * (F_r δ + F_r g) := by
        ring
      rw [hsimp]
      calc
        F_r δ * (F_r (P.cuspGcd : ZMod (p ^ k)) *
            (F_r (P.reducedU : ZMod (p ^ k)) * (F_r δ + F_r g))) =
          F_r (P.cuspGcd : ZMod (p ^ k)) * F_r (P.reducedU : ZMod (p ^ k))
            ↔ (F_r δ * (F_r δ + F_r g)) *
              (F_r (P.cuspGcd : ZMod (p ^ k)) * F_r (P.reducedU : ZMod (p ^ k))) =
              1 * (F_r (P.cuspGcd : ZMod (p ^ k)) * F_r (P.reducedU : ZMod (p ^ k))) := by
              rw [one_mul]; constructor <;> intro h <;> linear_combination h
        _ ↔ _ := hunit_F.mul_left_inj
    unfold CuspParameters.localDeltaAdmissible CuspParameters.localAlphaSpec
    rw [hgcd_One, hgcd_g, Nat.gcd_eq_right hTwo, hdet, hrel3]
    constructor
    · rintro ⟨⟨_, _, h3⟩, _, h5⟩; exact ⟨h5, h3⟩
    · rintro ⟨h5, h3⟩
      have ht_unit : IsUnit (δ + g) := ⟨⟨δ + g, x - g, by rwa [mul_comm], h5⟩, rfl⟩
      -- Prove Condition (4): `δ * x ≡ 1 (mod p^{v_1})` via the exact identity
      -- `(t - g)(t⁻¹ + g) - 1 = g * t⁻¹ * (t(t - g) - 1)`!
      have hcond4 : Int.ModEq ((p ^ v_1 : ℕ) : ℤ) ((δ.val : ℤ) * (x.val : ℤ)) 1 := by
        rw [← ZMod.intCast_eq_intCast_iff]
        have hLHS : (((δ.val : ℤ) * (x.val : ℤ) : ℤ) : ZMod (p ^ v_1)) = F_1 (δ * x) := by
          simp only [map_mul, Int.cast_mul, Int.cast_natCast]
          congr 1 <;> rw [← map_natCast F_1, ZMod.natCast_zmod_val]
        rw [hLHS, Int.cast_one]
        rcases ht_unit with ⟨t, ht⟩
        have hδ_eq : δ = (t : ZMod (p ^ k)) - g := by rw [ht]; ring
        have hx_eq : x = (↑t⁻¹ : ZMod (p ^ k)) + g := by
          have h1 : x - g = (↑t⁻¹ : ZMod (p ^ k)) := by
            calc
              x - g = (x - g) * ((t : ZMod (p ^ k)) * (↑t⁻¹ : ZMod (p ^ k))) := by
                rw [t.mul_inv, mul_one]
              _ = ((x - g) * (δ + g)) * (↑t⁻¹ : ZMod (p ^ k)) := by rw [ht]; ring
              _ = (↑t⁻¹ : ZMod (p ^ k)) := by rw [h5, one_mul]
          linear_combination h1
        have hid : δ * x - 1 = g * (↑t⁻¹ : ZMod (p ^ k)) * ((t : ZMod (p ^ k)) * ((t : ZMod (p ^ k)) - g) - 1) := by
          rw [hδ_eq, hx_eq]
          have hti : (t : ZMod (p ^ k)) * (↑t⁻¹ : ZMod (p ^ k)) = 1 := t.mul_inv
          calc
            ((t : ZMod (p ^ k)) - g) * ((↑t⁻¹ : ZMod (p ^ k)) + g) - 1
                = ((t : ZMod (p ^ k)) * (↑t⁻¹ : ZMod (p ^ k)) - 1) +
                  g * ((t : ZMod (p ^ k)) - (↑t⁻¹ : ZMod (p ^ k)) - g) := by ring
            _ = g * ((t : ZMod (p ^ k)) - (↑t⁻¹ : ZMod (p ^ k)) - g) := by rw [hti, sub_self, zero_add]
            _ = g * (↑t⁻¹ : ZMod (p ^ k)) * ((t : ZMod (p ^ k)) * ((t : ZMod (p ^ k)) - g) - 1) +
                g * ((t : ZMod (p ^ k)) - g) * (1 - (t : ZMod (p ^ k)) * (↑t⁻¹ : ZMod (p ^ k))) := by ring
            _ = g * (↑t⁻¹ : ZMod (p ^ k)) * ((t : ZMod (p ^ k)) * ((t : ZMod (p ^ k)) - g) - 1) := by
              rw [hti]; ring
        -- Now show `p^{v_γ} ∣ g` and `p^r ∣ (t * (t - g) - 1)`, hence `p^{v_1} ∣ δ*x - 1`!
        have hg_dvd : p ^ v_γ ∣ (P.reducedGamma : ℕ) := Nat.ordProj_dvd P.reducedGamma p
        have htr_dvd : p ^ r ∣ ((t : ZMod (p ^ k)) * ((t : ZMod (p ^ k)) - g) - 1).val := by
          rw [← ZMod.natCast_eq_zero_iff, ← map_natCast F_r, ZMod.natCast_zmod_val,
            map_sub, map_mul, map_sub, map_one, ht]
          have : F_r (δ + g) * (F_r (δ + g) - F_r g) - 1 =
              F_r (δ + g) * (F_r (δ + g) + F_r (-g)) - 1 := by rw [map_neg]; ring
          rw [this, h3, sub_self]
        rw [← sub_eq_zero, ← map_one F_1, ← map_sub, hid]
        rcases hg_dvd with ⟨qγ, hqγ⟩
        rcases htr_dvd with ⟨qr, hqr⟩
        have hg_fac : g = ((p ^ v_γ : ℕ) : ZMod (p ^ k)) * ((qγ : ZMod (p ^ k)) * (P.reducedU : ZMod (p ^ k))⁻¹) := by
          dsimp only [g]; rw [hqγ, Nat.cast_mul]; ring
        have htr_fac : (t : ZMod (p ^ k)) * ((t : ZMod (p ^ k)) - g) - 1 =
            ((p ^ r : ℕ) : ZMod (p ^ k)) * (qr : ZMod (p ^ k)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val ((t : ZMod (p ^ k)) * _ - 1), hqr, Nat.cast_mul]
        rw [htr_fac, hg_fac]
        simp only [map_mul, map_natCast]
        have hzero : ((p ^ v_γ : ℕ) : ZMod (p ^ v_1)) * ((p ^ r : ℕ) : ZMod (p ^ v_1)) = 0 := by
          rw [← Nat.cast_mul, ← pow_add, ← hv1_eq, ZMod.natCast_self]
        linear_combination hzero * ((qγ : ZMod (p ^ v_1)) * F_1 (P.reducedU : ZMod (p ^ k))⁻¹ *
          F_1 (↑t⁻¹ : ZMod (p ^ k)) * (qr : ZMod (p ^ v_1)))
      -- Condition (1) follows immediately from Condition (4) (`δ * x ≡ 1 (mod p^{v_1})`)!
      have hcond1 : Nat.Coprime δ.val (p ^ v_1) := by
        rw [← ZMod.isUnit_iff_coprime]
        have h1 : (δ.val : ZMod (p ^ v_1)) * (x.val : ZMod (p ^ v_1)) = 1 := by
          have := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hcond4
          simpa using this
        exact ⟨⟨(δ.val : ZMod (p ^ v_1)), (x.val : ZMod (p ^ v_1)), h1, by rwa [mul_comm]⟩, rfl⟩
      -- Condition (2) follows from `IsUnit (δ + g)`!
      have hcond2 : IsCoprime ((P.γ : ℤ) + P.u * (δ.val : ℤ)) ((Nat.gcd P.w (p ^ k) : ℕ) : ℤ) := by
        have htot_unit : IsUnit ((P.γ : ZMod (p ^ k)) + (P.u : ZMod (p ^ k)) * δ) := by
          rw [hlin]; exact hcg_unit.mul (hU_unit.mul ht_unit)
        have hcop_pk : IsCoprime ((P.γ : ℤ) + P.u * (δ.val : ℤ)) ((p ^ k : ℕ) : ℤ) := by
          rw [isCoprime_comm, ← ZMod.isUnit_intCast_iff_isCoprime]
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using htot_unit
        exact IsCoprime.of_isCoprime_of_dvd_right hcop_pk
          (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right P.w (p ^ k)))
      exact ⟨⟨hcond1, hcond2, h3⟩, hcond4, h5⟩
  -- Substitute `t = δ + g` (`δ = t - g`, `x = t⁻¹ + g`) into `localCuspSum`!
  unfold localCuspSum restrictedKloosterman
  simp_rw [hcond_iff]
  rw [← Finset.sum_filter, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun t _ => ((t : ZMod (p ^ k)) - g, (↑t⁻¹ : ZMod (p ^ k)) + g)) ?_ ?_ ?_ ?_
  · intro t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · change ((↑t⁻¹ : ZMod (p ^ k)) + g - g) * ((t : ZMod (p ^ k)) - g + g) = 1
      simpa only [add_sub_cancel_right, sub_add_cancel] using t.inv_mul
    · simpa only [sub_add_cancel] using (Finset.mem_filter.mp ht).2
  · intro t₁ _ t₂ _ heq
    exact Units.ext (sub_left_inj.mp (congrArg Prod.fst heq))
  · rintro ⟨δ, x⟩ h
    rcases (Finset.mem_filter.mp h).2 with ⟨h5, h3⟩
    let t : (ZMod (p ^ k))ˣ := ⟨δ + g, x - g, by rwa [mul_comm], h5⟩
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩, ?_⟩
    change (δ + g - g, x - g + g) = (δ, x)
    simp
  · intro t _
    change ZMod.stdAddChar ((m - n) * g) *
        ZMod.stdAddChar (m * (↑t⁻¹ : ZMod (p ^ k)) + n * (t : ZMod (p ^ k))) =
      ZMod.stdAddChar (m * ((↑t⁻¹ : ZMod (p ^ k)) + g) + n * ((t : ZMod (p ^ k)) - g))
    rw [← AddChar.map_add_eq_mul]
    congr 1; ring

/-- **Complete local prime-power Weil bound (closing ALL 8 rows of `DIWeilBranchKit.lean`)**:
    Generalizes `DICuspKloosterman.norm_localCuspSum_le_cuspWeilMajorant_of_dvd_gcdWQ` from
    `p^k ∣ P.gcdWQ` to EVERY `p^k ∣ P.modulusC` (including `p = 2` and all Case A / Case B
    prime powers), for EVERY `P : CuspParameters` and all `m, n : ZMod (p^k)`:
    `‖localCuspSum P (p^k) m n‖ <= cuspWeilMajorant m.val n.val (p^k)`. -/
theorem norm_localCuspSum_le_cuspWeilMajorant_primePow (P : CuspParameters)
    {p k : ℕ} [Fact p.Prime] [NeZero (p ^ k)]
    (hk : 0 < k) (hd : p ^ k ∣ P.modulusC) (m n : ZMod (p ^ k)) :
    ‖localCuspSum P (p ^ k) m n‖ ≤ cuspWeilMajorant m.val n.val (p ^ k) := by
  have hp : p.Prime := Fact.out
  by_cases hg : p ^ k ∣ P.gcdWQ
  · exact norm_localCuspSum_le_cuspWeilMajorant_of_dvd_gcdWQ P hk hg m n
  · rcases primePow_dvd_modulusOne_or_modulusTwo P hd with hOne | hTwo
    · obtain ⟨r, hr, g, heq⟩ := localCuspSum_eq_restrictedKloosterman_caseA P hk hOne hg m n
      let _ : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
      rw [heq]
      exact norm_restrictedKloosterman_le_cuspWeilMajorant hk hr g m n
    · by_cases hOne : p ^ k ∣ P.modulusOne
      · obtain ⟨r, hr, g, heq⟩ := localCuspSum_eq_restrictedKloosterman_caseA P hk hOne hg m n
        let _ : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
        rw [heq]
        exact norm_restrictedKloosterman_le_cuspWeilMajorant hk hr g m n
      · obtain ⟨r, hr, g, heq⟩ := localCuspSum_eq_restrictedKloosterman_caseB P hk hTwo hOne m n
        let _ : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
        rw [heq, norm_mul, norm_stdAddChar, one_mul]
        exact norm_restrictedKloosterman_le_cuspWeilMajorant hk hr (-g) m n

/-- **Deshouillers-Iwaniec (1982), Lemma 2.6 / equation (2.18) (Unconditional)**:
    Discharges the prime-power Weil hypothesis of
    `DICuspKloosterman.norm_cuspKloostermanSum_le_of_primePowerWeilBounds` unconditionally,
    giving `‖cuspKloostermanSum P P.paperSelector m n‖ <= (gcd (gcd m n) c)^(1/2) * c^(1/2) * τ(c)`
    for every cusp parameter tuple `P` and all integers `m, n : ℕ`. -/
theorem di_lemma_2_6_cuspKloostermanSum_weil_bound (P : CuspParameters) (m n : ℕ) :
    ‖cuspKloostermanSum P P.paperSelector m n‖ ≤ cuspWeilMajorant m n P.modulusC :=
  norm_cuspKloostermanSum_le_of_primePowerWeilBounds P
    (fun hk hd x y => norm_localCuspSum_le_cuspWeilMajorant_primePow P hk hd x y) m n

/-- **Deshouillers-Iwaniec (1982), Proposition 3, estimate (1.25) (Exact divisor form)**:
    `‖B_a(θ, c, N)‖ <= 2 * τ(c)^2 * sqrt(c) * N * ‖b_N‖₂²` unconditionally. -/
theorem di_proposition3_estimate_125_divisor (P : CuspParameters)
    {N : ℝ} (hN : 0 < N) (θ : ℝ) (b : ℕ → ℂ) :
    ‖proposition3B N θ (P.modulusC : ℝ) b (cuspKloostermanSum P P.paperSelector)‖ ≤
      2 * (P.modulusC.divisors.card : ℝ) ^ 2 * Real.sqrt (P.modulusC : ℝ) * N *
        proposition3CoefficientEnergy N b := by
  have h := norm_proposition3B_le_weil_gcd_energy N θ hN P.modulusC P.modulusC_pos b
    (cuspKloostermanSum P P.paperSelector) (K := 1) (by norm_num) (fun m _ n _ => by
      have hw := di_lemma_2_6_cuspKloostermanSum_weil_bound P m n
      unfold cuspWeilMajorant at hw
      linarith)
  simpa only [mul_one] using h

/-- **Deshouillers-Iwaniec (1982), Proposition 3, estimate (1.25) (`c^(1/2+ε)` form)**:
    For every `ε > 0`, there exists `C > 0` depending only on `ε` such that for all cusp
    parameters `P`, `N > 0`, `θ : ℝ`, and coefficients `b`,
    `‖B_a(θ, c, N)‖ <= C * c^(1/2 + ε) * N * ‖b_N‖₂²`. -/
theorem di_proposition3_estimate_125_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : CuspParameters) {N : ℝ}, 0 < N → ∀ (θ : ℝ) (b : ℕ → ℂ),
      ‖proposition3B N θ (P.modulusC : ℝ) b (cuspKloostermanSum P P.paperSelector)‖ ≤
        C * (P.modulusC : ℝ) ^ ((1 / 2 : ℝ) + ε) * N * proposition3CoefficientEnergy N b := by
  obtain ⟨C₀, hC₀, hdiv⟩ := divisor_card_pow_le_rpow (m := 2) (δ := ε) (by decide) hε
  refine ⟨2 * C₀, by positivity, fun P N hN θ b => ?_⟩
  have hc_pos : (0 : ℝ) < (P.modulusC : ℝ) := Nat.cast_pos.mpr P.modulusC_pos
  have hE0 : 0 ≤ proposition3CoefficientEnergy N b := by
    rw [proposition3CoefficientEnergy_eq_sum]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h125 := di_proposition3_estimate_125_divisor P hN θ b
  have hτ := hdiv P.modulusC P.modulusC_pos
  have hpow : (P.modulusC : ℝ) ^ ε * Real.sqrt (P.modulusC : ℝ) =
      (P.modulusC : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hc_pos, add_comm]
  calc
    ‖proposition3B N θ (P.modulusC : ℝ) b (cuspKloostermanSum P P.paperSelector)‖
        ≤ 2 * (P.modulusC.divisors.card : ℝ) ^ 2 * Real.sqrt (P.modulusC : ℝ) * N *
            proposition3CoefficientEnergy N b := h125
    _ ≤ 2 * (C₀ * (P.modulusC : ℝ) ^ ε) * Real.sqrt (P.modulusC : ℝ) * N *
            proposition3CoefficientEnergy N b := by
      have hfac : 0 ≤ Real.sqrt (P.modulusC : ℝ) * N * proposition3CoefficientEnergy N b := by positivity
      have h1 := mul_le_mul_of_nonneg_left hτ (by norm_num : (0 : ℝ) ≤ 2)
      have h2 := mul_le_mul_of_nonneg_right h1 hfac
      linarith
    _ = (2 * C₀) * ((P.modulusC : ℝ) ^ ε * Real.sqrt (P.modulusC : ℝ)) * N *
            proposition3CoefficientEnergy N b := by ring
    _ = (2 * C₀) * (P.modulusC : ℝ) ^ ((1 / 2 : ℝ) + ε) * N * proposition3CoefficientEnergy N b := by
      rw [hpow]

/-- **Complete Unconditional Deshouillers-Iwaniec (1982), Proposition 3**:
    All three estimates `(1.25)`, `(1.26)`, and `(1.27)` hold unconditionally in pure Mathlib. -/
theorem di_proposition3_complete :
    (∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (P : CuspParameters) {N : ℝ}, 0 < N → ∀ (θ : ℝ) (b : ℕ → ℂ),
        ‖proposition3B N θ (P.modulusC : ℝ) b (cuspKloostermanSum P P.paperSelector)‖ ≤
          C * (P.modulusC : ℝ) ^ ((1 / 2 : ℝ) + ε) * N * proposition3CoefficientEnergy N b) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (P : CuspParameters) {N θ : ℝ}, 0 < N → 0 < θ →
      ∀ b : ℕ → ℂ, ‖cuspProposition3BPaper P N θ b‖ ≤
        C * ((P.modulusC : ℝ) + N + Real.sqrt (θ * (P.modulusC : ℝ) * N)) *
          DIHybridLargeSieve.dyadicCoefficientEnergy N b) ∧
    DIProposition3Oscillatory.proposition3Estimate127 :=
  ⟨fun hε => di_proposition3_estimate_125_rpow hε,
    exists_norm_cuspProposition3BPaper_le,
    proposition3Estimate127_holds⟩

end DIProposition3Complete
end GoldbachCircleToolkit
