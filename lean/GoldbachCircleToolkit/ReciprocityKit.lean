/-
ReciprocityKit: local special cases of quadratic reciprocity at `-1`, `3` and `-3`, together
with the odd-perfect-number Φ₃ application `q ∣ p² + p + 1 ⟹ q ≡ 1 (mod 3)`.

Scope.  This module proves the elementary Legendre-symbol special cases needed by the Φ₃
programme, using only Mathlib's `legendreSym` and the law of quadratic reciprocity
(`legendreSym.quadratic_reciprocity'`).  No new definitions are introduced: every statement is
an equation or an equivalence over `ℕ`, with a `[Fact q.Prime]` hypothesis where the Legendre
symbol needs it.  The general Jacobi symbol on composite moduli is out of scope, and the
order-of-`3` route to `q ∣ p² + p + 1 ⟹ q ≡ 1 (mod 3)` (already in
`GoldbachCircleToolkit.SigmaCycleKit`) is deliberately not re-proved here.

Main results:
* `legendreSym_neg_one_eq_one_iff`: `legendreSym q (-1) = 1 ↔ q % 4 = 1`;
* `legendreSym_q_three_local`: the local quadratic-reciprocity form
  `legendreSym q 3 = (-1) ^ (q / 2) * legendreSym 3 q`;
* `legendreSym_three_eq_one_iff_mod_three`: `legendreSym 3 q = 1 ↔ q % 3 = 1`;
* `legendreSym_neg_three_eq_one_iff`: `legendreSym q (-3) = 1 ↔ q % 3 = 1`;
* `dvd_phi3_imp_mod_three_one_of_QR`: a prime `q ≠ 3` dividing `p² + p + 1` is `≡ 1 (mod 3)`,
  proved via the quadratic-reciprocity route (discriminant `(2p+1)² ≡ -3 (mod q)`).

Attribution: an independent formalization written for this repository, using only Mathlib's
`NumberTheory.LegendreSymbol` API and standard `ZMod` / parity facts.  The mathematics is the
classical quadratic-reciprocity supplementary laws at `-1`, `3` and `-3`, and the well-known
discriminant argument for the Φ₃ divisor.  Full attribution lives in
`docs/attribution.d/ReciprocityKit.md`.
-/
import Mathlib

namespace GoldbachCircleToolkit.ReciprocityKit

open ZMod

/-! ## The supplementary law at `-1` -/

/-- `-1` is a square modulo an odd prime `q` iff `q ≡ 1 (mod 4)`. -/
lemma legendreSym_neg_one_eq_one_iff {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) :
    legendreSym q (-1) = 1 ↔ q % 4 = 1 := by
  rw [legendreSym.at_neg_one hq2]
  have hqodd : q % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hq2
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by
    have hlt : q % 4 < 4 := Nat.mod_lt q (by norm_num)
    omega
  constructor
  · intro h
    rcases hq4 with h1 | h3
    · exact h1
    · rw [χ₄_nat_three_mod_four h3] at h
      norm_num at h
  · intro h
    exact χ₄_nat_one_mod_four h

/-! ## The local quadratic-reciprocity form at `3` -/

/-- Quadratic reciprocity with the second prime fixed at `3`:
`legendreSym q 3 = (-1) ^ (q / 2) * legendreSym 3 q`. -/
lemma legendreSym_q_three_local {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) :
    legendreSym q 3 = (-1 : ℤ) ^ (q / 2) * legendreSym 3 q := by
  have hqr := legendreSym.quadratic_reciprocity' (p := 3) (q := q) (hp := by norm_num) (hq := hq2)
  simpa [show (3 / 2 : ℕ) = 1 by norm_num] using hqr

/-! ## The value of `legendreSym 3` -/

/-- `3` is a square modulo a prime `q ≠ 3` iff `q ≡ 1 (mod 3)` (the reduction of the Legendre
symbol at `3` to the residue of `q` modulo `3`). -/
lemma legendreSym_three_eq_one_iff_mod_three {q : ℕ} [Fact q.Prime] (hq3 : q ≠ 3) :
    legendreSym 3 q = 1 ↔ q % 3 = 1 := by
  have ha0 : (q : ZMod 3) ≠ 0 := by
    intro hz
    have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff q 3).1 hz
    exact hq3 (((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) Fact.out).1 hd).symm)
  rw [legendreSym.eq_one_iff' (p := 3) (a := q) ha0]
  have hsq : IsSquare (q : ZMod 3) ↔ (q : ZMod 3) = 1 := by
    constructor
    · rintro ⟨r, hr⟩
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by
        have hlt : r.val < 3 := ZMod.val_lt r
        have hval : (r.val : ZMod 3) = r := ZMod.natCast_zmod_val r
        rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 by omega) with hv0 | hv1 | hv2
        · left; simpa [hv0] using hval.symm
        · right; left; simpa [hv1] using hval.symm
        · right; right; simpa [hv2] using hval.symm
      rcases hr3 with h0 | h1 | h2
      · rw [h0] at hr
        norm_num at hr
        exact (ha0 hr).elim
      · rw [h1] at hr
        norm_num at hr
        exact hr
      · rw [h2] at hr
        norm_num at hr
        exact hr
    · intro h
      rw [h]
      exact ⟨1, by norm_num⟩
  rw [hsq]
  exact (ZMod.natCast_eq_natCast_iff' q 1 3).trans (by norm_num)

/-! ## The supplementary law at `-3` -/

/-- `-3` is a square modulo an odd prime `q ≠ 3` iff `q ≡ 1 (mod 3)`. -/
lemma legendreSym_neg_three_eq_one_iff {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    legendreSym q (-3) = 1 ↔ q % 3 = 1 := by
  have hqodd : q % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hq2
  have hchi : χ₄ q = (-1 : ℤ) ^ (q / 2) := χ₄_eq_neg_one_pow hqodd
  have hchi_sq : χ₄ q * χ₄ q = 1 := by
    have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by
      have hlt : q % 4 < 4 := Nat.mod_lt q (by norm_num)
      omega
    rcases hq4 with h1 | h3
    · rw [χ₄_nat_one_mod_four h1]; norm_num
    · rw [χ₄_nat_three_mod_four h3]; norm_num
  have hmul : legendreSym q (-3) = legendreSym q (-1) * legendreSym q 3 := by
    rw [show (-3 : ℤ) = (-1) * 3 by norm_num]
    exact legendreSym.mul (p := q) (-1) (3 : ℤ)
  have hneg1 : legendreSym q (-1) = χ₄ q := legendreSym.at_neg_one hq2
  have hthree_chi : legendreSym q 3 = χ₄ q * legendreSym 3 q := by
    rw [legendreSym_q_three_local (q := q) hq2, ← hchi]
  have hmain : legendreSym q (-3) = legendreSym 3 q := by
    rw [hmul, hneg1, hthree_chi, ← mul_assoc, hchi_sq, one_mul]
  rw [hmain]
  exact legendreSym_three_eq_one_iff_mod_three (q := q) hq3

/-! ## The Φ₃ application -/

/-- A prime `q ≠ 3` dividing `p² + p + 1` is `≡ 1 (mod 3)`, via quadratic reciprocity: the
divisibility forces `(2p+1)² ≡ -3 (mod q)`, so `legendreSym q (-3) = 1`. -/
lemma dvd_phi3_imp_mod_three_one_of_QR {p q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (h : q ∣ p ^ 2 + p + 1) : q % 3 = 1 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have heven : Even (p ^ 2 + p) := by
      rw [show p ^ 2 + p = p * (p + 1) by ring]
      exact Nat.even_mul_succ_self p
    have hodd : Odd (p ^ 2 + p + 1) := Even.add_one heven
    exact (Nat.not_even_iff_odd.mpr hodd) ((Nat.even_iff).2 (Nat.dvd_iff_mod_eq_zero.mp h))
  have hne : ((-3 : ℤ) : ZMod q) ≠ 0 := by
    intro hz
    have h3 : (3 : ZMod q) = 0 := neg_eq_zero.mp (by simpa using hz)
    have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).1 h3
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).1 hd)
  have hsq_eq : ((2 * p + 1 : ℕ) : ZMod q) ^ 2 = -3 := by
    have hzero : ((p ^ 2 + p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    have hkey : ((2 * p + 1 : ℕ) : ZMod q) ^ 2 + 3 = 0 := by
      have hid : ((2 * p + 1 : ℕ) : ZMod q) ^ 2 + 3 = 4 * ((p ^ 2 + p + 1 : ℕ) : ZMod q) := by
        push_cast
        ring
      rw [hid, hzero, mul_zero]
    exact (add_eq_zero_iff_eq_neg.mp hkey)
  have hsq : IsSquare ((-3 : ℤ) : ZMod q) := by
    refine (isSquare_iff_exists_sq ((-3 : ℤ) : ZMod q)).2 ⟨(2 * p + 1 : ℕ), ?_⟩
    simpa using hsq_eq.symm
  have hleg := (@legendreSym.eq_one_iff q ⟨hq⟩ (-3 : ℤ) hne).mpr hsq
  exact (@legendreSym_neg_three_eq_one_iff q ⟨hq⟩ hq2 hq3).mp hleg

end GoldbachCircleToolkit.ReciprocityKit
