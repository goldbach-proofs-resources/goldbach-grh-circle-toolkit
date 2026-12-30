/-
Copyright (c) 2026 JHFYZ. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Simultaneous avoidance of sums of two squares along arithmetic progressions.
The main result is exists_avoiding_subprogression. This is an original
formalization using the two-square obstruction and the Chinese remainder theorem.
-/
import Mathlib

namespace GoldbachCircleToolkit.AffineTwoSquares

/-- A sum of two squares cannot have residue p modulo p² for p prime, p = 3 mod 4. -/
theorem sum_ne_prime_residue {p : ℕ} (hp : Nat.Prime p) (h3 : p % 4 = 3) (x y : ℕ) :
    ¬ x ^ 2 + y ^ 2 ≡ p [MOD p ^ 2] := by
  intro he
  let _ : Fact p.Prime := ⟨hp⟩
  have h : p ∣ x ^ 2 + y ^ 2 := Nat.modEq_zero_iff_dvd.mp
    ((he.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))).trans Nat.modulus_modEq_zero)
  have e := (ZMod.natCast_eq_zero_iff _ p).mpr h
  push_cast at e
  have hx : p ∣ x := by
    rw [← ZMod.natCast_eq_zero_iff]
    by_contra ne
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq ne (eq_neg_of_add_eq_zero_left e) h3
  have hy : p ∣ y := by
    rw [← ZMod.natCast_eq_zero_iff]
    by_contra ne
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' ne (eq_neg_of_add_eq_zero_left e) h3
  have hd : p ^ 2 ∣ x ^ 2 + y ^ 2 :=
    dvd_add (pow_dvd_pow_of_dvd hx _) (pow_dvd_pow_of_dvd hy _)
  have bad : p ^ 2 ∣ p :=
    Nat.modEq_zero_iff_dvd.mp (he.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have lt : p < p ^ 2 := by nlinarith [hp.two_le]
  exact lt.not_ge (Nat.le_of_dvd hp.pos bad)

/-- Solve for the forbidden residue of the input. Separate offsets on the two
sides allow either sign of the constant term without truncated subtraction. -/
theorem affine_exclusion {p a : ℕ} (hp : Nat.Prime p) (h3 : p % 4 = 3)
    (ha : Nat.Coprime a p) (b c : ℕ) :
    ∃ r : ℕ, ∀ n : ℕ, n ≡ r [MOD p ^ 2] →
      ∀ x y : ℕ, a * n + b ≠ x ^ 2 + y ^ 2 + c := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let z : ZMod (p ^ 2) := (a : ZMod (p ^ 2))⁻¹ * (p + c - b : ZMod (p ^ 2))
  have target : a * z.val + b ≡ p + c [MOD p ^ 2] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_zmod_val]
    unfold z
    rw [← mul_assoc, ZMod.coe_mul_inv_eq_one a (ha.pow_right 2), one_mul, sub_add_cancel]
  refine ⟨z.val, ?_⟩
  intro n hn x y he
  have h := ((hn.mul_left a).add_right b).trans target
  rw [he] at h
  exact sum_ne_prime_residue hp h3 x y (Nat.ModEq.add_right_cancel' c h)

/-- In any given arithmetic progression of positive modulus, one subprogression
excludes an entire finite family of affine two-square equations. Each slope
must be positive. The offsets can vary with the index. -/
theorem exists_avoiding_subprogression {ι : Type*} (S : Finset ι) (a b c : ι → ℕ)
    (ha : ∀ i ∈ S, 0 < a i) {m : ℕ} (hm : 0 < m) (t : ℕ) :
    ∃ M r : ℕ, 0 < M ∧ m ∣ M ∧ ∀ n : ℕ, n ≡ r [MOD M] →
      n ≡ t [MOD m] ∧ ∀ i ∈ S, ∀ x y : ℕ, a i * n + b i ≠ x ^ 2 + y ^ 2 + c i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨m, t, hm, dvd_refl _, fun _ hn => ⟨hn, by simp⟩⟩
  | @insert i S _ ih =>
    obtain ⟨M, r, hM, hdiv, hold⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    obtain ⟨p, hl, hp, h3⟩ := Nat.forall_exists_prime_gt_and_modEq (M + a i)
      (q := 4) (a := 3) (by decide) (by decide)
    have hai := ha i (Finset.mem_insert_self _ _)
    have cop := (Nat.coprime_of_lt_prime hM.ne' (show M < p by omega) hp).symm
    have inv := (Nat.coprime_of_lt_prime hai.ne' (show a i < p by omega) hp).symm
    obtain ⟨v, hv⟩ := affine_exclusion hp (show p % 4 = 3 from h3) inv (b i) (c i)
    obtain ⟨w, hw, hw'⟩ := Nat.chineseRemainder (cop.pow_right 2) r v
    refine ⟨M * p ^ 2, w, Nat.mul_pos hM (pow_pos hp.pos _), dvd_mul_of_dvd_left hdiv _, ?_⟩
    intro n hn
    obtain ⟨ht, hs⟩ := hold n ((hn.of_dvd (dvd_mul_right _ _)).trans hw)
    refine ⟨ht, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hv n ((hn.of_dvd (dvd_mul_left _ _)).trans hw')
    · exact hs j hj

end GoldbachCircleToolkit.AffineTwoSquares
