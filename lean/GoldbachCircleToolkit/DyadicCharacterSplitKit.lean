import Mathlib

/-!
# Explicit quadratic-character splits of weighted progression sums

The character functions are Mathlib's `ZMod.χ₄` and `ZMod.χ₈`.
-/

namespace GoldbachCircleToolkit.DyadicCharacterSplit

open Finset ZMod

/-- An odd number is `1` or `3` modulo `4`. -/
private lemma odd_mod_four {n : ℕ} (h : Odd n) : n % 4 = 1 ∨ n % 4 = 3 := by
  obtain ⟨k, rfl⟩ := h
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · left; omega
  · right; omega

/-- Pointwise parity identity on odd integers. -/
private lemma parity_point (a n : ℕ) (ha : Odd a) (hn : Odd n) (w : ℝ) :
    (if n % 4 = a % 4 then w else 0)
      = (w + (χ₄ a : ℝ) * (w * (χ₄ n : ℝ))) / 2 := by
  rcases odd_mod_four ha with h4 | h4 <;> rcases odd_mod_four hn with h5 | h5
  · have hna : n % 4 = a % 4 := by omega
    have ha1 : χ₄ a = 1 := χ₄_nat_one_mod_four h4
    have hn1 : χ₄ n = 1 := χ₄_nat_one_mod_four h5
    simp [hna, ha1, hn1]
  · have hna : ¬ (n % 4 = a % 4) := by omega
    have ha1 : χ₄ a = 1 := χ₄_nat_one_mod_four h4
    have hn3 : χ₄ n = -1 := χ₄_nat_three_mod_four h5
    simp [hna, ha1, hn3]
  · have hna : ¬ (n % 4 = a % 4) := by omega
    have ha3 : χ₄ a = -1 := χ₄_nat_three_mod_four h4
    have hn1 : χ₄ n = 1 := χ₄_nat_one_mod_four h5
    simp [hna, ha3, hn1]
  · have hna : n % 4 = a % 4 := by omega
    have ha3 : χ₄ a = -1 := χ₄_nat_three_mod_four h4
    have hn3 : χ₄ n = -1 := χ₄_nat_three_mod_four h5
    simp [hna, ha3, hn3]

/-- Parity split of a weighted progression sum over odd integers, filtered by congruence modulo m. -/
theorem parity_split (m a : ℕ) (S : Finset ℕ) (ha : Odd a) (w : ℕ → ℝ) :
    (∑ n ∈ S,
        if (n % m = a % m ∧ n % 2 = 1 ∧ n % 4 = a % 4) then w n else 0)
      = ((∑ n ∈ S,
            if (n % m = a % m ∧ n % 2 = 1) then w n else 0)
          + (χ₄ a : ℝ) * (∑ n ∈ S,
            if (n % m = a % m ∧ n % 2 = 1) then w n * (χ₄ n : ℝ) else 0)) / 2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro n _
  by_cases hP : n % m = a % m ∧ n % 2 = 1
  · have hodd : Odd n := Nat.odd_iff.mpr hP.2
    have hp := parity_point a n ha hodd (w n)
    simp only [hP, true_and]
    exact hp
  · have h3 : ¬ (n % m = a % m ∧ n % 2 = 1 ∧ n % 4 = a % 4) := by
      intro h
      exact hP ⟨h.1, h.2.1⟩
    simp [hP, h3]

private theorem sign_split {sa sn : ℤ} (ha : sa = 1 ∨ sa = -1)
    (hn : sn = 1 ∨ sn = -1) (w : ℝ) :
    (if sn = sa then w else 0) = (w + (sa : ℝ) * (w * (sn : ℝ))) / 2 := by
  rcases ha with rfl | rfl <;> rcases hn with rfl | rfl <;> norm_num

private theorem modEightKey {m a n : ℕ} (hm : Odd m) (ha : n % 2 = 1)
    (hn : a % 2 = 1) (h : n ≡ a [MOD 4 * m]) :
    (n ≡ a [MOD 8 * m]) ↔ (χ₈ n = χ₈ a) := by
  have h4 : n % 4 = a % 4 := h.of_dvd (dvd_mul_right 4 m)
  have hm' : n ≡ a [MOD m] := h.of_dvd (dvd_mul_left m 4)
  have hchar : (χ₈ n = χ₈ a) ↔ n % 8 = a % 8 := by
    rw [χ₈_nat_eq_if_mod_eight, χ₈_nat_eq_if_mod_eight]
    simp only [ha, hn, Nat.one_ne_zero, ite_false]
    split <;> split <;> norm_num at * <;> omega
  rw [hchar]
  have hc : (8 : ℕ).Coprime m := by
    simpa using hm.coprime_two_left.pow_left 3
  exact (Nat.modEq_and_modEq_iff_modEq_mul hc).symm.trans
    ⟨fun hh => hh.1, fun hh => ⟨hh, hm'⟩⟩

private theorem chiEightSign {n : ℕ} (h : n % 2 = 1) :
    χ₈ n = 1 ∨ χ₈ n = -1 := by
  rw [χ₈_nat_eq_if_mod_eight]
  simp only [h, Nat.one_ne_zero, ite_false]
  split <;> simp

/-- On an odd progression modulo `4m` with odd `m`, the `χ₈` signs distinguish
the two lifts modulo `8m`. The weighted sum over one lift is half the sum of
the lower-modulus contribution and its signed twist. -/
theorem eight_split (m a : ℕ) (S : Finset ℕ) (hm : Odd m) (ha : Odd a) (w : ℕ → ℝ) :
    (∑ n ∈ S, if n % (4 * m) = a % (4 * m) ∧ n % 2 = 1 ∧
        n % (8 * m) = a % (8 * m) then w n else 0) =
      ((∑ n ∈ S, if n % (4 * m) = a % (4 * m) ∧ n % 2 = 1 then w n else 0) +
        (χ₈ a : ℝ) * (∑ n ∈ S, if n % (4 * m) = a % (4 * m) ∧ n % 2 = 1 then
          w n * (χ₈ n : ℝ) else 0)) / 2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro n _
  by_cases hP : n % (4 * m) = a % (4 * m) ∧ n % 2 = 1
  · have ha' := Nat.odd_iff.mp ha
    have h := modEightKey hm hP.2 ha' hP.1
    simp only [hP, true_and]
    change (if n ≡ a [MOD 8 * m] then w n else 0) = _
    simpa only [h, ite_true] using sign_split (chiEightSign ha') (chiEightSign hP.2) (w n)
  · have h3 : ¬ (n % (4 * m) = a % (4 * m) ∧ n % 2 = 1 ∧
        n % (8 * m) = a % (8 * m)) := fun h => hP ⟨h.1, h.2.1⟩
    simp [hP, h3]

end GoldbachCircleToolkit.DyadicCharacterSplit
