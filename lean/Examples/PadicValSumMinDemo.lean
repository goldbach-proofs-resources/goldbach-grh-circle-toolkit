import GoldbachCircleToolkit.PadicValSumMinKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.PadicValSumMin

/-! ## 2-adic valuations of small reciprocal sums

The terms below are indexed from one, so the term indexed by `k` is the reciprocal `1 / k`.
Every sum occurring here is a sum of positive rationals; its non-vanishing is therefore
obtained from `Finset.sum_pos` without evaluating the sum. -/

/-- The 2-adic valuation of the integer term `1 / 1` is zero. -/
private lemma val_int_one : padicValRat 2 (((1 : ℕ) : ℚ)) = 0 := by
  have h : ((1 : ℕ) : ℚ) = ((1 : ℤ) : ℚ) := by norm_num
  rw [h, padicValRat.of_int]
  rw [show padicValInt 2 (1 : ℤ) = 0 by
    rw [padicValInt.eq_zero_iff]
    norm_num]
  norm_num

/-- The 2-adic valuation of the integer term `1 / 3` is zero. -/
private lemma val_int_three : padicValRat 2 (((3 : ℕ) : ℚ)) = 0 := by
  have h : ((3 : ℕ) : ℚ) = ((3 : ℤ) : ℚ) := by norm_num
  rw [h, padicValRat.of_int]
  rw [show padicValInt 2 (3 : ℤ) = 0 by
    rw [padicValInt.eq_zero_iff]
    norm_num]
  norm_num

/-- The 2-adic valuation of the term `1 / 1` is zero. -/
private lemma val_inv_one : padicValRat 2 (((1 : ℕ) : ℚ))⁻¹ = 0 := by
  rw [show (((1 : ℕ) : ℚ))⁻¹ = ((1 : ℕ) : ℚ) by norm_num]
  exact val_int_one

/-- The 2-adic valuation of the term `1 / 2` is `-1`. -/
private lemma val_inv_two : padicValRat 2 (((2 : ℕ) : ℚ))⁻¹ = -1 := by
  rw [padicValRat.inv, padicValRat.self (p := 2) (by norm_num)]

/-- The 2-adic valuation of the term `1 / 3` is zero. -/
private lemma val_inv_three : padicValRat 2 (((3 : ℕ) : ℚ))⁻¹ = 0 := by
  rw [padicValRat.inv, val_int_three]
  norm_num

/-- A nonzero natural number has a positive rational inverse. -/
private lemma inv_nat_pos {k : ℕ} (hk : k ≠ 0) : (0 : ℚ) < (((k : ℕ) : ℚ))⁻¹ := by
  rw [inv_pos]
  exact_mod_cast Nat.pos_of_ne_zero hk

private lemma mem_pair {k : ℕ} (hk : k ∈ ({1, 2} : Finset ℕ)) : k = 1 ∨ k = 2 := by
  simpa using hk

private lemma mem_triple {k : ℕ} (hk : k ∈ ({1, 2, 3} : Finset ℕ)) :
    k = 1 ∨ k = 2 ∨ k = 3 := by
  simpa using hk

/-- The sum `1 / 1 + 1 / 2 = 3 / 2` has 2-adic valuation `-1`, the valuation of its unique
strictly minimal term `1 / 2`. -/
example : padicValRat 2 (∑ k ∈ ({1, 2} : Finset ℕ), (((k : ℕ) : ℚ))⁻¹) = -1 := by
  have hsum : (∑ k ∈ ({1, 2} : Finset ℕ), (((k : ℕ) : ℚ))⁻¹) ≠ 0 :=
    (Finset.sum_pos (fun k hk => inv_nat_pos (by
      rcases mem_pair hk with rfl | rfl <;> norm_num)) ⟨1, by simp⟩).ne'
  have h := padicValRat_finset_sum_eq_min' (s := ({1, 2} : Finset ℕ))
    (f := fun k : ℕ => (((k : ℕ) : ℚ))⁻¹) (i₀ := 2) (by simp)
    (by
      intro k hk
      rcases mem_pair hk with rfl | rfl <;> norm_num) hsum
    (by
      intro k hk hne
      rcases mem_pair hk with rfl | rfl
      · rw [val_inv_two, val_inv_one]
        norm_num
      · exact absurd rfl hne)
  rw [h]
  exact val_inv_two

/-- The sum `1 / 1 + 1 / 2 + 1 / 3` has 2-adic valuation `-1`, again the valuation of its
unique strictly minimal term `1 / 2`. -/
example : padicValRat 2 (∑ k ∈ ({1, 2, 3} : Finset ℕ), (((k : ℕ) : ℚ))⁻¹) = -1 := by
  have hsum : (∑ k ∈ ({1, 2, 3} : Finset ℕ), (((k : ℕ) : ℚ))⁻¹) ≠ 0 :=
    (Finset.sum_pos (fun k hk => inv_nat_pos (by
      rcases mem_triple hk with rfl | rfl | rfl <;> norm_num)) ⟨1, by simp⟩).ne'
  have h := padicValRat_finset_sum_eq_min' (s := ({1, 2, 3} : Finset ℕ))
    (f := fun k : ℕ => (((k : ℕ) : ℚ))⁻¹) (i₀ := 2) (by simp)
    (by
      intro k hk
      rcases mem_triple hk with rfl | rfl | rfl <;> norm_num) hsum
    (by
      intro k hk hne
      rcases mem_triple hk with rfl | rfl | rfl
      · rw [val_inv_two, val_inv_one]
        norm_num
      · exact absurd rfl hne
      · rw [val_inv_two, val_inv_three]
        norm_num)
  rw [h]
  exact val_inv_two

/-- The same two-term sum, in the interval form used for reciprocal sums over intervals of
natural numbers. -/
example : padicValRat 2 (∑ k ∈ Finset.Icc 1 2, (((k : ℕ) : ℚ))⁻¹) = -1 := by
  have hsum : (∑ k ∈ Finset.Icc 1 2, (((k : ℕ) : ℚ))⁻¹) ≠ 0 :=
    (Finset.sum_pos (fun k hk => inv_nat_pos (by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
      omega)) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩⟩).ne'
  have h := padicValRat_Icc_sum_eq_min (p := 2) (a := 1) (b := 2)
    (f := fun k : ℕ => (((k : ℕ) : ℚ))⁻¹) (k₀ := 2) (by norm_num)
    (by
      intro k hk
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
      interval_cases k <;> norm_num)
    hsum
    (Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
    (by
      intro k hk hne
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
      interval_cases k
      · rw [val_inv_two, val_inv_one]
        norm_num
      · exact absurd rfl hne)
  rw [h]
  exact val_inv_two

/-- `1 / 1 + 1 / 2 = 3 / 2` is not an integer: an integer has nonnegative 2-adic valuation,
whereas this sum has valuation `-1`. -/
example : ¬ ∃ n : ℤ, (∑ k ∈ ({1, 2} : Finset ℕ), (((k : ℕ) : ℚ))⁻¹) = ((n : ℤ) : ℚ) := by
  rintro ⟨n, hn⟩
  have hval : padicValRat 2 (∑ k ∈ ({1, 2} : Finset ℕ), (((k : ℕ) : ℚ))⁻¹) = -1 := by
    have hsum : (∑ k ∈ ({1, 2} : Finset ℕ), (((k : ℕ) : ℚ))⁻¹) ≠ 0 :=
      (Finset.sum_pos (fun k hk => inv_nat_pos (by
        rcases mem_pair hk with rfl | rfl <;> norm_num)) ⟨1, by simp⟩).ne'
    have h := padicValRat_finset_sum_eq_min' (s := ({1, 2} : Finset ℕ))
      (f := fun k : ℕ => (((k : ℕ) : ℚ))⁻¹) (i₀ := 2) (by simp)
      (by
        intro k hk
        rcases mem_pair hk with rfl | rfl <;> norm_num) hsum
      (by
        intro k hk hne
        rcases mem_pair hk with rfl | rfl
        · rw [val_inv_two, val_inv_one]
          norm_num
        · exact absurd rfl hne)
    rw [h]
    exact val_inv_two
  have hnonneg : 0 ≤ padicValRat 2 (((n : ℤ) : ℚ)) := by
    rw [padicValRat.of_int]
    exact Int.natCast_nonneg _
  rw [hn] at hval
  omega

end GoldbachCircleToolkitExamples
