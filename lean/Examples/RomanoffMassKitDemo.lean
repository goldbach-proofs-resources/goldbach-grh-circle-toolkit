import GoldbachCircleToolkit.RomanoffMassKit

/-! Examples of the reciprocal bounds in the proof of Romanoff's theorem. -/

namespace GoldbachCircleToolkit.RomanoffMass

open Real Finset

/-- A uniform bound for any finite selection of odd moduli, including modulus one. -/
theorem oddOrderMassDemo {t : ℕ} (ht : 1 ≤ t) (s : Finset ℕ) (hodd : ∀ m ∈ s, Odd m)
    (ho : ∀ m ∈ s, orderOf (2 : ZMod m) ≤ t) :
    ∑ m ∈ s, 1 / (m : ℝ) ≤ 17 + 4 * log t := by
  have h := sum_reciprocal_of_order_le (by decide : 1 < 2) ht s
    (fun m hm => Nat.coprime_two_left.mpr (hodd m hm)) (by simpa using ho)
  push_cast at h
  have h2 := log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  linarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + log 2), Real.log_two_lt_d9]

/-- The series over odd moduli between (2.13) and (2.14) in Ford's notes. -/
theorem oddOrderSeriesDemo :
    Summable (fun m : ℕ => if Odd m then
      1 / ((m : ℝ) * orderOf (2 : ZMod m)) else 0) := by
  simpa only [Nat.coprime_two_left, div_div, Real.rpow_one, Nat.cast_ofNat] using
    summable_reciprocal_order_rpow (by decide : 1 < 2) (by norm_num : (0 : ℝ) < 1)

/-- Any positive logarithmic weight suffices on the set where the order is at most
a fixed power of the logarithm. -/
theorem polylogOrderSeriesDemo {a : ℕ} (ha : 1 < a) {b v : ℝ} (hb : 0 < b) (hv : 0 < v) :
    Summable (fun m : ℕ =>
      if a.Coprime m ∧ (orderOf (a : ZMod m) : ℝ) ≤ (log m) ^ b
      then 1 / (m : ℝ) / (log m) ^ v else 0) := by
  refine (summable_reciprocal_order_rpow ha (div_pos hv hb)).of_nonneg_of_le
    (fun m => ?_) (fun m => ?_)
  · have := Real.log_natCast_nonneg m
    split <;> positivity
  split
  · rename_i h
    have : NeZero m := ⟨by
      rintro rfl
      exact ha.ne' ((Nat.coprime_zero_right a).mp h.1)⟩
    have hr := ((ZMod.isUnit_iff_coprime a m).mpr h.1).isOfFinOrder.orderOf_pos
    rw [ite_eq_left h.1]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have hp := Real.rpow_le_rpow (Nat.cast_nonneg _) h.2 (div_pos hv hb).le
    rwa [← Real.rpow_mul (Real.log_natCast_nonneg m), mul_div_cancel₀ _ hb.ne'] at hp
  · split <;> positivity

end GoldbachCircleToolkit.RomanoffMass
